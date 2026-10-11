#!/usr/bin/env python3
"""Materialize a ranked, UNCERTIFIED Stage-D ACSL preview into a new C file.

This is a convenience handoff for immediate local Frama-C/WP experiments.  It
never edits the input source in place, never runs WP, and never upgrades Stage
D candidates from UNCERTIFIED to verified specifications.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Tuple

from stage_d_build import PIPELINE_ID, PREVIEW_MATERIALIZATION_VERSION, SCHEMA_VERSION
from stage_d_utils import dump_json, load_json, sha256_file

_FUNCTION_ORDER = {"REQUIRES": 0, "ASSIGNS": 1, "ENSURES": 2}
_LOOP_ORDER = {"LOOP_INVARIANT": 0, "LOOP_ASSIGNS": 1, "LOOP_VARIANT": 2}


def _hash_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _compact(text: str) -> str:
    return "".join(str(text or "").split())


def _best_groups(report: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    by_target: Dict[str, List[Mapping[str, Any]]] = {}
    for group in report.get("candidate_groups", []):
        if group.get("status") != "STATICALLY_ADMISSIBLE" or not group.get("group_complete", False):
            continue
        by_target.setdefault(str(group.get("target_pack_id", "")), []).append(group)
    selected: List[Mapping[str, Any]] = []
    for target, groups in sorted(by_target.items()):
        # Current Stage-D reports use objective-complete-first target-local
        # ranks.  Keep the gate explicit here as a second line of defense so an
        # older/stale rank field cannot make a partial group the metric-facing
        # representative when a complete admissible alternative exists.
        complete_available = any(bool(x.get("objective_complete", False)) for x in groups)
        groups = sorted(
            groups,
            key=lambda x: (
                0 if (not complete_available or bool(x.get("objective_complete", False))) else 1,
                int(x.get("rank_within_target", 10**9) or 10**9),
                -float(x.get("ranking", {}).get("score", 0.0)),
                str(x.get("candidate_group_id", "")),
            ),
        )
        if groups:
            selected.append(groups[0])
    return selected


def _indent_at(lines: Sequence[str], line_number: int) -> str:
    if line_number < 1 or line_number > len(lines):
        return ""
    line = lines[line_number - 1]
    return line[: len(line) - len(line.lstrip(" \t"))]


def _newline_for(text: str) -> str:
    first = text.find("\n")
    if first > 0 and text[first - 1] == "\r":
        return "\r\n"
    return "\n"


def _render_block(clauses: Sequence[Mapping[str, Any]], *, placement: str, indent: str, newline: str) -> str:
    order = _LOOP_ORDER if placement == "BEFORE_LOOP" else _FUNCTION_ORDER
    ordered = sorted(
        clauses,
        key=lambda x: (order.get(str(x.get("clause_kind", "")), 99), str(x.get("candidate_id", ""))),
    )
    body = [str(x.get("rendered_acsl", "")).strip() for x in ordered if str(x.get("rendered_acsl", "")).strip()]
    if not body:
        return ""
    if len(body) == 1:
        return f"{indent}/*@ {body[0]} */{newline}"
    parts = [f"{indent}/*@{newline}"]
    parts.extend(f"{indent}  {clause}{newline}" for clause in body)
    parts.append(f"{indent}*/{newline}")
    return "".join(parts)


def materialize_preview(
    *,
    source_file: str,
    stage_d_report_path: str,
    out_file: str,
    manifest_path: str = "",
    require_complete: bool = False,
) -> Dict[str, Any]:
    source = Path(source_file).resolve()
    report_path = Path(stage_d_report_path).resolve()
    output = Path(out_file).resolve()
    if source == output:
        raise ValueError("preview output must not overwrite the input C source")
    if not source.is_file():
        raise ValueError(f"source file not found: {source}")
    if not report_path.is_file():
        raise ValueError(f"Stage D report not found: {report_path}")

    report = load_json(str(report_path))
    if report.get("schema_version") != SCHEMA_VERSION:
        raise ValueError(f"unsupported Stage D schema: {report.get('schema_version')}")
    if report.get("implementation", {}).get("pipeline_id") != PIPELINE_ID:
        raise ValueError(f"unsupported Stage D pipeline: {report.get('implementation', {}).get('pipeline_id')}")
    if report.get("run_status") != "COMPLETED":
        raise ValueError(f"Stage D report is not completed: {report.get('run_status')}")
    summary = report.get("summary", {})
    stage_d_eligible = bool(summary.get("stage_d_eligible", False))
    preview_materializable = bool(summary.get("preview_materializable", False))
    if require_complete and not stage_d_eligible:
        raise ValueError(
            "Stage D report is not a complete candidate envelope; "
            "--require-complete refuses partial preview materialization"
        )
    if not stage_d_eligible and not preview_materializable:
        raise ValueError(
            "Stage D report is neither complete nor safely preview-materializable"
        )

    source_bytes = source.read_bytes()
    source_hash = _hash_bytes(source_bytes)
    expected_source_hash = str(report.get("inputs", {}).get("source_file", {}).get("sha256", ""))
    if not expected_source_hash or source_hash != expected_source_hash:
        raise ValueError(
            "source hash does not match the Stage D report: "
            f"actual={source_hash} expected={expected_source_hash or '<missing>'}"
        )

    candidates = {
        str(item.get("candidate_id", "")): item
        for item in report.get("candidates", [])
        if str(item.get("candidate_id", ""))
    }
    selected_groups = _best_groups(report)
    selected_records: List[Dict[str, Any]] = []
    insertions: Dict[int, List[Mapping[str, Any]]] = {}
    skipped_duplicates: List[str] = []
    source_text = source_bytes.decode("utf-8")
    source_compact = _compact(source_text)
    selected_rendered_keys: set[tuple[int, str, str]] = set()

    for group in selected_groups:
        clause_items: List[Mapping[str, Any]] = []
        for candidate_id in group.get("clause_ids", []):
            candidate = candidates.get(str(candidate_id))
            if not candidate:
                raise ValueError(f"selected group references missing candidate: {candidate_id}")
            if candidate.get("status") != "STATICALLY_ADMISSIBLE" or candidate.get("certification_state") != "UNCERTIFIED":
                raise ValueError(f"selected candidate is not an admissible uncertified clause: {candidate_id}")
            rendered = str(candidate.get("rendered_acsl", "")).strip()
            if not rendered:
                raise ValueError(f"selected candidate has no ACSL rendering: {candidate_id}")
            if _compact(rendered) in source_compact:
                skipped_duplicates.append(str(candidate_id))
                continue
            insertion = candidate.get("insertion", {})
            dedup_key = (
                int(insertion.get("entity_original_line", 0) or 0),
                str(insertion.get("placement", "")),
                _compact(rendered),
            )
            if dedup_key in selected_rendered_keys:
                skipped_duplicates.append(str(candidate_id))
                continue
            selected_rendered_keys.add(dedup_key)
            clause_items.append(candidate)
        if not clause_items:
            continue
        placements = {str(item.get("insertion", {}).get("placement", "")) for item in clause_items}
        lines = {int(item.get("insertion", {}).get("entity_original_line", 0) or 0) for item in clause_items}
        if len(placements) != 1 or len(lines) != 1:
            raise ValueError(f"selected group has inconsistent insertion metadata: {group.get('candidate_group_id')}")
        placement = next(iter(placements))
        line_number = next(iter(lines))
        if placement not in {"BEFORE_FUNCTION_DEFINITION", "BEFORE_LOOP"}:
            raise ValueError(f"unsupported preview insertion placement: {placement}")
        if line_number <= 0:
            raise ValueError(f"invalid preview insertion line: {line_number}")
        insertions.setdefault(line_number, []).extend(clause_items)
        selected_records.append({
            "candidate_group_id": str(group.get("candidate_group_id", "")),
            "target_pack_id": str(group.get("target_pack_id", "")),
            "rank_within_target": int(group.get("rank_within_target", 0) or 0),
            "candidate_ids": [str(item.get("candidate_id", "")) for item in clause_items],
            "insertion_line": line_number,
            "placement": placement,
        })

    if not insertions:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(source_bytes)
        outcome = "NO_CANDIDATES_TO_MATERIALIZE"
        inserted_clause_count = 0
    else:
        lines = source_text.splitlines(keepends=True)
        newline = _newline_for(source_text)
        if source_text and not lines:
            lines = [source_text]
        for line_number in sorted(insertions, reverse=True):
            if line_number > len(lines):
                raise ValueError(f"preview insertion line {line_number} exceeds source length {len(lines)}")
            clauses = insertions[line_number]
            placements = {str(item.get("insertion", {}).get("placement", "")) for item in clauses}
            if len(placements) != 1:
                raise ValueError(f"multiple placement kinds share source line {line_number}")
            placement = next(iter(placements))
            indent = _indent_at(lines, line_number)
            block = _render_block(clauses, placement=placement, indent=indent, newline=newline)
            lines.insert(line_number - 1, block)
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes("".join(lines).encode("utf-8"))
        outcome = "UNCERTIFIED_PREVIEW_MATERIALIZED"
        inserted_clause_count = sum(len(items) for items in insertions.values())

    uncovered_slots = [
        dict(item)
        for item in report.get("semantic_completion", {}).get("slots", [])
        if item.get("completion_state") == "UNCOVERED_REQUIRED_SLOT"
    ]
    complete_preview = bool(stage_d_eligible)
    certification_state = (
        "UNCERTIFIED_PREVIEW"
        if complete_preview
        else "PARTIAL_UNCERTIFIED_PREVIEW"
    )
    if not complete_preview and outcome == "UNCERTIFIED_PREVIEW_MATERIALIZED":
        outcome = "PARTIAL_UNCERTIFIED_PREVIEW_MATERIALIZED"
    warning = (
        "This file contains a complete but unverified Stage D candidate envelope. "
        "Run Frama-C/WP or Stage E before treating any clause as valid."
        if complete_preview
        else
        "This file contains only the statically admissible subset of an incomplete "
        "Stage D semantic-completion result. Missing completion slots are listed "
        "in this manifest. Run Frama-C/WP only as an exploratory preview and do "
        "not treat the file as a complete or verified specification."
    )
    manifest = {
        "schema_version": "abducespec.stageD.preview.v4",
        "materialization_version": PREVIEW_MATERIALIZATION_VERSION,
        "status": "COMPLETED",
        "outcome": outcome,
        "certification_state": certification_state,
        "warning": warning,
        "stage_d_eligible": stage_d_eligible,
        "preview_materializable": preview_materializable or stage_d_eligible,
        "semantic_completion_complete": complete_preview,
        "semantic_completion_coverage": float(summary.get("semantic_completion_coverage", 0.0)),
        "objective_pack_coverage": float(summary.get("objective_pack_coverage", 0.0)),
        "num_uncovered_completion_slots": len(uncovered_slots),
        "uncovered_completion_slots": uncovered_slots,
        "num_uncovered_demands": int(summary.get("num_uncovered_demands", 0) or 0),
        "uncovered_demand_ids": list(summary.get("preview_uncovered_demand_ids", []) or []),
        "num_omitted_target_packs": int(summary.get("num_preview_omitted_packs", 0) or 0),
        "omitted_target_pack_ids": list(summary.get("preview_omitted_pack_ids", []) or []),
        "source": {
            "path": str(source),
            "sha256": source_hash,
            "size_bytes": len(source_bytes),
        },
        "stage_d_report": {
            "path": str(report_path),
            "sha256": sha256_file(report_path),
            "revision": report.get("implementation", {}).get("revision", ""),
            "pipeline_id": report.get("implementation", {}).get("pipeline_id", ""),
        },
        "output": {
            "path": str(output),
            "sha256": sha256_file(output),
            "size_bytes": output.stat().st_size,
        },
        "selected_groups": selected_records,
        "num_selected_groups": len(selected_records),
        "num_inserted_clauses": inserted_clause_count,
        "skipped_duplicate_candidate_ids": skipped_duplicates,
        "source_bytes_preserved_except_inserted_acsl_comments": True,
    }
    if manifest_path:
        dump_json(manifest_path, manifest, compact=False)
    return manifest


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--file", required=True, help="C source used by the Stage D report")
    parser.add_argument("--stage-d-report", required=True, help="completed Stage D JSON report")
    parser.add_argument("--out", required=True, help="new C file that receives the ACSL preview")
    parser.add_argument("--manifest", default="", help="optional preview provenance JSON")
    parser.add_argument(
        "--require-complete",
        action="store_true",
        help="refuse materialization unless stage_d_eligible=true",
    )
    parser.add_argument("--print", dest="print_manifest", action="store_true")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    try:
        manifest = materialize_preview(
            source_file=args.file,
            stage_d_report_path=args.stage_d_report,
            out_file=args.out,
            manifest_path=args.manifest,
            require_complete=args.require_complete,
        )
    except Exception as exc:
        print(f"Stage D preview ERROR: {type(exc).__name__}: {exc}")
        return 2
    if args.print_manifest:
        print(json.dumps(manifest, indent=2, ensure_ascii=False))
    print(
        "Stage D preview: "
        f"outcome={manifest.get('outcome')} groups={manifest.get('num_selected_groups', 0)} "
        f"clauses={manifest.get('num_inserted_clauses', 0)} "
        f"certification={manifest.get('certification_state')}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

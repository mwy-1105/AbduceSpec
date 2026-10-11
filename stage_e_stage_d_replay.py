"""Stage-D selected-baseline replay for AbduceSpec StageE.12.14.

A user-visible Stage-D selected baseline C is never an input to Stage E.  Instead this
module replays the historical Stage-D emitter semantics directly from the
original C source plus Stage-D JSON.  The replay is versioned by Stage-D
pipeline so Stage E can preserve exactly the metric-facing baseline produced by
that Stage-D lineage before adding any Stage-E clauses.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from typing import Any, Dict, Iterable, List, Mapping, MutableMapping, Sequence, Set, Tuple

from stage_e_build import STAGE_D_SELECTION_COMPAT_VERSION, STAGE_D_SELECTION_POLICY_BY_PIPELINE
from stage_e_semantic_equivalence import semantic_key

COMPONENT_REVISION = "StageE.12.14"

_FUNCTION_ORDER = {"REQUIRES": 0, "ASSIGNS": 1, "ENSURES": 2}
_LOOP_ORDER = {"LOOP_INVARIANT": 0, "LOOP_ASSIGNS": 1, "LOOP_VARIANT": 2}


def _stable_id(prefix: str, *parts: Any) -> str:
    blob = "\x1f".join(str(x) for x in parts)
    return f"{prefix}:{hashlib.sha256(blob.encode('utf-8', errors='replace')).hexdigest()[:20]}"


def compact(text: str) -> str:
    return "".join(str(text or "").split())


def _newline_for(text: str) -> str:
    first = text.find("\n")
    if first > 0 and text[first - 1] == "\r":
        return "\r\n"
    return "\n"


def _indent_at(lines: Sequence[str], line_number: int) -> str:
    if line_number < 1 or line_number > len(lines):
        return ""
    line = lines[line_number - 1]
    return line[: len(line) - len(line.lstrip(" \t"))]


def _render_block(items: Sequence[Mapping[str, Any]], *, placement: str, indent: str, newline: str) -> str:
    order = _LOOP_ORDER if placement == "BEFORE_LOOP" else _FUNCTION_ORDER
    ordered = sorted(items, key=lambda x: (order.get(str(x.get("clause_kind", "")), 99), str(x.get("candidate_id", ""))))
    clauses = [str(x.get("rendered_acsl", "")).strip() for x in ordered if str(x.get("rendered_acsl", "")).strip()]
    if not clauses:
        return ""
    if len(clauses) == 1:
        return f"{indent}/*@ {clauses[0]} */{newline}"
    parts = [f"{indent}/*@{newline}"]
    parts.extend(f"{indent}  {clause}{newline}" for clause in clauses)
    parts.append(f"{indent}*/{newline}")
    return "".join(parts)


def _pipeline(stage_d: Mapping[str, Any]) -> str:
    impl = stage_d.get("implementation", {})
    return str(impl.get("pipeline_id", "")) if isinstance(impl, Mapping) else ""


def _revision(stage_d: Mapping[str, Any]) -> str:
    impl = stage_d.get("implementation", {})
    return str(impl.get("revision", "")) if isinstance(impl, Mapping) else ""


def selection_policy(stage_d: Mapping[str, Any]) -> str:
    # Patched D3.8 keeps the public V9 pipeline for downstream compatibility but
    # explicitly declares its target-local selection semantics in the report.
    # Prefer that authenticated report field when recognized; historical D3.5-
    # D3.8 reports without it continue to use the versioned pipeline mapping.
    generation = stage_d.get("generation", {})
    declared = str(generation.get("selection_policy_version", "")) if isinstance(generation, Mapping) else ""
    if declared == "OBJECTIVE_COMPLETE_FIRST_SLOT_COMPATIBLE_V3":
        return "OBJECTIVE_COMPLETE_FIRST_SLOT_COMPATIBLE_GLOBAL_AND_HOST_DEDUP_V3"
    pipeline = _pipeline(stage_d)
    if pipeline not in STAGE_D_SELECTION_POLICY_BY_PIPELINE:
        raise ValueError(f"unsupported Stage-D selected-baseline lineage: {pipeline or '<missing>'}")
    return STAGE_D_SELECTION_POLICY_BY_PIPELINE[pipeline]


def select_stage_d_baseline_groups(stage_d: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    """Versioned one-best-group-per-target selection used by Stage-D selected baseline."""
    policy = selection_policy(stage_d)
    by_target: Dict[str, List[Mapping[str, Any]]] = {}
    for raw in stage_d.get("candidate_groups", []) or []:
        if not isinstance(raw, Mapping):
            continue
        if raw.get("status") != "STATICALLY_ADMISSIBLE" or not bool(raw.get("group_complete", False)):
            continue
        if not list(raw.get("clause_ids", []) or []):
            continue
        by_target.setdefault(str(raw.get("target_pack_id", "")), []).append(raw)

    selected: List[Mapping[str, Any]] = []
    objective_first = policy.startswith("OBJECTIVE_")
    for target, groups in sorted(by_target.items()):
        if objective_first:
            groups = sorted(
                groups,
                key=lambda x: (
                    0 if bool(x.get("objective_complete", False)) else 1,
                    int(x.get("rank_within_target", 10**9) or 10**9),
                    -float((x.get("ranking", {}) or {}).get("score", 0.0) or 0.0),
                    str(x.get("candidate_group_id", "")),
                ),
            )
        else:
            # D3.6 changed the emitter to respect epistemic Stage-D rank first.
            # objective_complete remains only a tie-breaker after rank and score;
            # D3.7/D3.8 kept this emitter unchanged.
            groups = sorted(
                groups,
                key=lambda x: (
                    int(x.get("rank_within_target", 10**9) or 10**9),
                    -float((x.get("ranking", {}) or {}).get("score", 0.0) or 0.0),
                    0 if bool(x.get("objective_complete", False)) else 1,
                    str(x.get("candidate_group_id", "")),
                ),
            )
        if groups:
            selected.append(groups[0])
    return selected


def selected_stage_d_group_ids(stage_d: Mapping[str, Any]) -> List[str]:
    return sorted(str(g.get("candidate_group_id", "")) for g in select_stage_d_baseline_groups(stage_d) if str(g.get("candidate_group_id", "")))


@dataclass(frozen=True)
class StageDBaselineReplay:
    source_text: str
    manifest: Dict[str, Any]


def replay_stage_d_baseline(source_text: str, stage_d: Mapping[str, Any]) -> StageDBaselineReplay:
    """Replay Stage-D emitter semantics without consuming any baseline C file."""
    policy = selection_policy(stage_d)
    selected_groups = select_stage_d_baseline_groups(stage_d)
    candidates: Dict[str, Mapping[str, Any]] = {
        str(item.get("candidate_id", "")): item
        for item in stage_d.get("candidates", []) or []
        if isinstance(item, Mapping) and str(item.get("candidate_id", ""))
    }
    source_compact = compact(source_text)
    host_dedup = "GLOBAL_AND_HOST_DEDUP" in policy
    selected_rendered_keys: Set[Tuple[int, str, str]] = set()
    insertions: Dict[int, List[Mapping[str, Any]]] = {}
    selected_records: List[Dict[str, Any]] = []
    skipped_duplicates: List[str] = []
    effective_ids: List[str] = []

    for group in selected_groups:
        clause_items: List[Mapping[str, Any]] = []
        for raw_id in group.get("clause_ids", []) or []:
            cid = str(raw_id)
            candidate = candidates.get(cid)
            if not candidate:
                raise ValueError(f"selected group references missing candidate: {cid}")
            if candidate.get("status") != "STATICALLY_ADMISSIBLE" or str(candidate.get("certification_state", "UNCERTIFIED")) not in {"UNCERTIFIED", ""}:
                raise ValueError(f"selected candidate is not an admissible uncertified clause: {cid}")
            rendered = str(candidate.get("rendered_acsl", "")).strip()
            if not rendered:
                raise ValueError(f"selected candidate has no ACSL rendering: {cid}")
            # Historical Stage-D emitters use a translation-unit-wide compact
            # substring test.  Although conservative across repeated generic
            # clauses, parity requires Stage E to preserve this exact metric
            # baseline rather than silently changing the emitter semantics.
            if compact(rendered) in source_compact:
                skipped_duplicates.append(cid)
                continue
            insertion = candidate.get("insertion", {})
            if not isinstance(insertion, Mapping):
                raise ValueError(f"candidate has no insertion record: {cid}")
            line = int(insertion.get("entity_original_line", 0) or 0)
            placement = str(insertion.get("placement", ""))
            if host_dedup:
                dkey = (line, placement, compact(rendered))
                if dkey in selected_rendered_keys:
                    skipped_duplicates.append(cid)
                    continue
                selected_rendered_keys.add(dkey)
            clause_items.append(candidate)
        if not clause_items:
            continue
        placements = {str(item.get("insertion", {}).get("placement", "")) for item in clause_items}
        lines = {int(item.get("insertion", {}).get("entity_original_line", 0) or 0) for item in clause_items}
        if len(placements) != 1 or len(lines) != 1:
            raise ValueError(f"selected group has inconsistent insertion metadata: {group.get('candidate_group_id')}")
        placement = next(iter(placements)); line_number = next(iter(lines))
        if placement not in {"BEFORE_FUNCTION_DEFINITION", "BEFORE_LOOP"}:
            raise ValueError(f"unsupported baseline insertion placement: {placement}")
        if line_number <= 0:
            raise ValueError(f"invalid baseline insertion line: {line_number}")
        insertions.setdefault(line_number, []).extend(clause_items)
        ids = [str(item.get("candidate_id", "")) for item in clause_items if str(item.get("candidate_id", ""))]
        effective_ids.extend(ids)
        selected_records.append({
            "candidate_group_id": str(group.get("candidate_group_id", "")),
            "target_pack_id": str(group.get("target_pack_id", "")),
            "rank_within_target": int(group.get("rank_within_target", 0) or 0),
            "objective_complete": bool(group.get("objective_complete", False)),
            "candidate_ids": ids,
            "insertion_line": line_number,
            "placement": placement,
        })

    lines = source_text.splitlines(keepends=True)
    newline = _newline_for(source_text)
    rendered_records: List[Dict[str, Any]] = []
    for line_number in sorted(insertions, reverse=True):
        if line_number < 1 or line_number > len(lines):
            raise ValueError(f"baseline insertion line {line_number} exceeds source length {len(lines)}")
        clauses = insertions[line_number]
        placements = {str(item.get("insertion", {}).get("placement", "")) for item in clauses}
        if len(placements) != 1:
            raise ValueError(f"multiple placement kinds share source line {line_number}")
        placement = next(iter(placements))
        indent = _indent_at(lines, line_number)
        block = _render_block(clauses, placement=placement, indent=indent, newline=newline)
        lines.insert(line_number - 1, block)
        rendered_records.append({
            "line": line_number,
            "placement": placement,
            "candidate_ids": sorted(str(x.get("candidate_id", "")) for x in clauses if str(x.get("candidate_id", ""))),
            "rendered_block": block,
        })

    out = "".join(lines)
    manifest = {
        "materialization_id": _stable_id("dbaseline", _revision(stage_d), policy, sorted(effective_ids)),
        "selection_compatibility_version": STAGE_D_SELECTION_COMPAT_VERSION,
        "stage_d_revision": _revision(stage_d),
        "stage_d_pipeline_id": _pipeline(stage_d),
        "stage_d_emitter_compatibility_policy": policy,
        "selection_objective_complete_first": policy.startswith("OBJECTIVE_"),
        "global_source_duplicate_suppression": True,
        "same_host_duplicate_suppression": host_dedup,
        "selected_group_ids": sorted(str(g.get("candidate_group_id", "")) for g in selected_groups if str(g.get("candidate_group_id", ""))),
        "selected_groups": selected_records,
        "selected_candidate_ids": sorted(set(effective_ids)),
        "effective_stage_d_candidate_ids": sorted(set(effective_ids)),
        "skipped_preexisting_or_duplicate_candidate_ids": sorted(set(skipped_duplicates)),
        "num_selected_groups": len(selected_records),
        "num_inserted_candidates": len(set(effective_ids)),
        "num_skipped_candidates": len(set(skipped_duplicates)),
        "insertions": sorted(rendered_records, key=lambda x: (int(x["line"]), str(x["placement"]))),
        "preexisting_only": bool(selected_groups) and not effective_ids,
        "baseline_source_text_sha256": hashlib.sha256(out.encode("utf-8", errors="replace")).hexdigest(),
        "no_external_baseline_c_consumed": True,
        "no_external_baseline_c_used_as_synthesis_input": True,
    }
    return StageDBaselineReplay(source_text=out, manifest=manifest)


def _candidate_line(candidate: Mapping[str, Any]) -> Tuple[int, str]:
    insertion = candidate.get("insertion", {})
    if not isinstance(insertion, Mapping):
        raise ValueError(f"candidate has no insertion record: {candidate.get('candidate_id')}")
    placement = str(insertion.get("placement", ""))
    line = int(insertion.get("entity_original_line", 0) or insertion.get("function_original_line", 0) or 0)
    if placement not in {"BEFORE_FUNCTION_DEFINITION", "BEFORE_LOOP"} or line <= 0:
        raise ValueError(f"invalid insertion metadata for {candidate.get('candidate_id')}")
    return line, placement


def _host_key(candidate: Mapping[str, Any]) -> Tuple[int, str, str, str]:
    line, placement = _candidate_line(candidate)
    return line, placement, str(candidate.get("clause_kind", "")), semantic_key(candidate)


def materialize_stage_d_plus_e(
    *,
    source_text: str,
    baseline: StageDBaselineReplay,
    accepted_addition_ids: Sequence[str],
    candidates: Mapping[str, Mapping[str, Any]],
) -> StageDBaselineReplay:
    """Materialize baseline + additions while making baseline contraction impossible.

    With zero additions this returns the replayed Stage-D baseline byte-for-byte.
    With additions, every effective baseline candidate is force-retained; only the
    new additions are subject to duplicate suppression at their own host.
    """
    baseline_ids = [str(x) for x in baseline.manifest.get("effective_stage_d_candidate_ids", []) if str(x)]
    additions = [str(x) for x in accepted_addition_ids if str(x) and str(x) in candidates]
    if not additions:
        manifest = dict(baseline.manifest)
        manifest.update({
            "union_mode": "EXACT_STAGE_D_BASELINE_NO_E_ADDITIONS",
            "baseline_effective_candidate_ids": sorted(set(baseline_ids)),
            "addition_candidate_ids": [],
            "baseline_candidate_ids_preserved": sorted(set(baseline_ids)),
            "stage_d_baseline_preserved": True,
        })
        return StageDBaselineReplay(baseline.source_text, manifest)

    baseline_set = set(baseline_ids)
    insertion_map: Dict[Tuple[int, str], List[Mapping[str, Any]]] = {}
    seen_keys: Set[Tuple[int, str, str, str]] = set()
    selected: List[str] = []
    skipped_additions: List[str] = []

    # Baseline is authoritative: force every effective emitter candidate back
    # into the union, with no new duplicate interpretation.
    for cid in baseline_ids:
        cand = candidates.get(cid)
        if not cand:
            raise ValueError(f"effective Stage-D baseline candidate missing from report: {cid}")
        line, placement = _candidate_line(cand)
        key = _host_key(cand)
        seen_keys.add(key)
        insertion_map.setdefault((line, placement), []).append(cand)
        selected.append(cid)

    # New Stage-E clauses are host-local additions.  Do not use Stage-D's global
    # source substring rule here because two different functions may legitimately
    # share the same textual contract.
    source_compact_by_host: Dict[Tuple[int, str], str] = {}
    # We deliberately avoid parsing arbitrary source annotations.  If an
    # addition has the exact same host/kind/text as a baseline candidate, it is
    # redundant; otherwise the Stage-A trial already checked its own source
    # materialization and it is retained.
    for cid in additions:
        cand = candidates[cid]
        key = _host_key(cand)
        if key in seen_keys:
            skipped_additions.append(cid)
            continue
        line, placement = key[0], key[1]
        seen_keys.add(key)
        insertion_map.setdefault((line, placement), []).append(cand)
        selected.append(cid)

    lines = source_text.splitlines(keepends=True)
    newline = _newline_for(source_text)
    records: List[Dict[str, Any]] = []
    for (line, placement), items in sorted(insertion_map.items(), key=lambda x: x[0][0], reverse=True):
        if line < 1 or line > len(lines):
            raise ValueError(f"D+E union insertion line {line} exceeds source length {len(lines)}")
        indent = _indent_at(lines, line) if placement == "BEFORE_LOOP" else ""
        block = _render_block(items, placement=placement, indent=indent, newline=newline)
        lines.insert(line - 1, block)
        records.append({
            "line": line,
            "placement": placement,
            "candidate_ids": sorted(str(x.get("candidate_id", "")) for x in items if str(x.get("candidate_id", ""))),
            "rendered_block": block,
        })
    out = "".join(lines)
    preserved = baseline_set.issubset(set(selected))
    manifest = {
        "materialization_id": _stable_id("stage_d_plus_e", sorted(baseline_ids), sorted(additions)),
        "union_mode": "STAGE_D_BASELINE_PLUS_STAGE_E_ADDITIONS",
        "baseline_effective_candidate_ids": sorted(baseline_set),
        "addition_candidate_ids": sorted(set(additions)),
        "selected_candidate_ids": sorted(set(selected)),
        "skipped_addition_duplicate_candidate_ids": sorted(set(skipped_additions)),
        "baseline_candidate_ids_preserved": sorted(baseline_set & set(selected)),
        "stage_d_baseline_preserved": preserved,
        "num_inserted_candidates": len(set(selected)),
        "insertions": sorted(records, key=lambda x: (int(x["line"]), str(x["placement"]))),
        "baseline_source_text_sha256": baseline.manifest.get("baseline_source_text_sha256", ""),
        "final_source_text_sha256": hashlib.sha256(out.encode("utf-8", errors="replace")).hexdigest(),
        "no_external_baseline_c_consumed": True,
        "no_external_baseline_c_used_as_synthesis_input": True,
    }
    return StageDBaselineReplay(out, manifest)


def materialize_refined_portfolio(
    *,
    source_text: str,
    baseline: StageDBaselineReplay,
    retained_baseline_ids: Sequence[str],
    accepted_addition_ids: Sequence[str],
    candidates: Mapping[str, Mapping[str, Any]],
) -> StageDBaselineReplay:
    """Materialize the Stage-E refined semantic portfolio.

    Unlike the D+E proof lane, this metric-facing artifact may omit selected-D
    clauses only when the portfolio refiner supplied an explicit safe pruning
    decision (conservative semantic equivalence or same-host theory entailment).  The exact D
    baseline remains separately emitted and byte-stable for ablation.
    """
    baseline_ids=[str(x) for x in baseline.manifest.get("effective_stage_d_candidate_ids",[]) if str(x)]
    retained=[str(x) for x in retained_baseline_ids if str(x) in candidates]
    additions=[str(x) for x in accepted_addition_ids if str(x) in candidates]
    chosen=[]; seen=set(); skipped=[]
    for cid in retained+additions:
        cand=candidates[cid]; key=_host_key(cand)
        if key in seen:
            skipped.append(cid); continue
        seen.add(key); chosen.append(cid)
    insertion_map: Dict[Tuple[int,str],List[Mapping[str,Any]]]={}
    for cid in chosen:
        cand=candidates[cid]; line,placement=_candidate_line(cand)
        insertion_map.setdefault((line,placement),[]).append(cand)
    lines=source_text.splitlines(keepends=True); newline=_newline_for(source_text); records=[]
    for (line,placement),items in sorted(insertion_map.items(),key=lambda x:x[0][0],reverse=True):
        if line<1 or line>len(lines): raise ValueError(f"refined portfolio insertion line {line} exceeds source length {len(lines)}")
        indent=_indent_at(lines,line) if placement=="BEFORE_LOOP" else ""
        block=_render_block(items,placement=placement,indent=indent,newline=newline)
        lines.insert(line-1,block)
        records.append({"line":line,"placement":placement,"candidate_ids":sorted(str(x.get("candidate_id","")) for x in items if str(x.get("candidate_id",""))),"rendered_block":block})
    out="".join(lines)
    removed=sorted(set(baseline_ids)-set(retained))
    return StageDBaselineReplay(out,{
        "materialization_id":_stable_id("stage_e_refined_portfolio",sorted(chosen)),
        "mode":"STAGE_E_REFINED_SEMANTIC_PORTFOLIO",
        "baseline_effective_candidate_ids":sorted(set(baseline_ids)),
        "retained_baseline_candidate_ids":sorted(set(retained)),
        "removed_baseline_candidate_ids":removed,
        "accepted_novel_e_candidate_ids":sorted(set(additions)),
        "selected_candidate_ids":sorted(set(chosen)),
        "skipped_semantic_duplicate_candidate_ids":sorted(set(skipped)),
        "baseline_ablation_artifact_preserved":True,
        "stage_d_baseline_inclusion_preserved":not removed,
        "num_inserted_candidates":len(set(chosen)),
        "insertions":sorted(records,key=lambda x:(int(x["line"]),str(x["placement"]))),
        "baseline_source_text_sha256":baseline.manifest.get("baseline_source_text_sha256",""),
        "final_source_text_sha256":hashlib.sha256(out.encode("utf-8",errors="replace")).hexdigest(),
        "no_external_baseline_c_consumed":True,
        "no_external_baseline_c_used_as_synthesis_input":True,
    })


def materialize_stage_e_delta_only(
    *,
    source_text: str,
    accepted_addition_ids: Sequence[str],
    candidates: Mapping[str, Mapping[str, Any]],
) -> StageDBaselineReplay:
    """Materialize original C + Stage-E additions only for E-only ablation.

    This artifact is never used as a synthesis input or proof baseline.  It is
    emitted solely to make D, E-only, and refined-D-to-E experimental decompositions
    reproducible.
    """
    additions = [str(x) for x in accepted_addition_ids if str(x) and str(x) in candidates]
    insertion_map: Dict[Tuple[int, str], List[Mapping[str, Any]]] = {}
    seen: Set[Tuple[int, str, str, str]] = set()
    selected: List[str] = []
    skipped: List[str] = []
    for cid in additions:
        cand = candidates[cid]
        key = _host_key(cand)
        if key in seen:
            skipped.append(cid)
            continue
        seen.add(key)
        insertion_map.setdefault((key[0], key[1]), []).append(cand)
        selected.append(cid)
    lines = source_text.splitlines(keepends=True)
    newline = _newline_for(source_text)
    records: List[Dict[str, Any]] = []
    for (line, placement), items in sorted(insertion_map.items(), key=lambda x: x[0][0], reverse=True):
        if line < 1 or line > len(lines):
            raise ValueError(f"E-only insertion line {line} exceeds source length {len(lines)}")
        indent = _indent_at(lines, line) if placement == "BEFORE_LOOP" else ""
        block = _render_block(items, placement=placement, indent=indent, newline=newline)
        lines.insert(line - 1, block)
        records.append({
            "line": line,
            "placement": placement,
            "candidate_ids": sorted(str(x.get("candidate_id", "")) for x in items if str(x.get("candidate_id", ""))),
            "rendered_block": block,
        })
    out = "".join(lines)
    return StageDBaselineReplay(out, {
        "materialization_id": _stable_id("stage_e_delta", sorted(selected)),
        "mode": "ORIGINAL_SOURCE_PLUS_STAGE_E_DELTA_ONLY",
        "selected_candidate_ids": sorted(set(selected)),
        "skipped_duplicate_candidate_ids": sorted(set(skipped)),
        "insertions": sorted(records, key=lambda x: (int(x["line"]), str(x["placement"]))),
        "source_text_sha256": hashlib.sha256(out.encode("utf-8", errors="replace")).hexdigest(),
        "evaluation_only": True,
        "used_as_synthesis_input": False,
    })

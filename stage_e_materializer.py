"""Materialize arbitrary Stage-D candidate groups against the trusted source.

Unlike Stage-D preview emission, Stage E may combine several groups and may
probe a group independently.  All insertion coordinates remain coordinates of
the original trusted source, so blocks are accumulated first and inserted from
bottom to top without rebasing line numbers.
"""
from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Tuple

from stage_e_utils import compact_text, sorted_unique, stable_id

_FUNCTION_ORDER = {"REQUIRES": 0, "ASSIGNS": 1, "ENSURES": 2}
_LOOP_ORDER = {"LOOP_INVARIANT": 0, "LOOP_ASSIGNS": 1, "LOOP_VARIANT": 2}


@dataclass(frozen=True)
class MaterializationResult:
    source_text: str
    manifest: Dict[str, Any]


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


def _render_block(items: Sequence[Mapping[str, Any]], *, placement: str, indent: str, newline: str) -> str:
    order = _LOOP_ORDER if placement == "BEFORE_LOOP" else _FUNCTION_ORDER
    ordered = sorted(
        items,
        key=lambda x: (order.get(str(x.get("clause_kind", "")), 99), str(x.get("candidate_id", ""))),
    )
    clauses = [str(x.get("rendered_acsl", "")).strip() for x in ordered if str(x.get("rendered_acsl", "")).strip()]
    if not clauses:
        return ""
    if len(clauses) == 1:
        return f"{indent}/*@ {clauses[0]} */{newline}"
    parts = [f"{indent}/*@{newline}"]
    parts.extend(f"{indent}  {clause}{newline}" for clause in clauses)
    parts.append(f"{indent}*/{newline}")
    return "".join(parts)


def _candidate_line(candidate: Mapping[str, Any]) -> Tuple[int, str]:
    insertion = candidate.get("insertion", {})
    if not isinstance(insertion, Mapping):
        raise ValueError(f"candidate has no insertion record: {candidate.get('candidate_id')}")
    placement = str(insertion.get("placement", ""))
    if placement == "BEFORE_LOOP":
        line = int(insertion.get("entity_original_line", 0) or 0)
    elif placement == "BEFORE_FUNCTION_DEFINITION":
        line = int(insertion.get("function_original_line", insertion.get("entity_original_line", 0)) or 0)
    else:
        raise ValueError(
            f"unsupported Stage-D insertion placement {placement!r} for {candidate.get('candidate_id')}"
        )
    if line <= 0:
        raise ValueError(f"invalid insertion line for {candidate.get('candidate_id')}: {line}")
    return line, placement


def _line_start_offset(text: str, line_number: int) -> int:
    if line_number <= 1:
        return 0
    offset = 0
    for _ in range(line_number - 1):
        found = text.find("\n", offset)
        if found < 0:
            return len(text)
        offset = found + 1
    return offset


def _strip_comment_only_gap(text: str) -> str:
    # Contracts may be separated from the host by whitespace and ordinary
    # explanatory comments.  Any preprocessor/C token means the annotation no
    # longer belongs to this insertion coordinate.
    value = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    value = re.sub(r"//[^\n]*", "", value)
    return value.strip()


def _preexisting_at_host(source_text: str, candidate: Mapping[str, Any]) -> bool:
    """Check exact-clause preexistence at the candidate's own host only.

    A translation-unit-wide substring test is unsound for common contracts such
    as ``requires \\valid(p);`` because the same clause may legitimately appear
    on many functions.  We associate only an ACSL annotation whose trailing gap
    to the target function/loop contains no C/preprocessor token.
    """
    rendered = compact_text(str(candidate.get("rendered_acsl", "")))
    if not rendered:
        return False
    line, _ = _candidate_line(candidate)
    target_offset = _line_start_offset(source_text, line)
    prefix = source_text[:target_offset]
    matches = list(re.finditer(r"/\*@.*?\*/|//@[^\n]*", prefix, flags=re.DOTALL))
    for match in reversed(matches):
        gap = prefix[match.end():]
        if _strip_comment_only_gap(gap):
            break
        if rendered in compact_text(match.group(0)):
            return True
    return False


def group_semantic_key(group: Mapping[str, Any], candidates: Mapping[str, Mapping[str, Any]]) -> str:
    parts: List[Tuple[Any, ...]] = []
    for cid in group.get("clause_ids", []) or []:
        candidate = candidates.get(str(cid))
        if not candidate:
            parts.append(("MISSING", str(cid)))
            continue
        line, placement = _candidate_line(candidate)
        parts.append((line, placement, str(candidate.get("clause_kind", "")), compact_text(candidate.get("rendered_acsl", ""))))
    return stable_id("gsem", sorted(parts))




def _structural_conflicts(
    insertion_map: Mapping[Tuple[int, str], Sequence[Mapping[str, Any]]]
) -> List[Dict[str, Any]]:
    """Detect combinations that are structurally inadmissible before Frama-C.

    Stage-D groups are hypotheses and may contain mutually alternative frame
    clauses for the same function.  Combining two distinct function-level
    ``assigns`` clauses in one ACSL behavior is not a sound way to compose those
    alternatives and has repeatedly produced annotation failures.  E1.7 does
    not silently merge or discard either hypothesis; it reports the conflict so
    E3 can split the host envelope and let exact WP adjudicate each alternative.
    """
    conflicts: List[Dict[str, Any]] = []
    for (line, placement), items in sorted(insertion_map.items()):
        if placement != "BEFORE_FUNCTION_DEFINITION":
            continue
        assigns = [x for x in items if str(x.get("clause_kind", "")) == "ASSIGNS"]
        distinct = {}
        for item in assigns:
            rendered = compact_text(str(item.get("rendered_acsl", "")))
            if rendered:
                distinct.setdefault(rendered, []).append(str(item.get("candidate_id", "")))
        if len(distinct) > 1:
            conflicts.append({
                "kind": "MULTIPLE_DISTINCT_FUNCTION_ASSIGNS",
                "line": int(line),
                "placement": placement,
                "candidate_ids": sorted_unique(cid for ids in distinct.values() for cid in ids if cid),
                "rendered_variants": sorted(distinct),
                "policy": "SPLIT_ALTERNATIVES_DO_NOT_REWRITE_SEMANTICS",
            })
    return conflicts


def materialize_groups(
    source_text: str,
    groups: Sequence[Mapping[str, Any]],
    candidates: Mapping[str, Mapping[str, Any]],
) -> MaterializationResult:
    lines = source_text.splitlines(keepends=True)
    newline = _newline_for(source_text)
    insertion_map: Dict[Tuple[int, str], List[Mapping[str, Any]]] = {}
    selected_candidate_ids: List[str] = []
    skipped_duplicates: List[str] = []
    missing_candidates: List[str] = []
    seen_inserted = set()

    for group in groups:
        for raw_id in group.get("clause_ids", []) or []:
            cid = str(raw_id)
            candidate = candidates.get(cid)
            if not candidate:
                missing_candidates.append(cid)
                continue
            if str(candidate.get("status", "")) != "STATICALLY_ADMISSIBLE":
                raise ValueError(f"candidate is not statically admissible: {cid}")
            if str(candidate.get("certification_state", "UNCERTIFIED")) not in {"UNCERTIFIED", ""}:
                # Stage E consumes D hypotheses; a future already-certified D field
                # must not be silently reinterpreted under E's proof context.
                raise ValueError(f"unexpected pre-certified Stage-D candidate: {cid}")
            rendered = str(candidate.get("rendered_acsl", "")).strip()
            if not rendered:
                raise ValueError(f"candidate has no ACSL rendering: {cid}")
            line, placement = _candidate_line(candidate)
            key = (line, placement, str(candidate.get("clause_kind", "")), compact_text(rendered))
            if _preexisting_at_host(source_text, candidate):
                skipped_duplicates.append(cid)
                continue
            if key in seen_inserted:
                skipped_duplicates.append(cid)
                continue
            seen_inserted.add(key)
            insertion_map.setdefault((line, placement), []).append(candidate)
            selected_candidate_ids.append(cid)

    if missing_candidates:
        raise ValueError("candidate group references missing candidates: " + ", ".join(sorted_unique(missing_candidates)))

    output = list(lines)
    records: List[Dict[str, Any]] = []
    for (line, placement), clause_items in sorted(insertion_map.items(), key=lambda item: item[0][0], reverse=True):
        if line < 1 or line > len(lines):
            raise ValueError(f"insertion line {line} outside source line range 1..{len(lines)}")
        indent = _indent_at(lines, line) if placement == "BEFORE_LOOP" else ""
        block = _render_block(clause_items, placement=placement, indent=indent, newline=newline)
        output.insert(line - 1, block)
        records.append({
            "line": line,
            "placement": placement,
            "candidate_ids": sorted(str(x.get("candidate_id", "")) for x in clause_items),
            "rendered_block": block,
        })

    structural_conflicts = _structural_conflicts(insertion_map)
    manifest = {
        "materialization_id": stable_id(
            "mat",
            sorted(str(g.get("candidate_group_id", "")) for g in groups),
            sorted(selected_candidate_ids),
        ),
        "candidate_group_ids": sorted(str(g.get("candidate_group_id", "")) for g in groups if str(g.get("candidate_group_id", ""))),
        "selected_candidate_ids": sorted_unique(selected_candidate_ids),
        "skipped_preexisting_or_duplicate_candidate_ids": sorted_unique(skipped_duplicates),
        "num_inserted_candidates": len(set(selected_candidate_ids)),
        "num_skipped_candidates": len(set(skipped_duplicates)),
        "insertions": sorted(records, key=lambda x: (int(x["line"]), str(x["placement"]))),
        "preexisting_only": bool(groups) and not selected_candidate_ids,
        "structural_conflicts": structural_conflicts,
        "structural_preflight_clear": not structural_conflicts,
    }
    return MaterializationResult("".join(output), manifest)

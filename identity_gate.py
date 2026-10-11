"""Central Stage-B definition-ID inventory and fail-closed uniqueness gate."""
from __future__ import annotations

from collections import defaultdict
from typing import Any, Dict, List, Mapping, Sequence, Tuple


_PATHS: Sequence[Tuple[Tuple[str, ...], str, str]] = (
    (("program_index", "functions"), "entity_id", "FUNCTION"),
    (("program_index", "loops"), "entity_id", "LOOP"),
    (("program_index", "calls"), "entity_id", "CALL"),
    (("program_index", "statements"), "entity_id", "STATEMENT"),
    (("program_index", "globals"), "entity_id", "GLOBAL"),
    (("program_index", "function_declarations"), "entity_id", "FUNCTION_DECLARATION"),
    (("program_index", "type_declarations"), "entity_id", "TYPE_DECLARATION"),
    (("forward_evidence", "facts"), "entity_id", "EVIDENCE_FACT"),
    (("forward_evidence", "annotations"), "annotation_id", "ANNOTATION"),
    (("forward_evidence", "function_summaries"), "summary_id", "FUNCTION_SUMMARY"),
    (("forward_evidence", "call_effects"), "call_effect_id", "CALL_EFFECT"),
    (("program_index", "call_graph", "sccs"), "scc_id", "CALL_GRAPH_SCC"),
)


def _items(root: Mapping[str, Any], path: Sequence[str]) -> List[Mapping[str, Any]]:
    value: Any = root
    for key in path:
        if not isinstance(value, Mapping):
            return []
        value = value.get(key, [])
    return [item for item in value if isinstance(item, Mapping)] if isinstance(value, list) else []


def definition_id_inventory(report_or_parts: Mapping[str, Any]) -> Dict[str, Any]:
    # Accept either a full report or a {program_index, forward_evidence} partial report.
    occurrences: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    missing: List[Dict[str, Any]] = []
    total = 0
    def record(value: str, descriptor: Dict[str, Any]) -> None:
        nonlocal total
        total += 1
        if not value:
            missing.append(descriptor)
        else:
            occurrences[value].append(descriptor)

    for path, key, kind in _PATHS:
        for ordinal, item in enumerate(_items(report_or_parts, path)):
            record(
                str(item.get(key, "")),
                {
                    "kind": kind,
                    "collection": ".".join(path),
                    "ordinal": ordinal,
                    "function": item.get("function") or item.get("name") or "",
                    "line": item.get("original_line") or item.get("line"),
                    "normalized_text": item.get("normalized_text") or item.get("expression") or item.get("text") or "",
                },
            )

    # Case nodes are nested under switch control models.  A switch_id is a
    # reference to the defining GUARD evidence fact, so it must not be counted
    # twice.  Each case_id is a separately defined Stage-B entity.
    control_models = report_or_parts.get("forward_evidence", {}).get("control_models", {})
    switches = control_models.get("switches", []) if isinstance(control_models, Mapping) else []
    for switch_ordinal, switch in enumerate(switches if isinstance(switches, list) else []):
        if not isinstance(switch, Mapping):
            continue
        for case_ordinal, case in enumerate(switch.get("cases", []) if isinstance(switch.get("cases", []), list) else []):
            if not isinstance(case, Mapping):
                continue
            record(
                str(case.get("case_id", "")),
                {
                    "kind": "SWITCH_CASE",
                    "collection": "forward_evidence.control_models.switches.cases",
                    "ordinal": [switch_ordinal, case_ordinal],
                    "function": case.get("function", ""),
                    "line": case.get("original_line") or case.get("line"),
                    "normalized_text": case.get("label_expression") or case.get("label_kind") or "",
                },
            )
    duplicates = [
        {"definition_id": value, "occurrences": entries}
        for value, entries in sorted(occurrences.items()) if len(entries) > 1
    ]
    unique = len(occurrences)
    passed = not missing and not duplicates and total == unique
    return {
        "policy": "ALL_STAGE_B_DEFINITION_IDS_GLOBALLY_UNIQUE",
        "definition_ids_total": total,
        "definition_ids_unique": unique,
        "stable_ids_nonempty": not missing,
        "stable_ids_unique": not duplicates and total == unique,
        "gate_passed": passed,
        "missing_definition_ids": missing,
        "duplicate_definition_ids": duplicates,
        "duplicate_definition_id_count": len(duplicates),
    }

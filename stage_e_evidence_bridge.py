"""Cross-stage deterministic evidence bridge for AbduceSpec StageE.12.14.

Stage B already contains source-derived GUARD/WRITE/RETURN/READ facts.  Stage D
contains typed target packs and semantic transitions.  Stage E uses this module
to join those two evidence spaces by stable function/source coordinates.  The
bridge never parses an oracle and never consumes a Stage-D preview C file.
"""
from __future__ import annotations

COMPONENT_REVISION = "StageE.12.14"

from collections import defaultdict
import re
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Tuple

from stage_e_build import EVIDENCE_BRIDGE_POLICY_VERSION
from stage_e_utils import as_list, as_mapping, sorted_unique


def _compact(value: Any) -> str:
    return re.sub(r"\s+", "", str(value or ""))


def _fact_id(fact: Mapping[str, Any]) -> str:
    return str(fact.get("entity_id", "") or fact.get("fact_id", "") or fact.get("id", ""))


def _fact_kind(fact: Mapping[str, Any]) -> str:
    return str(fact.get("fact_type", "") or fact.get("kind", "")).upper()


def stage_b_function_facts(stage_b: Mapping[str, Any]) -> Dict[str, List[Dict[str, Any]]]:
    """Return certification-eligible Stage-B forward facts indexed by function."""
    forward = as_mapping(stage_b.get("forward_evidence"))
    raw = as_list(forward.get("facts"))
    if not raw:
        # Tolerate reports that retain the same evidence under a nested program
        # evidence record.  This is intentionally schema-tolerant, not heuristic
        # benchmark logic.
        for key in ("program_evidence", "evidence", "analysis"):
            node = as_mapping(stage_b.get(key))
            raw.extend(as_list(as_mapping(node.get("forward_evidence")).get("facts")))
    out: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    for item in raw:
        if not isinstance(item, Mapping):
            continue
        fn = str(item.get("function", ""))
        if not fn:
            continue
        eligible = item.get("eligible_for_certification")
        if eligible is False:
            continue
        rec = dict(item)
        rec["bridge_fact_id"] = _fact_id(item)
        rec["bridge_fact_kind"] = _fact_kind(item)
        out[fn].append(rec)
    for fn in list(out):
        out[fn].sort(key=lambda x: (
            int(x.get("original_line", x.get("line", 0)) or 0),
            str(x.get("bridge_fact_kind", "")),
            str(x.get("bridge_fact_id", "")),
        ))
    return dict(out)


def transition_stage_b_support(
    transition: Mapping[str, Any],
    facts: Sequence[Mapping[str, Any]],
    *,
    line_slack: int = 1,
) -> List[str]:
    """Find Stage-B facts that corroborate a Stage-D semantic transition.

    Matching requires same fact class and either the same source line or a very
    small source-coordinate neighborhood, plus expression/target agreement when
    those fields are available.  The bridge is deliberately conservative.
    """
    kind = str(transition.get("fact_type", "")).upper()
    line = int(transition.get("original_line", 0) or 0)
    exprs = {
        _compact(transition.get("expression")),
        _compact(transition.get("value")),
        _compact(transition.get("target")),
    } - {""}
    ids: List[str] = []
    for fact in facts:
        if kind and _fact_kind(fact) != kind:
            continue
        fline = int(fact.get("original_line", fact.get("line", 0)) or 0)
        if line and fline and abs(fline - line) > max(0, int(line_slack)):
            continue
        fexprs = {
            _compact(fact.get("expression")),
            _compact(fact.get("value")),
            _compact(fact.get("target")),
            _compact(fact.get("normalized_text")),
        } - {""}
        if exprs and fexprs and not (exprs & fexprs):
            # A WRITE frequently splits target/value into separate B facts.  A
            # matching target is sufficient even when normalized expressions differ.
            if _compact(transition.get("target")) not in fexprs:
                continue
        fid = _fact_id(fact)
        if fid:
            ids.append(fid)
    return sorted_unique(ids)


def function_bridge_summary(stage_b: Mapping[str, Any], function: str) -> Dict[str, Any]:
    by_fn = stage_b_function_facts(stage_b)
    facts = by_fn.get(function, [])
    counts: Dict[str, int] = defaultdict(int)
    for fact in facts:
        counts[_fact_kind(fact)] += 1
    return {
        "policy_version": EVIDENCE_BRIDGE_POLICY_VERSION,
        "function": function,
        "num_facts": len(facts),
        "fact_kind_counts": dict(sorted(counts.items())),
        "fact_ids": sorted_unique(_fact_id(x) for x in facts if _fact_id(x)),
    }


def bridge_report(stage_b: Mapping[str, Any]) -> Dict[str, Any]:
    by_fn = stage_b_function_facts(stage_b)
    return {
        "policy_version": EVIDENCE_BRIDGE_POLICY_VERSION,
        "num_functions": len(by_fn),
        "num_facts": sum(len(v) for v in by_fn.values()),
        "functions": {
            fn: {
                "num_facts": len(facts),
                "fact_kind_counts": {
                    kind: sum(1 for f in facts if _fact_kind(f) == kind)
                    for kind in sorted(set(_fact_kind(f) for f in facts))
                },
            }
            for fn, facts in sorted(by_fn.items())
        },
        "oracle_used": False,
        "stage_d_preview_c_used": False,
    }

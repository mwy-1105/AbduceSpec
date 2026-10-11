"""Residual-coverage analysis for AbduceSpec StageE.12.14.

Stage C describes proof/specification demands; Stage D describes the candidate
envelope, semantic-completion slots, and the selected metric baseline.  Stage E
must not search the entire specification space again.  This module computes the
part that is *still uncovered after Stage D* and therefore defines Stage E's
legitimate search boundary.
"""
from __future__ import annotations

from collections import defaultdict
import re
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Set, Tuple

from stage_e_build import RESIDUAL_MAP_POLICY_VERSION
from stage_e_utils import as_list, as_mapping, sorted_unique

COMPONENT_REVISION = "StageE.12.14"


def _norm_kind(value: Any) -> str:
    x = str(value or "").strip().upper().replace(" ", "_")
    aliases = {
        "POSTCONDITION": "ENSURES",
        "PRECONDITION": "REQUIRES",
        "INVARIANT": "LOOP_INVARIANT",
        "VARIANT": "LOOP_VARIANT",
        "LOOPINVARIANT": "LOOP_INVARIANT",
        "LOOPVARIANT": "LOOP_VARIANT",
        "LOOPASSIGNS": "LOOP_ASSIGNS",
    }
    return aliases.get(x, x)


def _candidate_map(stage_d: Mapping[str, Any]) -> Dict[str, Mapping[str, Any]]:
    return {
        str(x.get("candidate_id", "")): x
        for x in as_list(stage_d.get("candidates"))
        if isinstance(x, Mapping) and str(x.get("candidate_id", ""))
    }


def _group_map(stage_d: Mapping[str, Any]) -> Dict[str, Mapping[str, Any]]:
    return {
        str(x.get("candidate_group_id", "")): x
        for x in as_list(stage_d.get("candidate_groups"))
        if isinstance(x, Mapping) and str(x.get("candidate_group_id", ""))
    }


def _function_from_candidate(candidate: Mapping[str, Any]) -> str:
    return str(candidate.get("target_function", "") or candidate.get("function", ""))


def _feature_set_for_clause(candidate: Mapping[str, Any]) -> Set[str]:
    kind = _norm_kind(candidate.get("clause_kind"))
    text = str(candidate.get("rendered_acsl", ""))
    compact = re.sub(r"\s+", "", text)
    features: Set[str] = set()
    if kind:
        features.add(kind)
    if kind == "ENSURES":
        if r"\result" in text:
            features.add("RESULT_RELATION")
        if r"\old(" in text or r"\at(" in text:
            features.add("PRE_POST_RELATION")
        if "->" in text or "[" in text or "*" in text:
            features.add("STATE_OR_OUTPUT_RELATION")
        if re.search(r"(?:<=|>=|<|>)", text):
            features.add("RANGE_RELATION")
        if re.search(r"\\result\s*==", text):
            features.add("RESULT_EQUALITY")
        if "==>" in compact or "behavior" in text.lower():
            features.add("PATH_CONDITIONAL_RELATION")
    elif kind in {"ASSIGNS", "LOOP_ASSIGNS"}:
        features.add("FRAME_RELATION")
    elif kind == "LOOP_INVARIANT":
        features.add("INDUCTIVE_LOOP_RELATION")
    elif kind == "LOOP_VARIANT":
        features.add("TERMINATION_RELATION")
    elif kind == "REQUIRES":
        features.add("INPUT_DOMAIN_RELATION")
    return features


def _function_return_nonvoid(pack: Mapping[str, Any]) -> bool:
    fn = as_mapping(pack.get("function"))
    for key in ("return_type", "type", "result_type"):
        value = str(fn.get(key, "") or "").strip()
        if value:
            return value != "void"
    decl = str(fn.get("declaration", "") or fn.get("signature", ""))
    if decl:
        return not bool(re.match(r"^\s*void\b", decl))
    summary = as_mapping(pack.get("function_summary"))
    return bool(as_list(summary.get("return_cases")) or as_list(summary.get("return_expressions")))


def _expected_features(pack: Mapping[str, Any]) -> Set[str]:
    expected: Set[str] = set()
    slot = _norm_kind(pack.get("interface_slot"))
    if slot:
        expected.add(slot)
    if _function_return_nonvoid(pack):
        expected.add("RESULT_RELATION")
    summary = as_mapping(pack.get("function_summary"))
    writes = [str(x) for x in as_list(summary.get("effect_write_expressions")) if str(x)]
    if not writes:
        # Fall back to abstract/non-local writes only when available.
        writes = [str(x) for x in as_list(summary.get("abstract_effect_write_expressions")) if str(x)]
    if writes:
        expected.add("STATE_OR_OUTPUT_RELATION")
        expected.add("FRAME_RELATION")
    if as_list(summary.get("loop_ids")):
        expected.add("INDUCTIVE_LOOP_RELATION")
        expected.add("TERMINATION_RELATION")
    for req in as_list(pack.get("completion_requirements")):
        if not isinstance(req, Mapping) or not bool(req.get("required", False)):
            continue
        role = str(req.get("completion_role", "")).upper()
        slot = _norm_kind(req.get("interface_slot"))
        if slot:
            expected.add(slot)
        if "RETURN" in role or str(req.get("subject", "")) == r"\result":
            expected.add("RESULT_RELATION")
        if any(word in role for word in ("EFFECT", "STATE", "OUTPUT", "WRITE")):
            expected.add("STATE_OR_OUTPUT_RELATION")
    return expected


def build_residual_map(
    *,
    stage_c: Mapping[str, Any],
    stage_d: Mapping[str, Any],
    baseline_manifest: Mapping[str, Any],
) -> Dict[str, Any]:
    candidates = _candidate_map(stage_d)
    groups = _group_map(stage_d)
    selected_group_ids = set(str(x) for x in as_list(baseline_manifest.get("selected_group_ids")) if str(x))
    selected_candidate_ids = set(str(x) for x in as_list(baseline_manifest.get("effective_stage_d_candidate_ids")) if str(x))

    covered_demands: Set[str] = set()
    covered_completion: Set[str] = set()
    selected_objective_incomplete: List[str] = []
    selected_features_by_function: Dict[str, Set[str]] = defaultdict(set)
    selected_kinds_by_function: Dict[str, Set[str]] = defaultdict(set)

    for gid in selected_group_ids:
        g = groups.get(gid, {})
        covered_demands.update(str(x) for x in as_list(g.get("covered_demand_ids")) if str(x))
        covered_completion.update(str(x) for x in as_list(g.get("covered_completion_slot_ids")) if str(x))
        # Older Stage-D groups sometimes only expose source IDs.  They are
        # considered covered only when the group says its objective is complete.
        if bool(g.get("objective_complete", False)):
            covered_demands.update(str(x) for x in as_list(g.get("demand_ids")) if str(x))
            covered_completion.update(str(x) for x in as_list(g.get("completion_slot_ids")) if str(x))
        else:
            selected_objective_incomplete.append(gid)

    for cid in selected_candidate_ids:
        c = candidates.get(cid, {})
        fn = _function_from_candidate(c)
        if not fn:
            continue
        selected_features_by_function[fn].update(_feature_set_for_clause(c))
        kind = _norm_kind(c.get("clause_kind"))
        if kind:
            selected_kinds_by_function[fn].add(kind)

    # Stage-C residual demands.
    demand_records: Dict[str, Dict[str, Any]] = {}
    residual_demand_ids: List[str] = []
    for raw in as_list(stage_c.get("demands")):
        if not isinstance(raw, Mapping):
            continue
        did = str(raw.get("demand_id", ""))
        if not did:
            continue
        eligible = bool(raw.get("synthesis_eligible", True)) and not bool(raw.get("deferred_non_generation", False))
        rec = {
            "demand_id": did,
            "function": str(raw.get("target_function", "") or raw.get("function", "")),
            "target_function_id": str(raw.get("target_function_id", "")),
            "target_entity_id": str(raw.get("target_entity_id", "")),
            "target_entity_kind": str(raw.get("target_entity_kind", "")),
            "interface_slot": _norm_kind(raw.get("interface_slot") or raw.get("goal_kind")),
            "demand_class": str(raw.get("demand_class", "")),
            "demand_semantics": str(raw.get("demand_semantics", "")),
            "demand_predicate": str(raw.get("demand_predicate", "")),
            "candidate_usable_as_universal": bool(raw.get("candidate_usable_as_universal", False)),
            "confidence": str(raw.get("confidence", "")),
            "eligible": eligible,
            "covered_by_stage_d": did in covered_demands,
        }
        demand_records[did] = rec
        if eligible and did not in covered_demands:
            residual_demand_ids.append(did)

    # Stage-D semantic-completion residuals.
    completion_records: Dict[str, Dict[str, Any]] = {}
    residual_completion_ids: List[str] = []
    expected_features_by_function: Dict[str, Set[str]] = defaultdict(set)
    pack_ids_by_function: Dict[str, Set[str]] = defaultdict(set)
    for pack in as_list(stage_d.get("target_packs")):
        if not isinstance(pack, Mapping):
            continue
        fn = str(pack.get("target_function", ""))
        if fn:
            expected_features_by_function[fn].update(_expected_features(pack))
            if str(pack.get("target_pack_id", "")):
                pack_ids_by_function[fn].add(str(pack.get("target_pack_id")))
        for raw in as_list(pack.get("completion_requirements")):
            if not isinstance(raw, Mapping):
                continue
            sid = str(raw.get("completion_slot_id", ""))
            if not sid:
                continue
            required = bool(raw.get("required", False)) and str(raw.get("planning_state", "")).upper() not in {"NOT_REQUIRED", "PREEXISTING"}
            rec = {
                "completion_slot_id": sid,
                "function": fn,
                "target_function_id": str(raw.get("target_function_id", "") or pack.get("target_function_id", "")),
                "target_entity_id": str(raw.get("target_entity_id", "") or pack.get("target_entity_id", "")),
                "interface_slot": _norm_kind(raw.get("interface_slot") or pack.get("interface_slot")),
                "completion_role": str(raw.get("completion_role", "")),
                "subject": str(raw.get("subject", "")),
                "required": required,
                "covered_by_stage_d": sid in covered_completion,
                "target_pack_id": str(pack.get("target_pack_id", "")),
            }
            completion_records[sid] = rec
            if required and sid not in covered_completion:
                residual_completion_ids.append(sid)

    # Structural/semantic dimensions expected from source evidence but absent in
    # the selected Stage-D baseline.  These are *diagnostic residuals*, not
    # correctness claims, and only source/demand-grounded recovery may target
    # them later.
    function_records: List[Dict[str, Any]] = []
    all_functions = sorted(set(expected_features_by_function) | set(selected_features_by_function) | {x["function"] for x in demand_records.values() if x["function"]})
    residual_feature_count = 0
    for fn in all_functions:
        expected = set(expected_features_by_function.get(fn, set()))
        selected = set(selected_features_by_function.get(fn, set()))
        gaps = sorted(expected - selected)
        residual_feature_count += len(gaps)
        dids = sorted(did for did in residual_demand_ids if demand_records.get(did, {}).get("function") == fn)
        sids = sorted(sid for sid in residual_completion_ids if completion_records.get(sid, {}).get("function") == fn)
        function_records.append({
            "function": fn,
            "target_pack_ids": sorted(pack_ids_by_function.get(fn, set())),
            "selected_clause_kinds": sorted(selected_kinds_by_function.get(fn, set())),
            "expected_features": sorted(expected),
            "selected_features": sorted(selected),
            "residual_features": gaps,
            "residual_demand_ids": dids,
            "residual_completion_slot_ids": sids,
            "has_residual_work": bool(gaps or dids or sids),
            "residual_weight": 4 * len(dids) + 3 * len(sids) + len(gaps),
        })

    return {
        "policy_version": RESIDUAL_MAP_POLICY_VERSION,
        "selected_stage_d_group_ids": sorted(selected_group_ids),
        "selected_stage_d_candidate_ids": sorted(selected_candidate_ids),
        "covered_stage_c_demand_ids": sorted(covered_demands),
        "covered_completion_slot_ids": sorted(covered_completion),
        "residual_stage_c_demand_ids": sorted_unique(residual_demand_ids),
        "residual_completion_slot_ids": sorted_unique(residual_completion_ids),
        "selected_objective_incomplete_group_ids": sorted_unique(selected_objective_incomplete),
        "demand_records": [demand_records[x] for x in sorted(demand_records)],
        "completion_records": [completion_records[x] for x in sorted(completion_records)],
        "functions": function_records,
        "summary": {
            "num_stage_c_demands": len(demand_records),
            "num_residual_stage_c_demands": len(set(residual_demand_ids)),
            "num_completion_slots": len(completion_records),
            "num_residual_completion_slots": len(set(residual_completion_ids)),
            "num_functions_with_residual_work": sum(1 for x in function_records if x["has_residual_work"]),
            "num_residual_semantic_features": residual_feature_count,
            "stage_c_demand_residual_ratio": (len(set(residual_demand_ids)) / len(demand_records)) if demand_records else 0.0,
            "completion_residual_ratio": (len(set(residual_completion_ids)) / len(completion_records)) if completion_records else 0.0,
        },
        "oracle_used": False,
        "external_stage_d_preview_used": False,
    }


def residual_function_map(residual_map: Mapping[str, Any]) -> Dict[str, Mapping[str, Any]]:
    return {
        str(x.get("function", "")): x
        for x in as_list(residual_map.get("functions"))
        if isinstance(x, Mapping) and str(x.get("function", ""))
    }

"""Build bounded target-level evidence packs from Stage C demands."""
from __future__ import annotations

from collections import defaultdict
from typing import Any, Dict, Iterable, List, Mapping, Tuple

from stage_d_index import StageDInputs
from stage_d_settings import MAX_TARGET_PACK_TRANSITIONS
from stage_d_utils import stable_hash, unique_preserve


def build_target_packs(inputs: StageDInputs) -> List[Dict[str, Any]]:
    family_by_demand: Dict[str, List[str]] = defaultdict(list)
    for family_id, family in inputs.families.items():
        for demand_id in family.get("demand_ids", []):
            family_by_demand[str(demand_id)].append(family_id)

    grouped: Dict[Tuple[str, str, str], List[Mapping[str, Any]]] = defaultdict(list)
    for demand in inputs.demands.values():
        if not demand.get("synthesis_eligible", False):
            continue
        key = (
            str(demand.get("target_function_id", "")),
            str(demand.get("interface_slot", "")),
            str(demand.get("target_entity_id", "")),
        )
        grouped[key].append(demand)

    packs: List[Dict[str, Any]] = []
    for (function_id, slot, entity_id), demands in sorted(grouped.items()):
        demands = sorted(demands, key=lambda x: str(x.get("demand_id", "")))
        transition_map: Dict[str, Mapping[str, Any]] = {}
        for demand in demands:
            for transition in demand.get("localization", {}).get("callee_semantic_transition_facts", []):
                transition_id = str(transition.get("transition_id", ""))
                if transition_id:
                    transition_map[transition_id] = transition
        transitions = sorted(
            transition_map.values(),
            key=lambda x: (
                int(x.get("source_order", 0) or 0),
                int(x.get("original_line", 0) or 0),
                str(x.get("transition_id", "")),
            ),
        )
        truncated = len(transitions) > MAX_TARGET_PACK_TRANSITIONS
        transitions = transitions[:MAX_TARGET_PACK_TRANSITIONS]
        family_ids = unique_preserve(
            family_id
            for demand in demands
            for family_id in family_by_demand.get(str(demand.get("demand_id", "")), [])
        )
        function = inputs.functions.get(function_id, {})
        summary = inputs.function_summaries.get(function_id, {})
        loop = inputs.loops.get(entity_id, {}) if slot == "LOOP_VARIANT" else {}
        pack_id = stable_hash(function_id, slot, entity_id, [x.get("demand_id") for x in demands], prefix="tpack:")
        packs.append({
            "target_pack_id": pack_id,
            "target_function_id": function_id,
            "target_function": str(function.get("name") or function.get("function") or demands[0].get("target_function", "")),
            "target_entity_id": entity_id,
            "target_entity_kind": str(demands[0].get("target_entity_kind", "")),
            "interface_slot": slot,
            "function": dict(function),
            "function_summary": dict(summary),
            "loop": dict(loop),
            "demand_ids": [str(x.get("demand_id", "")) for x in demands],
            "family_ids": family_ids,
            "demand_semantics": sorted(set(str(x.get("demand_semantics", "")) for x in demands)),
            "observations": [
                {
                    "demand_id": str(x.get("demand_id", "")),
                    "demand_predicate": str(x.get("demand_predicate", "")),
                    "demand_semantics": str(x.get("demand_semantics", "")),
                    "demand_class": str(x.get("demand_class", "")),
                    "goal_kind": str(x.get("goal_kind", "")),
                    "goal_predicate": str(x.get("goal_predicate", "")),
                    "requires_generalization": bool(x.get("requires_generalization", False)),
                    "candidate_usable_as_universal": bool(x.get("candidate_usable_as_universal", False)),
                    "observation_context": dict(x.get("observation_context", {})),
                    "source_category": str(x.get("source_category", "")),
                    "confidence": str(x.get("confidence", "")),
                }
                for x in demands
            ],
            "semantic_transitions": [dict(x) for x in transitions],
            "semantic_transitions_truncated": truncated,
            "hard_constraint_ids": unique_preserve(
                constraint_id
                for demand in demands
                for constraint_id in demand.get("hard_constraint_ids", [])
            ),
            "analysis_grade": inputs.stage_c.get("summary", {}).get("analysis_grade", "UNKNOWN"),
        })
    return packs

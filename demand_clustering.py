"""Deterministic proof-demand family construction over typed interface predicates.

Stage C.3.1 keeps family signatures structurally lossless and *interface-local*.
Predicate shapes are stored as arrays and hashed through canonical JSON; no
delimiter is used to serialize shapes because valid predicates may themselves
contain ``&&``.  A concrete ``target_entity_id`` is part of the family identity
so two distinct loops/call-sites in the same function can never be merged only
because their alpha-renamed predicate shapes happen to match.
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from typing import Any, Dict, Iterable, List, Mapping, Tuple

from predicate_ir import canonical_shape, stable_hash
import stage_c_settings


FamilyKey = Tuple[str, str, str, str, str, Tuple[str, ...], Tuple[str, ...]]


def family_key(demand: Mapping[str, Any]) -> FamilyKey:
    atoms = list(demand.get("missing_atoms", []))
    atom_classes = tuple(sorted(str(atom.get("atom_class", "")) for atom in atoms))
    shapes = tuple(sorted(canonical_shape(str(atom.get("predicate", ""))) for atom in atoms))
    return (
        str(demand.get("demand_class", "")),
        str(demand.get("interface_slot", "")),
        str(demand.get("target_function_id", "")),
        str(demand.get("target_entity_id", "")),
        str(demand.get("target_entity_kind", "")),
        atom_classes,
        shapes,
    )


def signature_payload(key: FamilyKey) -> Dict[str, Any]:
    return {
        "demand_class": key[0],
        "interface_slot": key[1],
        "target_function_id": key[2],
        "target_entity_id": key[3],
        "target_entity_kind": key[4],
        "atom_classes": list(key[5]),
        "predicate_shapes": list(key[6]),
    }


def family_id_for_key(key: FamilyKey) -> str:
    payload = json.dumps(signature_payload(key), sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return stable_hash(payload, prefix="dfam:")


def build_families(demands: Iterable[Mapping[str, Any]]) -> List[Dict[str, Any]]:
    groups: Dict[FamilyKey, List[Mapping[str, Any]]] = defaultdict(list)
    for demand in demands:
        if str(demand.get("demand_class", "")) in {
            "NON_VACUITY", "GOAL_ACCOUNTING_EXPLANATION", "MODEL_LIMITATION"
        }:
            continue
        groups[family_key(demand)].append(demand)

    families: List[Dict[str, Any]] = []
    for key, members in groups.items():
        ordered = sorted(members, key=lambda x: str(x.get("demand_id", "")))
        representative = ordered[0]
        confidence_counts = Counter(str(x.get("confidence", "UNKNOWN")) for x in ordered)
        eligible = [x for x in ordered if x.get("synthesis_eligible")]
        observations: List[Dict[str, Any]] = []
        for demand in ordered[:stage_c_settings.MAX_FAMILY_OBSERVATIONS]:
            localization = demand.get("localization", {})
            observations.append({
                "demand_id": demand.get("demand_id", ""),
                "goal_id": demand.get("goal_id", ""),
                "goal_predicate": demand.get("goal_predicate", ""),
                "demand_predicate": demand.get("demand_predicate", ""),
                "demand_semantics": demand.get("demand_semantics", ""),
                "requires_generalization": bool(demand.get("requires_generalization", False)),
                "candidate_usable_as_universal": bool(demand.get("candidate_usable_as_universal", False)),
                "caller_observation_predicate": localization.get("caller_observation_predicate", ""),
                "callee_observation_predicate": localization.get("callee_observation_predicate", ""),
                "formal_actual_map": localization.get("formal_actual_map", {}),
                "instance_bindings": localization.get("instance_bindings", []),
                "observation_context": demand.get("observation_context", {}),
                "prestate_projection_fact_ids": localization.get("prestate_projection_fact_ids", []),
                "path_condition": demand.get("path_condition", []),
                "expanded_path_condition": localization.get("expanded_path_condition", []),
                "source_category": demand.get("source_category", ""),
            })
        signature = signature_payload(key)
        families.append({
            "family_id": family_id_for_key(key),
            "family_signature": signature,
            "family_key": dict(signature),
            "target_function": representative.get("target_function", ""),
            "representative_demand_id": representative.get("demand_id", ""),
            "demand_ids": [x.get("demand_id", "") for x in ordered],
            "num_demands": len(ordered),
            "num_synthesis_eligible": len(eligible),
            "all_synthesis_eligible": len(eligible) == len(ordered),
            "confidence_counts": dict(sorted(confidence_counts.items())),
            "observations": observations,
            "observations_truncated": len(ordered) > stage_c_settings.MAX_FAMILY_OBSERVATIONS,
            "priority_score": len(ordered) * (3 if key[0] in {"CALLER_ESTABLISHMENT", "CALLEE_POST_RELATION"} else 2),
        })
    families.sort(key=lambda x: (-int(x.get("priority_score", 0)), str(x.get("family_id", ""))))
    return families

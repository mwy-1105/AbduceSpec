"""Deterministic epistemic ranking for unverified Stage-D candidate groups.

Ranking is not certification.  Its only purpose is to order alternative
UNCERTIFIED groups for preview/Stage-E scheduling.  D3.6 deliberately avoids a
``max(strategy_support)`` aggregation because one strong source-derived clause
must not hide a large number of weaker LLM clauses in the same group.
"""
from __future__ import annotations

from typing import Any, Dict, Iterable, List, Mapping

from stage_d_settings import (
    WEIGHT_COMPLEXITY,
    WEIGHT_COMPLETION_COVERAGE,
    WEIGHT_DEMAND_COVERAGE,
    WEIGHT_MULTI_OBSERVATION,
    WEIGHT_OBJECTIVE_COMPLETENESS,
    WEIGHT_RISK,
    WEIGHT_SEMANTIC_SUPPORT,
    WEIGHT_TYPE_COMPLETENESS,
)

_STRATEGY_SUPPORT = {
    # Direct/source-semantic projection.
    "SYMBOLIC_RETURN_LIFTING": 1.0,
    "PATH_SENSITIVE_RETURN_LIFTING": 0.95,
    "MULTI_RETURN_INTERFACE_CLOSURE": 0.94,
    "AGGREGATE_COMPOUND_LITERAL_PROJECTION": 0.98,
    "AGGREGATE_CONSTRUCTOR_SUMMARY_COMPOSITION": 0.94,
    "LOCAL_AGGREGATE_RETURN_ELIMINATION": 0.94,
    "STATE_STABLE_PATH_CONDITIONED_WRITE_PROJECTION_V3": 0.96,
    "PATH_CONDITIONED_WRITE_PROJECTION_V2": 0.90,
    "SYMBOLIC_WRITE_LIFTING": 0.90,
    "STATE_STABLE_SOURCE_DERIVED_FRAME_WITH_WIDENING_V2": 0.88,
    "SOURCE_DERIVED_FRAME_WITH_INTERFACE_WIDENING": 0.82,
    "SOURCE_DERIVED_FRAME": 0.80,
    "LOOP_LOCAL_EFFECT_FRAME_V2": 0.82,
    "SOURCE_DERIVED_LOOP_FRAME": 0.80,
    "STRUCTURAL_LOOP_VARIANT": 0.90,
    "STRUCTURAL_MONOTONIC_LOOP_INVARIANT": 0.80,
    "CONTROL_EXCLUSION_SCAN_HISTORY": 0.84,
    "INDUCTIVE_PREFIX_WRITE_SUMMARY": 0.90,
    "INDUCTIVE_LOOP_EXIT_WRITE_SUMMARY": 0.90,
    "STRUCTURAL_AND_PREFIX_LOOP_INVARIANTS": 0.86,
    "POINTER_VALIDITY_ABDUCTION": 0.70,
    "BOUNDARY_OBLIGATION_ABDUCTION": 0.55,
    "ARITHMETIC_RANGE_ABDUCTION": 0.65,
    "COMPOSITE_ABDUCTION": 0.70,
    "COMPOSITE_COVERAGE_ENVELOPE": 0.72,
    # Residual proposal only; WP must decide it later.
    "LLM_TYPED_FALLBACK": 0.30,
}


def _clause_support(clause: Mapping[str, Any]) -> float:
    strategy = str(clause.get("generation_strategy", ""))
    base = _STRATEGY_SUPPORT.get(strategy, 0.40)
    support_kind = str(clause.get("support_kind", ""))
    if support_kind == "LLM_PROPOSED":
        base = min(base, 0.30)
    elif support_kind == "SOURCE_DERIVED":
        base = max(base, 0.55)
    return base


def rank_groups(groups: Iterable[Dict[str, Any]], clauses: Mapping[str, Mapping[str, Any]]) -> List[Dict[str, Any]]:
    result: List[Dict[str, Any]] = []
    for group in groups:
        clause_items = [clauses[x] for x in group.get("clause_ids", []) if x in clauses]
        clause_supports = [_clause_support(x) for x in clause_items]
        # Mean support makes mixed groups pay for every weak clause instead of
        # inheriting the maximum support of one deterministic sibling.
        support = (sum(clause_supports) / len(clause_supports)) if clause_supports else 0.0
        llm_count = sum(1 for x in clause_items if str(x.get("support_kind", "")) == "LLM_PROPOSED")
        llm_fraction = llm_count / max(1, len(clause_items))
        source_count = sum(1 for x in clause_items if str(x.get("support_kind", "")) == "SOURCE_DERIVED")
        source_fraction = source_count / max(1, len(clause_items))

        covered = len(set(str(x) for x in group.get("covered_demand_ids", [])))
        target_total = int(group.get("target_num_demands", covered) or 0)
        demand_coverage = 1.0 if target_total == 0 else min(1.0, covered / max(1, target_total))
        completion_total = len(set(str(x) for x in group.get("completion_slot_ids", []) if str(x)))
        completion_covered = len(set(str(x) for x in group.get("covered_completion_slot_ids", []) if str(x)))
        completion_coverage = 1.0 if completion_total == 0 else min(1.0, completion_covered / completion_total)
        type_score = min(
            (float(x.get("static_checks", {}).get("type_completeness", 0.0)) for x in clause_items),
            default=0.0,
        )
        observation_bonus = min(
            1.0,
            max((len(x.get("supported_demand_ids", [])) for x in clause_items), default=0) / 4.0,
        )
        complexity = sum(int(x.get("static_checks", {}).get("ast_nodes", 0) or 0) for x in clause_items)
        risks = set(str(r) for x in clause_items for r in x.get("risk_flags", []))
        # LLM density is an epistemic risk even when every clause carries the
        # same single risk flag.  Counting unique flags alone under-penalized a
        # 20-clause LLM group exactly like a one-clause proposal.
        risk_score = min(3.0, len(risks) * 0.5 + 1.25 * llm_fraction)
        objective_complete = bool(group.get("objective_complete", False))
        score = (
            WEIGHT_SEMANTIC_SUPPORT * support
            + WEIGHT_DEMAND_COVERAGE * demand_coverage
            + WEIGHT_COMPLETION_COVERAGE * completion_coverage
            + WEIGHT_OBJECTIVE_COMPLETENESS * (1.0 if objective_complete else 0.0)
            + WEIGHT_TYPE_COMPLETENESS * type_score
            + WEIGHT_MULTI_OBSERVATION * observation_bonus
            - WEIGHT_COMPLEXITY * complexity
            - WEIGHT_RISK * risk_score
        )
        updated = dict(group)
        updated["ranking"] = {
            "policy_version": "EPISTEMIC_MEAN_SUPPORT_WITH_LLM_DENSITY_V2",
            "score": round(score, 6),
            "semantic_support": support,
            "source_clause_fraction": source_fraction,
            "llm_clause_fraction": llm_fraction,
            "demand_coverage": demand_coverage,
            "completion_coverage": completion_coverage,
            "objective_complete": objective_complete,
            "type_completeness": type_score,
            "multi_observation_support": observation_bonus,
            "complexity_nodes": complexity,
            "risk_score": risk_score,
            "risk_flags": sorted(risks),
        }
        result.append(updated)
    result.sort(
        key=lambda x: (
            -float(x.get("ranking", {}).get("score", 0.0)),
            str(x.get("candidate_group_id", "")),
        )
    )

    # Primary materialization is target-local.  When at least one admissible
    # objective-complete alternative exists for a target, completeness must be
    # decided before epistemic score; otherwise an ASSIGNS-only or partial group
    # can become rank 1 for an ENSURES target.  Scores still order alternatives
    # within the same completeness class and remain unchanged for diagnostics.
    by_target: Dict[str, List[Dict[str, Any]]] = {}
    for group in result:
        by_target.setdefault(str(group.get("target_pack_id", "")), []).append(group)
    for target_groups in by_target.values():
        complete_available = any(
            bool(g.get("objective_complete", False))
            and str(g.get("status", "")) == "STATICALLY_ADMISSIBLE"
            and bool(g.get("group_complete", True))
            for g in target_groups
        )
        ordered = sorted(
            target_groups,
            key=lambda x: (
                0 if (not complete_available or bool(x.get("objective_complete", False))) else 1,
                -float(x.get("ranking", {}).get("score", 0.0)),
                str(x.get("candidate_group_id", "")),
            ),
        )
        for rank, group in enumerate(ordered, 1):
            group["rank_within_target"] = rank
            group.setdefault("ranking", {})["selection_policy_version"] = (
                "OBJECTIVE_COMPLETE_FIRST_SLOT_COMPATIBLE_V3"
            )
            group["ranking"]["objective_complete_primary_gate_active"] = bool(complete_available)
    return result

"""Provenance-complete metric-utility portfolio refinement for StageE.12.14.

The precision-guarded Stage-D baseline is never contracted by E1/E2.  Certified
residual E clauses are appended when they are semantically novel, or when a
bounded oracle-free utility score identifies a high-evidence proof consequence
or canonical D-entailed interface facet that is likely useful for specification
coverage.  Low-utility certified consequences remain in trusted/proof sidecars.
"""
from __future__ import annotations

from collections import defaultdict
from typing import Any, Dict, List, Mapping, Sequence

from stage_e_semantic_equivalence import (
    semantic_key,
    semantic_role_key,
    semantic_role_profile,
    candidate_dominates_baseline,
    baseline_dominates_candidate,
    baseline_theory_dominates_candidate,
)
from stage_e_build import (
    PORTFOLIO_POLICY_VERSION, DEFAULT_METRIC_UTILITY_PROMOTION_THRESHOLD,
    DEFAULT_MAX_UTILITY_PROMOTIONS_PER_FUNCTION,
)
from stage_e_utils import as_list, as_mapping, sorted_unique

COMPONENT_REVISION = "StageE.12.14"


def _candidate_score(c: Mapping[str, Any]) -> tuple:
    """Deterministic representative rank used only for diagnostics."""
    strategy = str(c.get("generation_strategy", "")).upper()
    strength = str(c.get("candidate_strength", "")).upper()
    support = str(c.get("support_kind", "")).upper()
    risk = len(as_list(c.get("risk_flags")))
    source_rank = 2 if "SOURCE" in support or "IMPLEMENTATION" in strategy else 1 if "SOURCE" in strategy else 0
    exact_rank = 2 if "EXACT" in strength or "EXACT" in strategy else 1 if "RELATION" in strength else 0
    text_len = len(str(c.get("rendered_acsl", "")))
    return (source_rank, exact_rank, -risk, -text_len, str(c.get("candidate_id", "")))



def _evidence_tokens(candidate: Mapping[str, Any], candidates: Mapping[str, Mapping[str, Any]]) -> tuple[set[str], Mapping[str, Any]]:
    channels = {str(x).upper() for x in as_list(candidate.get("generation_channels")) if str(x)}
    parent: Mapping[str, Any] = {}
    reform = as_mapping(candidate.get("reformulation"))
    pid = str(reform.get("parent_candidate_id", ""))
    if pid and pid in candidates:
        parent = candidates[pid]
        channels |= {str(x).upper() for x in as_list(parent.get("generation_channels")) if str(x)}
    return channels, parent


def metric_utility_profile(
    candidate: Mapping[str, Any], *, candidates: Mapping[str, Mapping[str, Any]],
    proof_only: bool = False, entailed_by_d: bool = False, entailed_reason: str = "",
    unit: Mapping[str, Any] | None = None,
) -> Dict[str, Any]:
    """Oracle-free estimate of whether a certified clause is worth metric output.

    This intentionally rewards evidence provenance rather than clause count:
    Stage-C/proof-demand linkage, source evidence, residual abduction provenance,
    and canonical interface-facet shape.  It is used only after WP certification.
    """
    channels, parent = _evidence_tokens(candidate, candidates)
    strategy = str(candidate.get("generation_strategy", "")).upper()
    reform = as_mapping(candidate.get("reformulation"))
    rkind = str(reform.get("kind", "")).upper()
    unit = as_mapping(unit)

    # E12.13 completes provenance accounting.  A proof-shape child normally
    # clones its parent, but several deterministic/source-recovery paths carry
    # their strongest evidence in structured fields or on the residual *unit*
    # rather than as a generation-channel token.  Ignoring those representations
    # made directly WP-certified residual consequences look artificially
    # low-utility (notably state/path facets).
    support_tokens = {
        str(candidate.get("support_kind", "")).upper(),
        str(parent.get("support_kind", "")).upper() if parent else "",
    }
    source_records = [as_mapping(candidate.get("source_recovery"))]
    if parent:
        source_records.append(as_mapping(parent.get("source_recovery")))
    structured_source = any(
        (as_list(r.get("evidence_ids")) or bool(r.get("interface_observable")) or
         any(tok in str(r.get("strategy", "")).upper() for tok in ("SOURCE", "IMPLEMENTATION", "PATH", "COUNTER")))
        for r in source_records if r
    ) or any(any(tok in t for tok in ("SOURCE", "IMPLEMENTATION", "EVIDENCE")) for t in support_tokens if t)
    unit_channel = str(unit.get("source_channel", "")).upper()
    depth_record = as_mapping(candidate.get("semantic_depth_refinement"))
    if not depth_record and parent:
        depth_record = as_mapping(parent.get("semantic_depth_refinement"))
    depth_atom_ids = as_list(depth_record.get("covered_atom_ids")) + as_list(unit.get("semantic_refinement_atom_ids"))
    score = 0.34 if proof_only else (0.46 if entailed_by_d else 0.58)
    reasons: List[str] = []

    if "PROOF_DEMAND" in channels:
        score += 0.16; reasons.append("PROOF_DEMAND")
    if "SOURCE_EVIDENCE" in channels:
        score += 0.15; reasons.append("SOURCE_EVIDENCE")
    if "RESIDUAL_ABDUCTION" in channels:
        score += 0.10; reasons.append("RESIDUAL_ABDUCTION")
    if any(x in channels for x in {"SOURCE_RECOVERY", "IMPLEMENTATION_EVIDENCE"}) or "SOURCE" in strategy or "IMPLEMENTATION" in strategy:
        score += 0.10; reasons.append("SOURCE_OR_IMPLEMENTATION_STRATEGY")
    if structured_source:
        score += 0.10; reasons.append("STRUCTURED_SOURCE_PROVENANCE")

    sg = as_mapping(candidate.get("semantic_gap"))
    gap_ids = as_list(sg.get("atom_ids")) or as_list(candidate.get("semantic_gap_atom_ids")) or as_list(candidate.get("residual_gap_atom_ids"))
    demand_ids = (
        as_list(candidate.get("source_demand_ids")) + as_list(candidate.get("supported_demand_ids")) +
        as_list(candidate.get("residual_demand_ids")) + as_list(sg.get("stage_c_demand_ids"))
    )
    # Reformulations often carry provenance only on their stronger parent.
    if parent:
        psg = as_mapping(parent.get("semantic_gap"))
        gap_ids = list(gap_ids) + as_list(psg.get("atom_ids")) + as_list(parent.get("semantic_gap_atom_ids"))
        demand_ids = list(demand_ids) + as_list(parent.get("source_demand_ids")) + as_list(parent.get("supported_demand_ids")) + as_list(parent.get("residual_demand_ids"))
    # Unit-level provenance is authoritative scheduling metadata produced by the
    # residual map/recovery pipeline; it is not model-supplied evidence.
    gap_ids = list(gap_ids) + as_list(unit.get("semantic_gap_atom_ids"))
    demand_ids = list(demand_ids) + as_list(unit.get("residual_demand_ids"))
    if gap_ids:
        score += 0.12; reasons.append("RESIDUAL_GAP_LINK")
    if demand_ids:
        score += 0.10; reasons.append("STAGE_C_DEMAND_LINK")
    if unit_channel in {"SEMANTIC_GAP_SOURCE_RECOVERY", "SOURCE_RECOVERY", "PROOF_DEMAND_CONDITIONED_ABDUCTION"}:
        score += 0.08; reasons.append("RESIDUAL_UNIT_EVIDENCE_CHANNEL")
    elif unit_channel == "PROOF_SHAPE_REFORMULATION" and (gap_ids or demand_ids or structured_source):
        # Proof-shape alone is not source evidence; reward it only when the unit
        # still has an independently grounded residual/source anchor.
        score += 0.05; reasons.append("GROUNDED_PROOF_SHAPE_UNIT")

    if strategy == "CERTIFIED_INTERFACE_FACET_REFINEMENT" or (parent and str(parent.get("generation_strategy", "")).upper() == "CERTIFIED_INTERFACE_FACET_REFINEMENT"):
        score += 0.12; reasons.append("CANONICAL_INTERFACE_FACET")
    if depth_atom_ids:
        score += 0.12; reasons.append("SELECTED_D_SEMANTIC_REFINEMENT_ANCHOR")
    if proof_only:
        if rkind in {"TERNARY_TRUE_BRANCH", "TERNARY_FALSE_BRANCH", "BICONDITIONAL_FORWARD", "BICONDITIONAL_REVERSE"}:
            score += 0.14; reasons.append("HIGH_RETENTION_REFORMULATION")
        elif rkind == "IMPLICATION_CONJUNCT":
            score += 0.10; reasons.append("GUARDED_CONJUNCT")
        elif rkind == "CONJUNCT":
            score += 0.06; reasons.append("CONJUNCT")
    if entailed_by_d and str(entailed_reason).startswith("EXACT_CONDITIONAL"):
        score += 0.08; reasons.append("CANONICAL_D_INTERFACE_FACET")

    risk = len(as_list(candidate.get("risk_flags")))
    score -= min(0.12, 0.025 * risk)
    score = max(0.0, min(1.0, score))
    return {
        "score": round(score, 4), "reasons": reasons,
        "proof_only": bool(proof_only), "entailed_by_d": bool(entailed_by_d),
        "entailed_reason": str(entailed_reason or ""),
        "structured_source_provenance": bool(structured_source),
        "unit_source_channel": unit_channel,
        "num_gap_links": len(set(str(x) for x in gap_ids if str(x))),
        "num_demand_links": len(set(str(x) for x in demand_ids if str(x))),
        "num_semantic_refinement_links": len(set(str(x) for x in depth_atom_ids if str(x))),
        "threshold": float(DEFAULT_METRIC_UTILITY_PROMOTION_THRESHOLD),
        "promotable": score >= float(DEFAULT_METRIC_UTILITY_PROMOTION_THRESHOLD),
    }

def refine_portfolio(
    *,
    baseline_ids: Sequence[str],
    accepted_e_ids: Sequence[str],
    candidates: Mapping[str, Mapping[str, Any]],
    include_nonmetric_certified: bool = False,
    metric_utility_admissions: Mapping[str, Mapping[str, Any]] | None = None,
    semantic_role_dominance_pruning: bool = True,
) -> Dict[str, Any]:
    """Build the Stage-E final portfolio without deleting Stage-D clauses.

    Equivalence, propositional entailment and E-over-D dominance are still
    computed because they are useful scientific diagnostics and can prioritize
    proof search. They no longer mutate the metric-facing selected-D set.
    """
    baseline = sorted_unique(str(x) for x in baseline_ids if str(x) in candidates)
    accepted = sorted_unique(str(x) for x in accepted_e_ids if str(x) in candidates)

    classes: Dict[str, List[str]] = defaultdict(list)
    for cid in baseline:
        classes[semantic_key(candidates[cid])].append(cid)

    class_records: List[Dict[str, Any]] = []
    diagnostic_equivalent: List[str] = []
    for key, ids in sorted(classes.items()):
        ids = sorted_unique(ids)
        representative = max(ids, key=lambda cid: _candidate_score(candidates[cid]))
        equivalent_others = sorted(x for x in ids if x != representative)
        diagnostic_equivalent.extend(equivalent_others)
        class_records.append({
            "semantic_key": key,
            "representative_candidate_id": representative,
            "equivalent_candidate_ids": ids,
            "diagnostic_redundant_candidate_ids": equivalent_others,
        })

    # Diagnostic-only propositional redundancy inside D. We deliberately test
    # every clause against the complete *other* D theory, but do not remove it.
    diagnostic_entailed: List[str] = []
    diagnostic_entailment_records: List[Dict[str, Any]] = []
    for did in baseline:
        cand = candidates[did]
        if str(cand.get("clause_kind", "")).upper() not in {"ENSURES", "POSTCONDITION"}:
            continue
        others = [candidates[x] for x in baseline if x != did]
        ok, why = baseline_theory_dominates_candidate(others, cand)
        if ok:
            diagnostic_entailed.append(did)
            diagnostic_entailment_records.append({
                "baseline_candidate_id": did,
                "reason": why,
                "physically_pruned": False,
            })

    baseline_keys = {semantic_key(candidates[cid]) for cid in baseline}
    retained_e: List[str] = []
    rejected_equivalent_e: List[str] = []
    certified_nonmetric_e: List[str] = []
    nonmetric_records: List[Dict[str, Any]] = []
    metric_utility_promoted_e: List[str] = []
    metric_utility_promotion_records: List[Dict[str, Any]] = []
    utility_promotions_by_function: Dict[str, int] = defaultdict(int)
    dominance_records: List[Dict[str, Any]] = []
    post_wp_admissions = as_mapping(metric_utility_admissions)
    reused_post_wp_admissions: List[Dict[str, Any]] = []

    for eid in accepted:
        ec = candidates[eid]
        ekey = semantic_key(ec)
        if ekey in baseline_keys:
            # The clause is true/certified but adds no semantic information over D.
            rejected_equivalent_e.append(eid)
            continue

        # E12.11 separates proof validity from metric-facing semantic utility.
        # A certified consequence that is already entailed by guarded D, or a
        # proof-shape child explicitly marked PARENT_IMPLIES_CHILD, remains useful
        # for proof diagnostics but is not a new specification fact.  Counting it
        # in final.c can increase clause-level false positives without improving
        # semantic coverage.
        reform = as_mapping(ec.get("reformulation"))
        proof_only = str(reform.get("entailment_direction", "")).upper() == "PARENT_IMPLIES_CHILD" or str(ec.get("generation_strategy", "")).upper().startswith("CERTIFIED_CONSEQUENCE_")
        pairwise_reason = ""
        for did in baseline:
            pairwise_entailed, why = baseline_dominates_candidate(candidates[did], ec)
            if pairwise_entailed:
                pairwise_reason = why or "PAIRWISE_D_ENTAILMENT"
                break
        theory_entailed, theory_reason = baseline_theory_dominates_candidate([candidates[x] for x in baseline], ec)
        entailed_by_d = bool(pairwise_reason or theory_entailed)
        entailed_reason = pairwise_reason or theory_reason
        if proof_only or entailed_by_d:
            utility = metric_utility_profile(
                ec, candidates=candidates, proof_only=proof_only,
                entailed_by_d=entailed_by_d, entailed_reason=entailed_reason,
            )
            # StageE.12.14 final-admission coherence.  Residual certification may
            # have evaluated the same WP-certified child with authoritative unit-
            # level provenance that is not embedded in the candidate object.  A
            # later portfolio rebuild must not erase that evidence.  We only reuse
            # an in-process record explicitly stamped *after WP certification*;
            # arbitrary candidate/model fields are never trusted as admissions.
            prior = as_mapping(post_wp_admissions.get(eid))
            prior_reusable = bool(
                prior
                and str(prior.get("source", "")) == "RESIDUAL_CERTIFICATION_POST_WP"
                and bool(prior.get("wp_certified"))
                and bool(prior.get("promotable"))
                and float(prior.get("score", 0.0) or 0.0) >= float(DEFAULT_METRIC_UTILITY_PROMOTION_THRESHOLD)
            )
            if prior_reusable and float(prior.get("score", 0.0) or 0.0) > float(utility.get("score", 0.0) or 0.0):
                utility = {**dict(prior), "retained_post_wp_unit_provenance": True}
                reused_post_wp_admissions.append({
                    "candidate_id": eid,
                    "unit_id": str(prior.get("unit_id", "")),
                    "score": float(prior.get("score", 0.0) or 0.0),
                    "proof_lane": str(prior.get("proof_lane", "")),
                    "phase": str(prior.get("phase", "")),
                })
            fn = str(ec.get("target_function", "") or ec.get("function", ""))
            can_promote = bool(utility.get("promotable", False)) and utility_promotions_by_function[fn] < int(DEFAULT_MAX_UTILITY_PROMOTIONS_PER_FUNCTION)
            if include_nonmetric_certified or can_promote:
                if can_promote and not include_nonmetric_certified:
                    utility_promotions_by_function[fn] += 1
                    metric_utility_promoted_e.append(eid)
                    metric_utility_promotion_records.append({
                        "candidate_id": eid, "target_function": fn, "utility": utility,
                        "reason": "HIGH_EVIDENCE_PROOF_CONSEQUENCE" if proof_only else "HIGH_EVIDENCE_CANONICAL_D_FACET",
                        "rendered_acsl": str(ec.get("rendered_acsl", "")),
                    })
            else:
                certified_nonmetric_e.append(eid)
                nonmetric_records.append({
                    "candidate_id": eid,
                    "reason": "PROOF_ONLY_ENTAILED_CONSEQUENCE" if proof_only else entailed_reason,
                    "metric_facing": False,
                    "metric_utility": utility,
                    "rendered_acsl": str(ec.get("rendered_acsl", "")),
                })
                continue

        dominates: List[Dict[str, str]] = []
        for did in baseline:
            ok, why = candidate_dominates_baseline(ec, candidates[did])
            if ok and why != "SEMANTIC_EQUIVALENCE":
                dominates.append({"baseline_candidate_id": did, "reason": why})
        if dominates:
            dominance_records.append({
                "stage_e_candidate_id": eid,
                "dominated_stage_d_relations": dominates,
                "stage_d_clauses_preserved": True,
            })
        retained_e.append(eid)

    # Final E-vs-E semantic-role cleanup.  Every input here has already passed
    # WP certification; pruning is nevertheless licensed only by exact semantic
    # equivalence or by the same conservative implication machinery used for D.
    # A shared role is merely a comparison bucket and is never a deletion proof.
    exact_e_classes: Dict[str, List[str]] = defaultdict(list)
    for eid in retained_e:
        exact_e_classes[semantic_key(candidates[eid])].append(eid)

    exact_representatives: List[str] = []
    duplicate_e: List[str] = []
    duplicate_e_records: List[Dict[str, Any]] = []
    for ekey, ids in sorted(exact_e_classes.items()):
        representative = max(ids, key=lambda cid: _candidate_score(candidates[cid]))
        exact_representatives.append(representative)
        for eid in sorted(ids):
            if eid == representative:
                continue
            duplicate_e.append(eid)
            duplicate_e_records.append({
                "candidate_id": eid,
                "representative_candidate_id": representative,
                "reason": "E_SEMANTIC_EQUIVALENCE",
                "semantic_key": ekey,
                "semantic_role_key": semantic_role_key(candidates[representative]),
                "semantic_role": dict(semantic_role_profile(candidates[representative])),
            })

    role_groups: Dict[str, List[str]] = defaultdict(list)
    for eid in exact_representatives:
        role_groups[semantic_role_key(candidates[eid])].append(eid)

    role_dominated_e: List[str] = []
    role_dominance_records: List[Dict[str, Any]] = []
    active_e = set(exact_representatives)

    def entails(aid: str, bid: str) -> tuple[bool, str]:
        ok, why = baseline_dominates_candidate(candidates[aid], candidates[bid])
        if ok:
            return True, why or "PAIRWISE_STRUCTURAL_ENTAILMENT"
        ok, why = baseline_theory_dominates_candidate([candidates[aid]], candidates[bid])
        if ok:
            return True, why or "PAIRWISE_PROPOSITIONAL_ENTAILMENT"
        return False, ""

    for rkey, ids in sorted(role_groups.items()):
        if not semantic_role_dominance_pruning:
            continue
        changed = True
        while changed:
            changed = False
            current = [eid for eid in ids if eid in active_e]
            for i, aid in enumerate(current):
                for bid in current[i + 1:]:
                    a_entails_b, why_ab = entails(aid, bid)
                    b_entails_a, why_ba = entails(bid, aid)
                    drop = keep = reason = ""
                    if a_entails_b and b_entails_a:
                        keep = max((aid, bid), key=lambda cid: _candidate_score(candidates[cid]))
                        drop = bid if keep == aid else aid
                        reason = "ROLE_LOCAL_MUTUAL_ENTAILMENT"
                    elif a_entails_b:
                        keep, drop, reason = aid, bid, why_ab
                    elif b_entails_a:
                        keep, drop, reason = bid, aid, why_ba
                    if not drop:
                        continue
                    active_e.remove(drop)
                    role_dominated_e.append(drop)
                    role_dominance_records.append({
                        "candidate_id": drop,
                        "representative_candidate_id": keep,
                        "reason": "E_SEMANTIC_ROLE_DOMINANCE",
                        "entailment_reason": reason,
                        "semantic_role_key": rkey,
                        "semantic_role": dict(semantic_role_profile(candidates[keep])),
                    })
                    changed = True
                    break
                if changed:
                    break

    novel_e = sorted_unique(active_e)

    interface_refinement_e = [
        eid for eid in novel_e
        if str(candidates[eid].get("generation_strategy", "")) == "CERTIFIED_INTERFACE_FACET_REFINEMENT"
    ]
    certified_interface_refinement_e = [
        eid for eid in accepted
        if str(candidates[eid].get("generation_strategy", "")) == "CERTIFIED_INTERFACE_FACET_REFINEMENT"
    ]
    true_novel_e = [eid for eid in novel_e if eid not in set(interface_refinement_e)]
    final_metric_utility_promoted_e = [eid for eid in metric_utility_promoted_e if eid in set(novel_e)]
    pruned_metric_utility_promoted_e = [eid for eid in metric_utility_promoted_e if eid not in set(novel_e)]
    final_ids = sorted_unique(baseline + novel_e)
    final_semantic_classes = {semantic_key(candidates[cid]) for cid in final_ids}

    return {
        "policy_version": PORTFOLIO_POLICY_VERSION,
        "metric_facing_policy": "ROLE_AWARE_PRUNED_GUARDED_D_PLUS_CERTIFIED_HIGH_UTILITY_E",
        "semantic_role_dominance_pruning_enabled": bool(semantic_role_dominance_pruning),
        "baseline_clause_count": len(baseline),
        "baseline_semantic_class_count": len(classes),
        "equivalence_classes": class_records,

        # Compatibility fields: physical pruning is forbidden in E9.3.
        "pruned_equivalent_d_ids": [],
        "pruned_entailed_d_ids": [],
        "pruned_dominated_d_ids": [],
        "replacement_records": [],

        # Scientific diagnostics retain the information that E9.2 used to act on.
        "diagnostic_equivalent_d_ids": sorted_unique(diagnostic_equivalent),
        "diagnostic_entailed_d_ids": sorted_unique(diagnostic_entailed),
        "diagnostic_entailment_records": diagnostic_entailment_records,
        "diagnostic_e_over_d_dominance": dominance_records,
        "rejected_semantically_equivalent_e_ids": sorted_unique(rejected_equivalent_e),
        "rejected_duplicate_e_ids": sorted_unique(duplicate_e),
        "rejected_role_dominated_e_ids": sorted_unique(role_dominated_e),
        "e_semantic_dedup_records": duplicate_e_records,
        "e_semantic_role_dominance_records": role_dominance_records,
        "num_e_role_dominance_pruned": len(set(role_dominated_e)),
        "certified_nonmetric_e_ids": sorted_unique(certified_nonmetric_e),
        "certified_nonmetric_records": nonmetric_records,
        "metric_utility_promoted_e_ids": sorted_unique(final_metric_utility_promoted_e),
        "metric_utility_promoted_but_pruned_e_ids": sorted_unique(pruned_metric_utility_promoted_e),
        "metric_utility_promotion_records": metric_utility_promotion_records,
        "metric_utility_promotion_threshold": float(DEFAULT_METRIC_UTILITY_PROMOTION_THRESHOLD),
        "max_metric_utility_promotions_per_function": int(DEFAULT_MAX_UTILITY_PROMOTIONS_PER_FUNCTION),
        "metric_utility_guard_enabled": not bool(include_nonmetric_certified),
        "num_post_wp_metric_utility_admissions_reused": len(reused_post_wp_admissions),
        "post_wp_metric_utility_admission_records": reused_post_wp_admissions,

        # ``accepted_novel_e_ids`` is retained as a compatibility field meaning
        # "admitted Stage-E additions".  E12.3 also distinguishes true residual
        # novelty from D-entailed interface-facet exposure for scientific reporting.
        "accepted_novel_e_ids": sorted_unique(novel_e),
        "accepted_true_novel_e_ids": sorted_unique(true_novel_e),
        "accepted_interface_refinement_e_ids": sorted_unique(interface_refinement_e),
        "certified_interface_refinement_e_ids": sorted_unique(certified_interface_refinement_e),
        "final_retained_d_ids": baseline,
        "final_candidate_ids": final_ids,
        "final_clause_count": len(final_ids),
        "final_semantic_class_count": len(final_semantic_classes),

        "semantic_information_preserved_by_equivalence_pruning": True,
        "semantic_information_preserved_by_entailment_pruning": True,
        "baseline_semantic_theory_preserved": True,
        "baseline_ablation_artifact_preserved": True,
        "guarded_stage_d_baseline_physically_preserved": True,
        "guarded_stage_d_baseline_inclusion_required": True,
        "stage_d_metric_baseline_physically_preserved": False,
        "stage_d_baseline_inclusion_required": False,
    }

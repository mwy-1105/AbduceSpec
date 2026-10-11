"""E3 preview-preserving regression-free certified composition.

Stage E.1.7 keeps exact composition as the certification context. Stage D
may distribute one useful function contract across several target packs
(requires, frame, postconditions and loop clauses), so isolated group WP is both
expensive and can be semantically misleading. Adaptive E1 therefore defers
standalone proof runs, while E3 batch-certifies the preferred envelope and
locally splits only incompatible host units.

E3.1.7 therefore:
- reconstructs Stage-D preview-preferred groups;
- treats all preferred groups on one function (including its loops) as one
  host-level recovery unit;
- tries the full preferred envelope in one WP batch;
- adaptively removes only failing host units;
- falls back to the best safe deferred/certified alternative per uncovered
  target when a preferred unit cannot be certified; and
- never promotes INCONCLUSIVE/UNKNOWN/TIMEOUT hypotheses unless an exact final
  whole-composition WP witness closes every introduced obligation.
"""
from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass
from typing import Any, Callable, Deque, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

from stage_e_build import COMPOSITION_POLICY_VERSION
from stage_e_impact import composition_is_strictly_regression_free
from stage_e_schema import CertificationStatus
from stage_e_utils import as_list, as_mapping, candidate_group_cost, objective_ids, sorted_unique


TrialEvaluator = Callable[[Sequence[str], str], Dict[str, Any]]


@dataclass
class _Budget:
    limit: int
    used: int = 0
    can_continue: Optional[Callable[[], bool]] = None
    external_stop_reason: Optional[Callable[[], str]] = None
    exhaustion_observed: bool = False

    def available(self) -> bool:
        if self.limit > 0 and self.used >= self.limit:
            self.exhaustion_observed = True
            return False
        if self.can_continue is not None and not bool(self.can_continue()):
            self.exhaustion_observed = True
            return False
        return True

    def consume(self) -> bool:
        if not self.available():
            return False
        self.used += 1
        return True

    def stop_reason(self) -> str:
        # Re-evaluate wall/external budget state at report time.  If a final
        # verifier trial is itself truncated by the remaining wall budget, that
        # wall exhaustion is the causal stop even when the same trial also
        # consumes the last logical trial slot.  Reporting TRIAL_BUDGET in that
        # simultaneous case is misleading and fails the report invariant that
        # a wall-timeout witness must be attributed to WALL_BUDGET_EXHAUSTED.
        if self.can_continue is not None:
            try:
                can_continue = bool(self.can_continue())
            except Exception:
                can_continue = False
            if not can_continue:
                if self.external_stop_reason is not None:
                    try:
                        value = str(self.external_stop_reason() or "")
                        if value:
                            return value
                    except Exception:
                        pass
                return "EXTERNAL_BUDGET_EXHAUSTED"

        # Trial-count exhaustion is causal only when no external/wall stop is
        # active.  Reaching the limit exactly on a naturally final successful
        # trial is not itself a stop unless a later scheduling attempt observed
        # the exhausted logical budget.
        if self.exhaustion_observed and self.limit > 0 and self.used >= self.limit:
            return "TRIAL_BUDGET_EXHAUSTED"
        return ""


def select_groups_for_e1(
    stage_d: Mapping[str, Any],
    *,
    max_groups_per_target: int = 4,
    max_groups_total: int = 96,
    certify_all: bool = False,
) -> Dict[str, Any]:
    candidates = {
        str(x.get("candidate_id", "")): x
        for x in as_list(stage_d.get("candidates"))
        if isinstance(x, Mapping) and str(x.get("candidate_id", ""))
    }
    groups = [
        x for x in as_list(stage_d.get("candidate_groups"))
        if isinstance(x, Mapping)
        and str(x.get("candidate_group_id", ""))
        and str(x.get("status", "")) == "STATICALLY_ADMISSIBLE"
        and as_list(x.get("clause_ids"))
    ]
    malformed: List[Dict[str, Any]] = []
    valid: List[Mapping[str, Any]] = []
    for group in groups:
        missing = [str(cid) for cid in as_list(group.get("clause_ids")) if str(cid) not in candidates]
        bad = [
            str(cid) for cid in as_list(group.get("clause_ids"))
            if str(cid) in candidates and str(candidates[str(cid)].get("status", "")) != "STATICALLY_ADMISSIBLE"
        ]
        if missing or bad:
            malformed.append({
                "candidate_group_id": str(group.get("candidate_group_id", "")),
                "missing_candidate_ids": missing,
                "non_admissible_candidate_ids": bad,
            })
        else:
            valid.append(group)

    by_target: Dict[str, List[Mapping[str, Any]]] = {}
    for group in valid:
        by_target.setdefault(str(group.get("target_pack_id", "")), []).append(group)
    for target in by_target:
        by_target[target] = sorted(
            by_target[target],
            key=lambda g: (
                int(g.get("rank_within_target", 10**9) or 10**9),
                -float(as_mapping(g.get("ranking")).get("score", 0.0) or 0.0),
                0 if bool(g.get("objective_complete", False)) else 1,
                str(g.get("candidate_group_id", "")),
            ),
        )

    ordered: List[Mapping[str, Any]] = []
    budget_skipped: List[str] = []
    targets = sorted(by_target)
    if certify_all:
        for target in targets:
            ordered.extend(by_target[target])
    else:
        per_target_limit = max_groups_per_target if max_groups_per_target > 0 else max(
            (len(by_target[t]) for t in targets), default=0
        )
        # Round-robin by rank.  Rank-1 (the Stage-D preview choice) is scheduled
        # for every target before any rank-2 alternative.  E1.1's target-by-target
        # ordering could consume the global budget on early targets and never
        # certify the preview choice of later functions.
        for rank in range(per_target_limit):
            for target in targets:
                values = by_target[target]
                if rank >= len(values):
                    continue
                if max_groups_total > 0 and len(ordered) >= max_groups_total:
                    break
                ordered.append(values[rank])
            if max_groups_total > 0 and len(ordered) >= max_groups_total:
                break
        selected_ids = {str(x.get("candidate_group_id", "")) for x in ordered}
        budget_skipped = [
            str(group.get("candidate_group_id", ""))
            for target in targets for group in by_target[target]
            if str(group.get("candidate_group_id", "")) not in selected_ids
        ]

    preview_ids = [
        str(by_target[target][0].get("candidate_group_id", ""))
        for target in targets if by_target[target]
    ]
    selected_ids = [str(x.get("candidate_group_id", "")) for x in ordered]
    return {
        "selected_groups": ordered,
        "selected_group_ids": selected_ids,
        "preview_preferred_group_ids": sorted_unique(preview_ids),
        "preview_preferred_selected_group_ids": sorted_unique(set(preview_ids) & set(selected_ids)),
        "preview_preferred_budget_skipped_group_ids": sorted_unique(set(preview_ids) - set(selected_ids)),
        "budget_skipped_group_ids": sorted_unique(budget_skipped),
        "malformed_groups": malformed,
        "num_stage_d_admissible_groups": len(groups),
        "num_e1_selected_groups": len(ordered),
    }

def stage_d_preview_preferred_group_ids(stage_d: Mapping[str, Any]) -> List[str]:
    """Reconstruct Stage-D preview's one-best-group-per-target choice.

    This mirrors the epistemic ordering used by Stage-D preview emission without
    importing a particular Stage-D runtime module.  The function is schema-level
    and therefore works across the supported v1.4 D3.5-D3.8 candidate envelopes.
    """
    by_target: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
    for group in as_list(stage_d.get("candidate_groups")):
        if not isinstance(group, Mapping):
            continue
        gid = str(group.get("candidate_group_id", ""))
        if not gid or str(group.get("status", "")) != "STATICALLY_ADMISSIBLE":
            continue
        if "group_complete" in group and not bool(group.get("group_complete", False)):
            continue
        if not as_list(group.get("clause_ids")):
            continue
        by_target[str(group.get("target_pack_id", ""))].append(group)
    selected: List[str] = []
    for target in sorted(by_target):
        groups = sorted(
            by_target[target],
            key=lambda x: (
                int(x.get("rank_within_target", 10**9) or 10**9),
                -float(as_mapping(x.get("ranking")).get("score", 0.0) or 0.0),
                0 if bool(x.get("objective_complete", False)) else 1,
                str(x.get("candidate_group_id", "")),
            ),
        )
        if groups:
            selected.append(str(groups[0].get("candidate_group_id", "")))
    return sorted_unique(selected)


def _group_host_key(group: Mapping[str, Any], candidates: Mapping[str, Mapping[str, Any]]) -> str:
    """Return the function-level host used for recovery atomicity.

    Loop candidates deliberately share their enclosing target_function_id with
    function-contract candidates, so requires/frame/postcondition/loop siblings
    stay together during adaptive repair.
    """
    fid = str(group.get("target_function_id", "") or "")
    fname = str(group.get("target_function", "") or "")
    if fid:
        return f"function_id:{fid}"
    if fname:
        return f"function:{fname}"
    for cid in as_list(group.get("clause_ids")):
        candidate = candidates.get(str(cid), {})
        fid = str(candidate.get("target_function_id", "") or "")
        fname = str(candidate.get("target_function", "") or "")
        if fid:
            return f"function_id:{fid}"
        if fname:
            return f"function:{fname}"
    return f"group:{group.get('candidate_group_id','')}"


def _boundary_assumption_keys_for_groups(
    group_ids: Sequence[str],
    groups_by_id: Mapping[str, Mapping[str, Any]],
    certifications_by_id: Mapping[str, Mapping[str, Any]],
    candidates: Mapping[str, Mapping[str, Any]],
) -> Set[Tuple[str, str]]:
    """Return semantic API-boundary assumption keys for a composition unit.

    Candidate IDs are generation provenance, not semantic multiplicity.  The
    same requires clause can occur in several Stage-D groups and is materialized
    only once.  Scheduling therefore counts unique (API host, normalized text)
    assumptions so duplicate hypotheses do not receive an artificial penalty.
    """
    keys: Set[Tuple[str, str]] = set()
    for gid in group_ids:
        group = groups_by_id.get(str(gid), {})
        cert = certifications_by_id.get(str(gid), {})
        boundary_ids = {
            str(item.get("candidate_id", ""))
            for item in as_list(cert.get("clause_certifications"))
            if isinstance(item, Mapping)
            and str(item.get("certification_status", "")) == "API_BOUNDARY_ASSUMPTION"
        }
        # Older/degraded certification records may expose only require_scopes.
        boundary_ids |= {
            str(item.get("candidate_id", ""))
            for item in as_list(cert.get("require_scopes"))
            if isinstance(item, Mapping)
            and str(item.get("scope", "")) == "API_BOUNDARY_ASSUMPTION"
        }
        for cid in as_list(group.get("clause_ids")):
            cid = str(cid)
            if cid not in boundary_ids:
                continue
            cand = candidates.get(cid, {})
            host = str(cand.get("target_function_id", "") or cand.get("target_function", "") or group.get("target_function_id", "") or group.get("target_function", ""))
            text = " ".join(str(cand.get("rendered_acsl", "") or "").split())
            if text:
                keys.add((host, text))
    return keys


def _unit_order_key(
    unit: Sequence[str],
    groups_by_id: Mapping[str, Mapping[str, Any]],
    certifications_by_id: Mapping[str, Mapping[str, Any]],
    candidates: Mapping[str, Mapping[str, Any]],
) -> Tuple[Any, ...]:
    solved: Set[str] = set()
    demands: Set[str] = set()
    slots: Set[str] = set()
    cost = 0
    for gid in unit:
        group = groups_by_id.get(gid, {})
        cert = certifications_by_id.get(gid, {})
        solved |= _solved_from_cert(cert)
        d, s = objective_ids(group)
        demands |= d
        slots |= s
        cost += candidate_group_cost(group, candidates)
    boundary = len(_boundary_assumption_keys_for_groups(unit, groups_by_id, certifications_by_id, candidates))
    # Scheduling priority is lexicographic rather than a weighted semantic
    # score.  This only chooses which exact-WP trial to spend a bounded budget
    # on; it never changes the certification predicate itself.
    ranks = [int(groups_by_id.get(gid, {}).get("rank_within_target", 10**9) or 10**9) for gid in unit]
    return (
        -len(solved),
        -len(demands),
        -len(slots),
        boundary,
        cost,
        min(ranks) if ranks else 10**9,
        len(unit),
        tuple(sorted(str(x) for x in unit)),
    )


def _host_units(
    group_ids: Sequence[str],
    groups_by_id: Mapping[str, Mapping[str, Any]],
    certifications_by_id: Mapping[str, Mapping[str, Any]],
    candidates: Mapping[str, Mapping[str, Any]],
) -> List[Tuple[str, ...]]:
    by_host: Dict[str, List[str]] = defaultdict(list)
    for gid in group_ids:
        if gid in groups_by_id:
            by_host[_group_host_key(groups_by_id[gid], candidates)].append(gid)
    units: List[Tuple[str, ...]] = []
    for host in sorted(by_host):
        values = sorted(
            set(by_host[host]),
            key=lambda gid: _group_order_key(gid, groups_by_id, certifications_by_id, candidates),
        )
        if values:
            units.append(tuple(values))
    # Under a bounded exact-WP budget, alphabetical function order is arbitrary
    # and can spend the entire budget on low-value hosts in large translation
    # units.  E1.7 uses only generic proof/demand/completion utility and clause
    # cost to order host units.  This changes search order, never the trust gate.
    units.sort(key=lambda unit: _unit_order_key(unit, groups_by_id, certifications_by_id, candidates))
    return units

def dominance_prune(
    groups_by_id: Mapping[str, Mapping[str, Any]],
    certifications_by_id: Mapping[str, Mapping[str, Any]],
    candidates: Mapping[str, Mapping[str, Any]],
) -> Tuple[Set[str], List[Dict[str, Any]]]:
    eligible = [
        gid for gid, cert in certifications_by_id.items()
        if str(cert.get("status", "")) in {
            CertificationStatus.CERTIFIED.value,
            CertificationStatus.CERTIFIED_WITH_BOUNDARY_ASSUMPTION.value,
        }
        and gid in groups_by_id
    ]
    dominated: Set[str] = set()
    records: List[Dict[str, Any]] = []
    for gid_b in eligible:
        if gid_b in dominated:
            continue
        gb = groups_by_id[gid_b]
        target_b = str(gb.get("target_pack_id", ""))
        cert_b = certifications_by_id[gid_b]
        solved_b = set(as_list(as_mapping(cert_b.get("proof_impact")).get("solved_baseline_open_goal_ids")))
        demands_b, slots_b = objective_ids(gb)
        cost_b = candidate_group_cost(gb, candidates)
        assumptions_b = int(cert_b.get("num_boundary_assumptions", 0) or 0)
        for gid_a in eligible:
            if gid_a == gid_b or gid_a in dominated:
                continue
            ga = groups_by_id[gid_a]
            if str(ga.get("target_pack_id", "")) != target_b:
                continue
            cert_a = certifications_by_id[gid_a]
            solved_a = set(as_list(as_mapping(cert_a.get("proof_impact")).get("solved_baseline_open_goal_ids")))
            demands_a, slots_a = objective_ids(ga)
            cost_a = candidate_group_cost(ga, candidates)
            assumptions_a = int(cert_a.get("num_boundary_assumptions", 0) or 0)
            weakly_better = solved_a.issuperset(solved_b) and demands_a.issuperset(demands_b) and slots_a.issuperset(slots_b)
            strictly_better = (
                solved_a != solved_b or demands_a != demands_b or slots_a != slots_b
                or cost_a < cost_b or assumptions_a < assumptions_b
            )
            if weakly_better and strictly_better and cost_a <= cost_b and assumptions_a <= assumptions_b:
                dominated.add(gid_b)
                records.append({
                    "dominated_group_id": gid_b,
                    "dominating_group_id": gid_a,
                    "reason": "Same-target proof/objective coverage superset with no higher cost or assumption burden.",
                })
                break
    return dominated, records


def _coverage(group_ids: Iterable[str], groups_by_id: Mapping[str, Mapping[str, Any]]) -> Tuple[Set[str], Set[str]]:
    demands: Set[str] = set()
    slots: Set[str] = set()
    for gid in group_ids:
        d, s = objective_ids(groups_by_id.get(gid, {}))
        demands |= d
        slots |= s
    return demands, slots


def _solved_from_cert(cert: Mapping[str, Any]) -> Set[str]:
    return set(
        str(x) for x in as_list(as_mapping(cert.get("proof_impact")).get("solved_baseline_open_goal_ids")) if str(x)
    )


def _solved_from_trial(trial: Mapping[str, Any]) -> Set[str]:
    return set(
        str(x) for x in as_list(as_mapping(trial.get("proof_impact")).get("solved_baseline_open_goal_ids")) if str(x)
    )


def _trial_gain(
    trial: Mapping[str, Any],
    group_ids: Sequence[str],
    current_trial: Mapping[str, Any],
    current_group_ids: Sequence[str],
    groups_by_id: Mapping[str, Mapping[str, Any]],
    preferred_group_ids: Iterable[str] = (),
) -> Dict[str, Any]:
    solved_before = _solved_from_trial(current_trial)
    solved_after = _solved_from_trial(trial)
    demands_before, slots_before = _coverage(current_group_ids, groups_by_id)
    demands_after, slots_after = _coverage(group_ids, groups_by_id)
    preferred = set(str(x) for x in preferred_group_ids if str(x))
    before_groups = set(str(x) for x in current_group_ids if str(x))
    after_groups = set(str(x) for x in group_ids if str(x))
    retained = sorted((after_groups - before_groups) & preferred)
    score = (
        10.0 * len(solved_after - solved_before)
        + 3.0 * len(demands_after - demands_before)
        + 2.0 * len(slots_after - slots_before)
        + 1.0 * len(retained)
    )
    return {
        "newly_solved_goal_ids": sorted(solved_after - solved_before),
        "newly_covered_demand_ids": sorted(demands_after - demands_before),
        "newly_covered_completion_slot_ids": sorted(slots_after - slots_before),
        "newly_retained_preview_group_ids": retained,
        "score": score,
    }

def _group_order_key(
    gid: str,
    groups_by_id: Mapping[str, Mapping[str, Any]],
    certifications_by_id: Mapping[str, Mapping[str, Any]],
    candidates: Mapping[str, Mapping[str, Any]],
) -> Tuple[Any, ...]:
    group = groups_by_id[gid]
    cert = certifications_by_id[gid]
    solved = len(_solved_from_cert(cert))
    demands, slots = objective_ids(group)
    cost = candidate_group_cost(group, candidates)
    boundary = len(_boundary_assumption_keys_for_groups([gid], groups_by_id, certifications_by_id, candidates))
    return (
        -(10 * solved + 3 * len(demands) + 2 * len(slots)),
        boundary,
        cost,
        int(group.get("rank_within_target", 10**9) or 10**9),
        gid,
    )


def _static_plan(
    *,
    groups_by_id: Mapping[str, Mapping[str, Any]],
    certifications_by_id: Mapping[str, Mapping[str, Any]],
    candidates: Mapping[str, Mapping[str, Any]],
    dominated: Set[str],
    preexisting: Sequence[str],
) -> Dict[str, Any]:
    """Select one useful certified alternative per target without any WP run."""
    eligible = [
        gid for gid, cert in certifications_by_id.items()
        if gid in groups_by_id
        and gid not in dominated
        and str(cert.get("status", "")) in {
            CertificationStatus.CERTIFIED.value,
            CertificationStatus.CERTIFIED_WITH_BOUNDARY_ASSUMPTION.value,
        }
    ]
    eligible.sort(key=lambda gid: _group_order_key(gid, groups_by_id, certifications_by_id, candidates))

    covered_demands, covered_slots = _coverage(preexisting, groups_by_id)
    covered_goals: Set[str] = set()
    selected: List[str] = []
    selected_targets: Set[str] = set()
    skipped_zero_utility: List[str] = []
    skipped_target_conflict: List[str] = []
    records: List[Dict[str, Any]] = []

    remaining = list(eligible)
    while remaining:
        best: Tuple[Any, ...] | None = None
        best_payload: Dict[str, Any] | None = None
        for gid in remaining:
            group = groups_by_id[gid]
            target = str(group.get("target_pack_id", ""))
            if target and target in selected_targets:
                continue
            solved = _solved_from_cert(certifications_by_id[gid])
            demands, slots = objective_ids(group)
            new_goals = solved - covered_goals
            new_demands = demands - covered_demands
            new_slots = slots - covered_slots
            raw_gain = 10 * len(new_goals) + 3 * len(new_demands) + 2 * len(new_slots)
            rank_key = _group_order_key(gid, groups_by_id, certifications_by_id, candidates)
            key = (-raw_gain, *rank_key)
            payload = {
                "group_id": gid,
                "target_pack_id": target,
                "predicted_newly_solved_goal_ids": sorted(new_goals),
                "predicted_newly_covered_demand_ids": sorted(new_demands),
                "predicted_newly_covered_completion_slot_ids": sorted(new_slots),
                "predicted_gain": raw_gain,
            }
            if best is None or key < best:
                best = key
                best_payload = payload
        if best_payload is None or int(best_payload["predicted_gain"]) <= 0:
            break
        gid = str(best_payload["group_id"])
        selected.append(gid)
        target = str(best_payload["target_pack_id"])
        if target:
            selected_targets.add(target)
        covered_goals |= _solved_from_cert(certifications_by_id[gid])
        d, s = objective_ids(groups_by_id[gid])
        covered_demands |= d
        covered_slots |= s
        records.append(best_payload)
        remaining.remove(gid)

    selected_set = set(selected)
    for gid in eligible:
        if gid in selected_set:
            continue
        target = str(groups_by_id[gid].get("target_pack_id", ""))
        if target and target in selected_targets:
            skipped_target_conflict.append(gid)
        else:
            skipped_zero_utility.append(gid)
    return {
        "selected_group_ids": selected,
        "selected_target_pack_ids": sorted(selected_targets),
        "planning_records": records,
        "skipped_zero_marginal_utility_group_ids": sorted_unique(skipped_zero_utility),
        "skipped_target_conflict_group_ids": sorted_unique(skipped_target_conflict),
        "predicted_solved_goal_ids": sorted(covered_goals),
        "predicted_covered_demand_ids": sorted(covered_demands),
        "predicted_covered_completion_slot_ids": sorted(covered_slots),
    }


def _split_units(units: Sequence[Tuple[str, ...]]) -> Tuple[List[Tuple[str, ...]], List[Tuple[str, ...]]]:
    mid = max(1, len(units) // 2)
    return list(units[:mid]), list(units[mid:])


def _flatten_units(units: Sequence[Tuple[str, ...]]) -> List[str]:
    out: List[str] = []
    seen: Set[str] = set()
    for unit in units:
        for gid in unit:
            if gid not in seen:
                seen.add(gid)
                out.append(gid)
    return out


def _adaptive_batch_repair(
    *,
    base_selected: Sequence[str],
    base_trial: Mapping[str, Any],
    units: Sequence[Tuple[str, ...]],
    objective_context: Sequence[str],
    groups_by_id: Mapping[str, Mapping[str, Any]],
    evaluate: TrialEvaluator,
    budget: _Budget,
    label_prefix: str,
    trace: List[Dict[str, Any]],
    preferred_group_ids: Iterable[str] = (),
) -> Tuple[List[str], Dict[str, Any], List[Tuple[str, ...]]]:
    """Accept compatible chunks; recursively split only failing chunks.

    Each accepted trial verifies the entire accumulated selected set plus the
    current chunk, so the returned current_trial is always an exact WP witness
    for the returned selected set.
    """
    selected = list(base_selected)
    current_trial = dict(base_trial)
    rejected_units: List[Tuple[str, ...]] = []
    queue: Deque[List[Tuple[str, ...]]] = deque()
    if units:
        left, right = _split_units(list(units)) if len(units) > 1 else (list(units), [])
        if left:
            queue.append(left)
        if right:
            queue.append(right)

    while queue and budget.available():
        chunk_units = queue.popleft()
        chunk_ids = _flatten_units(chunk_units)
        proposed = selected + [gid for gid in chunk_ids if gid not in selected]
        if not proposed or proposed == selected:
            continue
        if not budget.consume():
            break
        trial = evaluate(proposed, f"{label_prefix}_{budget.used:03d}")
        strict = composition_is_strictly_regression_free(as_mapping(trial.get("proof_impact")))
        gain = _trial_gain(
            trial,
            list(objective_context) + proposed,
            current_trial,
            list(objective_context) + selected,
            groups_by_id,
            preferred_group_ids,
        )
        accepted = bool(strict and float(gain.get("score", 0.0)) > 0.0)
        trace.append({
            "action": "ADAPTIVE_BATCH_PROBE",
            "phase": label_prefix,
            "group_ids": chunk_ids,
            "accepted": accepted,
            "strict_regression_free": strict,
            "gain": gain,
            "trial_id": trial.get("trial_id", ""),
            "unit_count": len(chunk_units),
        })
        if accepted:
            selected = proposed
            current_trial = trial
            continue
        if len(chunk_units) > 1:
            left, right = _split_units(chunk_units)
            # Depth-first repair isolates conflicts in O(log n) probes when only
            # a small number of units are incompatible.
            if right:
                queue.appendleft(right)
            if left:
                queue.appendleft(left)
        else:
            rejected_units.extend(chunk_units)

    # Anything left when the hard repair budget is exhausted is explicitly
    # unselected, not implicitly trusted.
    for chunk in queue:
        rejected_units.extend(chunk)
    return selected, current_trial, rejected_units


def _goal_support_names(goal: Mapping[str, Any]) -> Set[str]:
    names = {
        str(goal.get("function", "") or ""),
        str(goal.get("caller", "") or ""),
    }
    return {x for x in names if x}


def _group_target_function(group: Mapping[str, Any], candidates: Mapping[str, Mapping[str, Any]]) -> str:
    value = str(group.get("target_function", "") or "")
    if value:
        return value
    for cid in as_list(group.get("clause_ids")):
        candidate = candidates.get(str(cid), {})
        value = str(candidate.get("target_function", "") or "")
        if value:
            return value
    return ""


def _dependency_directed_conditional_units(
    *,
    conditional_ids: Sequence[str],
    selected_ids: Sequence[str],
    groups_by_id: Mapping[str, Mapping[str, Any]],
    certifications_by_id: Mapping[str, Mapping[str, Any]],
    candidates: Mapping[str, Mapping[str, Any]],
    max_synergy_size: int,
    pool_limit: int,
) -> Dict[str, Any]:
    """Build disjoint call-precondition support components, not combinations."""
    ranked = sorted(
        [gid for gid in conditional_ids if gid in groups_by_id],
        key=lambda gid: _group_order_key(gid, groups_by_id, certifications_by_id, candidates),
    )[: max(0, int(pool_limit))]
    if not ranked:
        return {"units": [], "skipped": [], "pool_group_ids": []}

    # Keep one conditional alternative per target pack before dependency closure.
    chosen: List[str] = []
    used_targets: Set[str] = set()
    for gid in ranked:
        target = str(groups_by_id[gid].get("target_pack_id", ""))
        if target and target in used_targets:
            continue
        chosen.append(gid)
        if target:
            used_targets.add(target)

    selected_functions = {
        _group_target_function(groups_by_id[gid], candidates)
        for gid in selected_ids if gid in groups_by_id
    }
    selected_functions.discard("")
    by_function: Dict[str, List[str]] = defaultdict(list)
    for gid in chosen:
        fname = _group_target_function(groups_by_id[gid], candidates)
        if fname:
            by_function[fname].append(gid)

    adjacency: Dict[str, Set[str]] = {gid: set() for gid in chosen}
    requirements: Dict[str, Set[str]] = {}
    for gid in chosen:
        impact = as_mapping(certifications_by_id[gid].get("proof_impact"))
        names: Set[str] = set()
        for goal in as_list(impact.get("new_open_call_preconditions")):
            if isinstance(goal, Mapping):
                names |= _goal_support_names(goal)
        requirements[gid] = names
        for name in names:
            for supporter in by_function.get(name, []):
                if supporter != gid:
                    adjacency[gid].add(supporter)
                    adjacency[supporter].add(gid)

    units: List[Tuple[str, ...]] = []
    skipped: List[Dict[str, Any]] = []
    seen: Set[str] = set()
    for root in chosen:
        if root in seen:
            continue
        component: List[str] = []
        queue: Deque[str] = deque([root])
        while queue:
            gid = queue.popleft()
            if gid in seen:
                continue
            seen.add(gid)
            component.append(gid)
            for nxt in sorted(adjacency.get(gid, set())):
                if nxt not in seen:
                    queue.append(nxt)
        component_functions = {
            _group_target_function(groups_by_id[gid], candidates) for gid in component
        } | selected_functions
        component_functions.discard("")
        unresolved = {
            gid: sorted(name for name in requirements.get(gid, set()) if name not in component_functions)
            for gid in component
        }
        unresolved = {gid: names for gid, names in unresolved.items() if names}
        if unresolved:
            skipped.append({
                "group_ids": sorted(component),
                "reason": "CALL_PRECONDITION_SUPPORT_FUNCTION_NOT_PRESENT",
                "unresolved_support_functions": unresolved,
            })
            continue
        if len(component) > max(2, int(max_synergy_size)):
            skipped.append({
                "group_ids": sorted(component),
                "reason": "DEPENDENCY_COMPONENT_EXCEEDS_MAX_SYNERGY_SIZE",
                "component_size": len(component),
            })
            continue
        # A singleton conditional unit is useful only when its callsite support is
        # already represented by the selected certified composition.
        if len(component) == 1 and not requirements.get(component[0], set()).intersection(selected_functions):
            skipped.append({
                "group_ids": component,
                "reason": "NO_SELECTED_SUPPORT_FOR_SINGLETON_CONDITIONAL",
            })
            continue
        units.append(tuple(sorted(component, key=lambda gid: _group_order_key(gid, groups_by_id, certifications_by_id, candidates))))
    return {
        "units": units,
        "skipped": skipped,
        "pool_group_ids": chosen,
        "selected_support_functions": sorted(selected_functions),
    }


def compose(
    *,
    groups_by_id: Mapping[str, Mapping[str, Any]],
    certifications_by_id: Mapping[str, Mapping[str, Any]],
    candidates: Mapping[str, Mapping[str, Any]],
    baseline_trial: Mapping[str, Any],
    evaluate: TrialEvaluator,
    preview_preferred_group_ids: Sequence[str] = (),
    max_synergy_size: int = 3,
    synergy_pool_limit: int = 12,
    max_composition_trials: int = 16,
    can_evaluate: Optional[Callable[[], bool]] = None,
    budget_stop_reason: Optional[Callable[[], str]] = None,
) -> Dict[str, Any]:
    """Preview-preserving E3 with bounded host-envelope recovery."""
    dominated, dominance_records = dominance_prune(groups_by_id, certifications_by_id, candidates)
    preexisting = sorted(
        gid for gid, cert in certifications_by_id.items()
        if str(cert.get("status", "")) == CertificationStatus.PREEXISTING.value and gid in groups_by_id
    )
    preferred = [gid for gid in preview_preferred_group_ids if gid in groups_by_id]
    preferred_set = set(preferred)

    static_plan = _static_plan(
        groups_by_id=groups_by_id,
        certifications_by_id=certifications_by_id,
        candidates=candidates,
        dominated=dominated,
        preexisting=preexisting,
    )

    # First choice: preserve Stage D's preferred candidate envelope whenever E1
    # produced either a proof or clean uncertainty that is safe to retry in a
    # richer context.  INVALID/ABORTED/MALFORMED hypotheses never enter E3.
    preview_plan: List[str] = []
    preview_skipped: List[Dict[str, Any]] = []
    represented_targets: Set[str] = set()
    for gid in preferred:
        cert = certifications_by_id.get(gid, {})
        status = str(cert.get("status", ""))
        retry = bool(cert.get("composition_recovery_eligible", False))
        if status == CertificationStatus.PREEXISTING.value:
            continue
        if status in {
            CertificationStatus.CERTIFIED.value,
            CertificationStatus.CERTIFIED_WITH_BOUNDARY_ASSUMPTION.value,
            CertificationStatus.CONDITIONALLY_COMPATIBLE.value,
        } or (status == CertificationStatus.INCONCLUSIVE.value and retry):
            preview_plan.append(gid)
            target = str(groups_by_id[gid].get("target_pack_id", ""))
            if target:
                represented_targets.add(target)
        else:
            preview_skipped.append({
                "candidate_group_id": gid,
                "status": status or "NOT_E1_CERTIFIED",
                "reason": "Preferred Stage-D group is not safe for E3 composition recovery.",
            })

    # If a preferred group is unusable, keep the best individually-certified
    # alternative for that target.  Also include certified objectives that have
    # no preferred representative in the E1 budget.
    fallback_certified: List[str] = []
    for gid in as_list(static_plan.get("selected_group_ids")):
        if gid not in groups_by_id or gid in preview_plan:
            continue
        target = str(groups_by_id[gid].get("target_pack_id", ""))
        if target and target in represented_targets:
            continue
        fallback_certified.append(gid)
        if target:
            represented_targets.add(target)

    planned = list(dict.fromkeys(preview_plan + fallback_certified))
    objective_context = list(preexisting)
    trace: List[Dict[str, Any]] = []
    budget = _Budget(max(0, int(max_composition_trials)), can_continue=can_evaluate, external_stop_reason=budget_stop_reason)
    if can_evaluate is not None:
        budget.available()
    selected: List[str] = []
    current_trial = dict(baseline_trial)
    initial_batch_passed = False
    repair_triggered = False
    repair_rejected: List[Tuple[str, ...]] = []

    host_units = _host_units(planned, groups_by_id, certifications_by_id, candidates)
    if planned and budget.consume():
        trial = evaluate(planned, "preview_envelope_initial")
        strict = composition_is_strictly_regression_free(as_mapping(trial.get("proof_impact")))
        gain = _trial_gain(
            trial,
            objective_context + planned,
            current_trial,
            objective_context,
            groups_by_id,
            preferred_set,
        )
        accepted = bool(strict and float(gain.get("score", 0.0)) > 0.0)
        trace.append({
            "action": "PREVIEW_ENVELOPE_BATCH_PROBE",
            "group_ids": planned,
            "host_units": [list(x) for x in host_units],
            "accepted": accepted,
            "strict_regression_free": strict,
            "gain": gain,
            "trial_id": trial.get("trial_id", ""),
        })
        if accepted:
            selected = list(planned)
            current_trial = trial
            initial_batch_passed = True
        else:
            repair_triggered = True
            if len(host_units) > 1 and budget.available():
                selected, current_trial, repair_rejected = _adaptive_batch_repair(
                    base_selected=[],
                    base_trial=baseline_trial,
                    units=host_units,
                    objective_context=objective_context,
                    groups_by_id=groups_by_id,
                    evaluate=evaluate,
                    budget=budget,
                    label_prefix="preview_host_repair",
                    trace=trace,
                    preferred_group_ids=preferred_set,
                )
            elif host_units:
                repair_rejected = list(host_units)

    # Fallback recovery: a failed preferred host may have either an
    # individually-certified alternative OR a lazy-E1 deferred alternative for
    # one of its target packs.  Exact E3 WP is still the authority.  Choose at
    # most one best alternative per uncovered target, batch-probe them, then
    # split only on failure.  This retains effectiveness without restoring the
    # O(groups × whole-module-WP) E1 cost.
    selected_targets = {
        str(groups_by_id[gid].get("target_pack_id", ""))
        for gid in selected if gid in groups_by_id and str(groups_by_id[gid].get("target_pack_id", ""))
    }
    fallback_candidates: List[str] = []
    for gid, cert in certifications_by_id.items():
        if gid not in groups_by_id or gid in selected or gid in preferred_set or gid in dominated:
            continue
        target = str(groups_by_id[gid].get("target_pack_id", ""))
        if target and target in selected_targets:
            continue
        status = str(cert.get("status", ""))
        retry = bool(cert.get("composition_recovery_eligible", False))
        if status in {
            CertificationStatus.CERTIFIED.value,
            CertificationStatus.CERTIFIED_WITH_BOUNDARY_ASSUMPTION.value,
            CertificationStatus.CONDITIONALLY_COMPATIBLE.value,
        } or (status == CertificationStatus.INCONCLUSIVE.value and retry):
            fallback_candidates.append(gid)
    fallback_candidates.sort(key=lambda gid: _group_order_key(gid, groups_by_id, certifications_by_id, candidates))
    fallback_pool: List[str] = []
    fallback_targets: Set[str] = set()
    for gid in fallback_candidates:
        target = str(groups_by_id[gid].get("target_pack_id", ""))
        if target and target in fallback_targets:
            continue
        fallback_pool.append(gid)
        if target:
            fallback_targets.add(target)
    fallback_rejected: List[Tuple[str, ...]] = []
    fallback_units = _host_units(fallback_pool, groups_by_id, certifications_by_id, candidates)
    if fallback_pool and budget.available():
        proposed = selected + [gid for gid in fallback_pool if gid not in selected]
        if budget.consume():
            trial = evaluate(proposed, "alternative_fallback_batch")
            strict = composition_is_strictly_regression_free(as_mapping(trial.get("proof_impact")))
            gain = _trial_gain(
                trial,
                objective_context + proposed,
                current_trial,
                objective_context + selected,
                groups_by_id,
                preferred_set,
            )
            accepted = bool(strict and float(gain.get("score", 0.0)) > 0.0)
            trace.append({
                "action": "ALTERNATIVE_FALLBACK_BATCH_PROBE",
                "group_ids": fallback_pool,
                "host_units": [list(x) for x in fallback_units],
                "accepted": accepted,
                "strict_regression_free": strict,
                "gain": gain,
                "trial_id": trial.get("trial_id", ""),
            })
            if accepted:
                selected = proposed
                current_trial = trial
            elif len(fallback_units) > 1 and budget.available():
                selected, current_trial, fallback_rejected = _adaptive_batch_repair(
                    base_selected=selected,
                    base_trial=current_trial,
                    units=fallback_units,
                    objective_context=objective_context,
                    groups_by_id=groups_by_id,
                    evaluate=evaluate,
                    budget=budget,
                    label_prefix="alternative_fallback_repair",
                    trace=trace,
                    preferred_group_ids=preferred_set,
                )
            else:
                fallback_rejected = list(fallback_units)

    # Non-preview conditional alternatives remain a final bounded support route.
    # They are dependency-directed, not nCk combinations.
    selected_targets = {
        str(groups_by_id[gid].get("target_pack_id", ""))
        for gid in selected if gid in groups_by_id and str(groups_by_id[gid].get("target_pack_id", ""))
    }
    conditional = [
        gid for gid, cert in certifications_by_id.items()
        if gid in groups_by_id and gid not in selected and gid not in preferred_set
        and str(cert.get("status", "")) == CertificationStatus.CONDITIONALLY_COMPATIBLE.value
        and str(groups_by_id[gid].get("target_pack_id", "")) not in selected_targets
    ]
    conditional.sort(key=lambda gid: _group_order_key(gid, groups_by_id, certifications_by_id, candidates))
    synergy = _dependency_directed_conditional_units(
        conditional_ids=conditional,
        selected_ids=selected,
        groups_by_id=groups_by_id,
        certifications_by_id=certifications_by_id,
        candidates=candidates,
        max_synergy_size=max_synergy_size,
        pool_limit=synergy_pool_limit,
    )
    synergy_units: List[Tuple[str, ...]] = list(synergy.get("units", []))
    synergy_selected_before = list(selected)
    synergy_rejected: List[Tuple[str, ...]] = []
    if synergy_units and budget.available():
        ids = _flatten_units(synergy_units)
        proposed = selected + [gid for gid in ids if gid not in selected]
        if budget.consume():
            trial = evaluate(proposed, "conditional_residual_batch")
            strict = composition_is_strictly_regression_free(as_mapping(trial.get("proof_impact")))
            gain = _trial_gain(
                trial,
                objective_context + proposed,
                current_trial,
                objective_context + selected,
                groups_by_id,
                preferred_set,
            )
            accepted = bool(strict and float(gain.get("score", 0.0)) > 0.0)
            trace.append({
                "action": "CONDITIONAL_RESIDUAL_BATCH_PROBE",
                "group_ids": ids,
                "accepted": accepted,
                "strict_regression_free": strict,
                "gain": gain,
                "trial_id": trial.get("trial_id", ""),
            })
            if accepted:
                selected = proposed
                current_trial = trial
            elif len(synergy_units) > 1 and budget.available():
                selected, current_trial, synergy_rejected = _adaptive_batch_repair(
                    base_selected=selected,
                    base_trial=current_trial,
                    units=synergy_units,
                    objective_context=objective_context,
                    groups_by_id=groups_by_id,
                    evaluate=evaluate,
                    budget=budget,
                    label_prefix="conditional_residual_repair",
                    trace=trace,
                    preferred_group_ids=preferred_set,
                )
            else:
                synergy_rejected = list(synergy_units)

    final_trial = dict(current_trial)
    final_strict = composition_is_strictly_regression_free(as_mapping(final_trial.get("proof_impact")))
    final_trial_groups = set(str(x) for x in as_list(final_trial.get("group_ids")) if str(x))
    exact_final_witness = (not selected and not final_trial_groups) or final_trial_groups == set(selected)
    if selected and not exact_final_witness:
        final_strict = False

    final_demands, final_slots = _coverage(objective_context + selected, groups_by_id)
    boundary_groups = [
        gid for gid in selected
        if str(certifications_by_id.get(gid, {}).get("status", "")) == CertificationStatus.CERTIFIED_WITH_BOUNDARY_ASSUMPTION.value
    ]
    conditional_selected = [
        gid for gid in selected
        if str(certifications_by_id.get(gid, {}).get("status", "")) == CertificationStatus.CONDITIONALLY_COMPATIBLE.value
    ]
    inconclusive_selected = [
        gid for gid in selected
        if str(certifications_by_id.get(gid, {}).get("status", "")) == CertificationStatus.INCONCLUSIVE.value
    ]
    recovered = sorted_unique(conditional_selected + inconclusive_selected) if final_strict else []
    preferred_selected = sorted(set(selected) & preferred_set)
    preferred_uncertified = sorted(preferred_set - set(selected) - set(preexisting))
    legacy_estimate = max(0, len(planned) + (1 if planned else 0))
    search_stop_reason = budget.stop_reason()
    budget_reasons = {"TRIAL_BUDGET_EXHAUSTED", "WALL_BUDGET_EXHAUSTED", "EXTERNAL_BUDGET_EXHAUSTED"}
    return {
        "policy_version": COMPOSITION_POLICY_VERSION,
        "strategy": "LAZY_PREVIEW_HOST_ENVELOPE_BATCH_RECOVERY",
        "selected_group_ids": selected,
        "preexisting_group_ids": preexisting,
        "selected_boundary_assumption_group_ids": boundary_groups,
        "conditionally_compatible_groups_certified_in_composition": conditional_selected if final_strict else [],
        "inconclusive_groups_certified_in_composition": inconclusive_selected if final_strict else [],
        "composition_recovered_group_ids": recovered,
        "preview_preferred_group_ids": preferred,
        "preview_preferred_selected_group_ids": preferred_selected,
        "preview_preferred_unselected_group_ids": preferred_uncertified,
        "preview_preservation_ratio": (len(preferred_selected) / len(preferred)) if preferred else 1.0,
        "preview_plan": {
            "selected_group_ids": preview_plan,
            "skipped": preview_skipped,
            "host_units": [list(x) for x in host_units],
        },
        "dominated_group_ids": sorted(dominated),
        "dominance_records": dominance_records,
        "static_plan": static_plan,
        "initial_planned_group_ids": planned,
        "initial_batch_passed": initial_batch_passed,
        "repair_triggered": repair_triggered,
        "repair_rejected_group_ids": sorted_unique(gid for unit in repair_rejected for gid in unit),
        "fallback_rejected_group_ids": sorted_unique(gid for unit in fallback_rejected for gid in unit),
        "conditional_dependency_plan": {
            "pool_group_ids": synergy.get("pool_group_ids", []),
            "units": [list(x) for x in synergy_units],
            "skipped": synergy.get("skipped", []),
            "selected_support_functions": synergy.get("selected_support_functions", []),
            "selected_before_conditional_phase": synergy_selected_before,
            "rejected_units": [list(x) for x in synergy_rejected],
        },
        "trace": trace,
        "num_composition_trials": budget.used,
        "max_composition_trials": budget.limit,
        "search_stop_reason": search_stop_reason,
        "budget_exhausted": search_stop_reason in budget_reasons,
        "budget_stop_reason": search_stop_reason if search_stop_reason in budget_reasons else "",
        "legacy_greedy_wp_trials_estimate": legacy_estimate,
        "estimated_wp_trials_avoided_vs_e10": max(0, legacy_estimate - budget.used),
        "final_trial_reused_from_accepted_state": True,
        "final_trial_exact_selected_composition": exact_final_witness,
        "final_trial": final_trial,
        "final_regression_free": final_strict,
        "covered_demand_ids": sorted(final_demands),
        "covered_completion_slot_ids": sorted(final_slots),
    }


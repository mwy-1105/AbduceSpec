"""Stable proof-obligation alignment and proof-impact classification for E1/E2.

E1.7 retains shared-key, side-local uniqueness for cross-run identity alignment and records whether an individually inconclusive group is safe to
*retry* inside a larger composition.  Retry eligibility is not certification:
only a later exact whole-composition WP witness may upgrade the group.
"""
from __future__ import annotations

COMPONENT_REVISION = "StageE.12.14"

from collections import defaultdict, deque
from typing import Any, Deque, Dict, Iterable, List, Mapping, MutableMapping, Sequence, Set, Tuple

from stage_e_build import PROOF_IMPACT_POLICY_VERSION
from stage_e_schema import CertificationStatus, ProofImpact, RequireScope
from stage_e_utils import (
    as_list,
    as_mapping,
    explicit_invalid,
    goal_open,
    goal_passed,
    goal_ref,
    non_smoke_goals,
    smoke_goals,
    sorted_unique,
    stage_a_report_usable,
    stage_a_authoritative_empty,
    stage_a_soundness_clear,
    stage_a_certification_eligible,
    stage_a_scoped_scope,
    stage_a_effective_config_fingerprint,
)


def _key(goal: Mapping[str, Any], name: str) -> str:
    return str(goal.get(name, "") or "")


def _ambiguous_keys_for_indices(
    goals: Sequence[Mapping[str, Any]], indices: Sequence[int], key_name: str
) -> Set[str]:
    """Return keys that are non-unique *within one report side*.

    Cross-run descriptor drift is expected after ACSL insertion: line/source
    anchors can change even when Stage A preserves the same canonical goal_id.
    Treating the union of baseline and candidate descriptors as one namespace
    therefore creates false collisions.  A matching key is ambiguous only when
    it occurs more than once within the currently-unmatched baseline side or
    more than once within the currently-unmatched candidate side.
    """
    counts: Dict[str, int] = defaultdict(int)
    for i in indices:
        key = _key(goals[i], key_name)
        if key:
            counts[key] += 1
    return {key for key, count in counts.items() if count > 1}


def _normalized_property_text(goal: Mapping[str, Any]) -> str:
    return " ".join(str(goal.get("property_text", "") or "").split())


def _identity_compatible(
    old: Mapping[str, Any], new: Mapping[str, Any], key_name: str
) -> bool:
    """Guard unique-key matches against accidental key reuse.

    Function/kind/call boundary are cheap structural sanity checks.  For the
    strongest goal_id key, two non-empty property texts must also agree; source
    anchors and line coordinates are intentionally ignored because ACSL
    insertion legitimately moves them.
    """
    for field in ("function", "kind"):
        a = str(old.get(field, "") or "")
        b = str(new.get(field, "") or "")
        if a and b and a != b:
            return False
    for field in ("caller", "callee"):
        a = str(old.get(field, "") or "")
        b = str(new.get(field, "") or "")
        if a and b and a != b:
            return False
    if key_name == "goal_id":
        a = _normalized_property_text(old)
        b = _normalized_property_text(new)
        if a and b and a != b:
            return False
    return True


def _match_pass(
    before: Sequence[Mapping[str, Any]],
    after: Sequence[Mapping[str, Any]],
    unmatched_before: List[int],
    unmatched_after: List[int],
    key_name: str,
    forbidden: Set[str],
) -> Tuple[List[Tuple[int, int, str]], List[int], List[int]]:
    index: MutableMapping[str, Deque[int]] = defaultdict(deque)
    for j in unmatched_after:
        key = _key(after[j], key_name)
        if key and key not in forbidden:
            index[key].append(j)
    matched: List[Tuple[int, int, str]] = []
    remaining_before: List[int] = []
    consumed: Set[int] = set()
    for i in unmatched_before:
        key = _key(before[i], key_name)
        queue = index.get(key)
        if key and key not in forbidden and queue:
            j = queue[0]
            if _identity_compatible(before[i], after[j], key_name):
                queue.popleft()
                consumed.add(j)
                matched.append((i, j, key_name))
            else:
                remaining_before.append(i)
        else:
            remaining_before.append(i)
    remaining_after = [j for j in unmatched_after if j not in consumed]
    return matched, remaining_before, remaining_after


def match_goals(
    before: Sequence[Mapping[str, Any]], after: Sequence[Mapping[str, Any]]
) -> Tuple[List[Tuple[int, int, str]], List[int], List[int], Dict[str, List[str]]]:
    """Align goals using the strongest key that is unique on each report side.

    Multiplicity remains fail-closed only for keys shared across the two
    currently-unmatched report sides.  Duplicate signatures that occur solely
    among candidate-new goals (or solely among unmatched baseline goals) are
    not cross-run identity ambiguity and therefore do not block certification.
    A shared key is paired only when it is unique on both sides and passes the
    structural compatibility guard.
    """
    unmatched_before = list(range(len(before)))
    unmatched_after = list(range(len(after)))
    matches: List[Tuple[int, int, str]] = []
    collisions: Dict[str, List[str]] = {}
    for key_name in ("goal_id", "semantic_signature", "relaxed_signature"):
        # A duplicate key blocks cross-run alignment only when that key is
        # present on BOTH currently-unmatched sides.  Candidate-only duplicates
        # are simply multiple new obligations; baseline-only duplicates are
        # simply unmatched baseline obligations.  Treating either as an
        # identity collision falsely rejects valid candidate envelopes.
        before_keys = {_key(before[i], key_name) for i in unmatched_before if _key(before[i], key_name)}
        after_keys = {_key(after[j], key_name) for j in unmatched_after if _key(after[j], key_name)}
        shared = before_keys & after_keys
        before_ambiguous = _ambiguous_keys_for_indices(before, unmatched_before, key_name)
        after_ambiguous = _ambiguous_keys_for_indices(after, unmatched_after, key_name)
        forbidden = shared & (before_ambiguous | after_ambiguous)
        if forbidden:
            collisions[key_name] = sorted(forbidden)
        batch, unmatched_before, unmatched_after = _match_pass(
            before, after, unmatched_before, unmatched_after, key_name, forbidden
        )
        matches.extend(batch)
    return matches, unmatched_before, unmatched_after, collisions



def _property_family_key(goal: Mapping[str, Any]) -> Tuple[str, str, str, str, str] | None:
    """Canonical source-property family for conservative WP split/merge alignment."""
    property_id = str(goal.get("property_id", "") or "")
    function = str(goal.get("function", "") or "")
    kind = str(goal.get("kind", "") or "")
    if not property_id or not function or not kind:
        return None
    return (
        function,
        property_id,
        kind,
        str(goal.get("caller", "") or ""),
        str(goal.get("callee", "") or ""),
    )


def _family_property_text_compatible(
    before: Sequence[Mapping[str, Any]], after: Sequence[Mapping[str, Any]],
    bidx: Sequence[int], aidx: Sequence[int],
) -> bool:
    btexts = {_normalized_property_text(before[i]) for i in bidx if _normalized_property_text(before[i])}
    atexts = {_normalized_property_text(after[j]) for j in aidx if _normalized_property_text(after[j])}
    return not (btexts and atexts) or btexts == atexts


def _reconcile_property_families(
    before: Sequence[Mapping[str, Any]],
    after: Sequence[Mapping[str, Any]],
    unmatched_before: Sequence[int],
    unmatched_after: Sequence[int],
) -> Tuple[List[Dict[str, Any]], List[int], List[int]]:
    """Reconcile only exact property_id/function/kind WP split/merge families.

    Adding loop contracts may change one source property from several WP parts
    into one aggregate goal (or vice versa).  This is not handled by relaxed
    signature guessing: the canonical property family must agree exactly.
    """
    bmap: Dict[Tuple[str, str, str, str, str], List[int]] = defaultdict(list)
    amap: Dict[Tuple[str, str, str, str, str], List[int]] = defaultdict(list)
    for i in unmatched_before:
        key = _property_family_key(before[i])
        if key is not None:
            bmap[key].append(i)
    for j in unmatched_after:
        key = _property_family_key(after[j])
        if key is not None:
            amap[key].append(j)
    reconciled: List[Dict[str, Any]] = []
    consumed_b: Set[int] = set()
    consumed_a: Set[int] = set()
    for key in sorted(set(bmap) & set(amap)):
        bidx, aidx = bmap[key], amap[key]
        if len(bidx) == 1 and len(aidx) == 1:
            continue
        if not _family_property_text_compatible(before, after, bidx, aidx):
            continue
        reconciled.append({
            "family_key": {"function": key[0], "property_id": key[1], "kind": key[2], "caller": key[3], "callee": key[4]},
            "baseline_indices": list(bidx),
            "candidate_indices": list(aidx),
        })
        consumed_b.update(bidx)
        consumed_a.update(aidx)
    return reconciled, [i for i in unmatched_before if i not in consumed_b], [j for j in unmatched_after if j not in consumed_a]


def _filter_residual_collisions(
    collisions: Mapping[str, Sequence[str]],
    before: Sequence[Mapping[str, Any]], after: Sequence[Mapping[str, Any]],
    unmatched_before: Sequence[int], unmatched_after: Sequence[int],
) -> Dict[str, List[str]]:
    """Retain only collision keys that still span both unresolved sides."""
    out: Dict[str, List[str]] = {}
    for key_name, values in collisions.items():
        bkeys = {_key(before[i], key_name) for i in unmatched_before if _key(before[i], key_name)}
        akeys = {_key(after[j], key_name) for j in unmatched_after if _key(after[j], key_name)}
        remain = sorted(set(str(x) for x in values) & bkeys & akeys)
        if remain:
            out[key_name] = remain
    return out


def _config_fingerprint(report: Mapping[str, Any]) -> str:
    return stage_a_effective_config_fingerprint(report)


def _is_call_precondition(goal: Mapping[str, Any]) -> bool:
    kind = str(goal.get("kind", "")).upper()
    text = " ".join([
        kind,
        str(goal.get("goal_id", "")),
        str(goal.get("property_id", "")),
        str(goal.get("description", "")),
    ]).upper()
    return "CALL_PRECONDITION" in text or ("PRECONDITION" in text and "CALL" in text)


def _report_pair(
    baseline: Mapping[str, Any], candidate: Mapping[str, Any]
) -> Dict[str, Any]:
    before = non_smoke_goals(baseline)
    after = non_smoke_goals(candidate)
    matches, ub, ua, collisions = match_goals(before, after)
    family_reconciliations, ub, ua = _reconcile_property_families(before, after, ub, ua)
    collisions = _filter_residual_collisions(collisions, before, after, ub, ua)

    impacts: List[Dict[str, Any]] = []
    solved: List[str] = []
    preserved: List[str] = []
    regressed: List[str] = []
    remains_open: List[str] = []
    inconclusive: List[str] = []

    for i, j, matched_by in matches:
        old, new = before[i], after[j]
        old_id = str(old.get("goal_id", ""))
        if goal_open(old) and goal_passed(new):
            effect = ProofImpact.SOLVES.value
            solved.append(old_id)
        elif goal_passed(old) and goal_passed(new):
            effect = ProofImpact.PRESERVES.value
            preserved.append(old_id)
        elif goal_passed(old) and goal_open(new):
            effect = ProofImpact.REGRESSES.value
            regressed.append(old_id)
        elif goal_open(old) and goal_open(new):
            effect = ProofImpact.REMAINS_OPEN.value
            remains_open.append(old_id)
        else:
            effect = ProofImpact.INCONCLUSIVE.value
            inconclusive.append(old_id)
        impacts.append({
            "baseline_goal": goal_ref(old),
            "candidate_goal": goal_ref(new),
            "effect": effect,
            "matched_by": matched_by,
        })

    family_invalid_candidate_goals: List[Mapping[str, Any]] = []
    family_records: List[Dict[str, Any]] = []
    for family in family_reconciliations:
        bidx = [int(x) for x in as_list(family.get("baseline_indices"))]
        aidx = [int(x) for x in as_list(family.get("candidate_indices"))]
        candidate_family = [after[j] for j in aidx]
        candidate_all_passed = bool(candidate_family) and all(goal_passed(x) for x in candidate_family)
        candidate_any_open = any(goal_open(x) for x in candidate_family)
        candidate_invalid = [x for x in candidate_family if explicit_invalid(x)]
        family_invalid_candidate_goals.extend(candidate_invalid)
        effects: List[Dict[str, Any]] = []
        for i in bidx:
            old = before[i]
            old_id = str(old.get("goal_id", ""))
            if goal_open(old) and candidate_all_passed:
                effect = ProofImpact.SOLVES.value
                solved.append(old_id)
            elif goal_passed(old) and candidate_all_passed:
                effect = ProofImpact.PRESERVES.value
                preserved.append(old_id)
            elif goal_passed(old) and not candidate_all_passed:
                effect = ProofImpact.REGRESSES.value
                regressed.append(old_id)
            elif goal_open(old) and candidate_any_open:
                effect = ProofImpact.REMAINS_OPEN.value
                remains_open.append(old_id)
            else:
                effect = ProofImpact.INCONCLUSIVE.value
                inconclusive.append(old_id)
            effects.append({"baseline_goal_id": old_id, "effect": effect})
            impacts.append({
                "baseline_goal": goal_ref(old),
                "candidate_goal": None,
                "candidate_goal_family": [goal_ref(x) for x in candidate_family],
                "effect": effect,
                "matched_by": "property_family_split_merge",
            })
        family_records.append({
            "family_key": dict(as_mapping(family.get("family_key"))),
            "baseline_goals": [goal_ref(before[i]) for i in bidx],
            "candidate_goals": [goal_ref(after[j]) for j in aidx],
            "candidate_all_passed": candidate_all_passed,
            "effects": effects,
        })

    for i in ub:
        old = before[i]
        old_id = str(old.get("goal_id", ""))
        # Disappearance is not treated as proof.  Stage A's report-property
        # reconciliation is deliberately not reimplemented here; absence under
        # a changed annotation set is therefore conservative INCONCLUSIVE.
        effect = ProofImpact.INCONCLUSIVE.value
        if goal_passed(old):
            regressed.append(old_id)
        else:
            inconclusive.append(old_id)
        impacts.append({
            "baseline_goal": goal_ref(old),
            "candidate_goal": None,
            "effect": effect,
            "matched_by": "UNMATCHED_BASELINE",
        })

    new_goals = [after[j] for j in ua]
    new_valid = [x for x in new_goals if goal_passed(x)]
    new_open = [x for x in new_goals if goal_open(x)]

    # Smoke is a separate hard regression channel.
    smoke_before = smoke_goals(baseline)
    smoke_after = smoke_goals(candidate)
    smatches, sub, sua, smoke_collisions = match_goals(smoke_before, smoke_after)
    smoke_regressions: List[Dict[str, Any]] = []
    for i, j, matched_by in smatches:
        old, new = smoke_before[i], smoke_after[j]
        if goal_passed(old) and not goal_passed(new):
            smoke_regressions.append({
                "baseline": goal_ref(old), "candidate": goal_ref(new), "matched_by": matched_by
            })
    # A newly failing smoke goal is always a regression.  A baseline failing
    # smoke goal is not made worse merely by remaining failed.
    for j in sua:
        if not goal_passed(smoke_after[j]):
            smoke_regressions.append({
                "baseline": None, "candidate": goal_ref(smoke_after[j]), "matched_by": "NEW_SMOKE_FAILURE"
            })
    # Missing previously-valid smoke goals are identity uncertainty and block
    # certification conservatively.
    missing_valid_smoke = [goal_ref(smoke_before[i]) for i in sub if goal_passed(smoke_before[i])]

    baseline_fp = _config_fingerprint(baseline)
    candidate_fp = _config_fingerprint(candidate)
    baseline_scope = stage_a_scoped_scope(baseline)
    candidate_scope = stage_a_scoped_scope(candidate)
    scope_comparable = bool(
        (not baseline_scope and not candidate_scope)
        or (baseline_scope and candidate_scope and baseline_scope == candidate_scope)
    )
    config_comparable = bool(baseline_fp and candidate_fp and baseline_fp == candidate_fp and scope_comparable)
    usable = stage_a_report_usable(baseline) and stage_a_report_usable(candidate)
    soundness_clear = stage_a_soundness_clear(baseline) and stage_a_soundness_clear(candidate)
    baseline_certification_eligible = stage_a_certification_eligible(baseline) or stage_a_authoritative_empty(baseline)
    candidate_certification_eligible = stage_a_certification_eligible(candidate)

    non_call_new_open = [x for x in new_open if not _is_call_precondition(x)]
    call_new_open = [x for x in new_open if _is_call_precondition(x)]
    explicit_invalid_new = [x for x in new_open if explicit_invalid(x)] + list(family_invalid_candidate_goals)

    regression_free = bool(
        usable
        and soundness_clear
        and config_comparable
        and not collisions
        and not smoke_collisions
        and not regressed
        and not smoke_regressions
        and not missing_valid_smoke
        and not non_call_new_open
        and not call_new_open
    )

    return {
        "policy_version": PROOF_IMPACT_POLICY_VERSION,
        "baseline_config_fingerprint": baseline_fp,
        "candidate_config_fingerprint": candidate_fp,
        "config_comparable": config_comparable,
        "scope_comparable": scope_comparable,
        "baseline_wp_function_scope": baseline_scope,
        "candidate_wp_function_scope": candidate_scope,
        "reports_usable": usable,
        "reports_soundness_clear": soundness_clear,
        "baseline_certification_eligible": baseline_certification_eligible,
        "candidate_certification_eligible": candidate_certification_eligible,
        "goal_identity_collisions": collisions,
        "property_family_reconciliations": family_records,
        "smoke_identity_collisions": smoke_collisions,
        "impacts": impacts,
        "solved_baseline_open_goal_ids": sorted_unique(solved),
        "preserved_baseline_valid_goal_ids": sorted_unique(preserved),
        "regressed_baseline_valid_goal_ids": sorted_unique(regressed),
        "remaining_open_baseline_goal_ids": sorted_unique(remains_open),
        "inconclusive_baseline_goal_ids": sorted_unique(inconclusive),
        "new_goals": [goal_ref(x) for x in new_goals],
        "new_valid_goals": [goal_ref(x) for x in new_valid],
        "new_open_goals": [goal_ref(x) for x in new_open],
        "new_open_call_preconditions": [goal_ref(x) for x in call_new_open],
        "new_open_non_call_obligations": [goal_ref(x) for x in non_call_new_open],
        "explicit_invalid_new_goals": [goal_ref(x) for x in explicit_invalid_new],
        "smoke_regressions": smoke_regressions,
        "missing_previously_valid_smoke_goals": missing_valid_smoke,
        "num_baseline_non_smoke_goals": len(before),
        "num_candidate_non_smoke_goals": len(after),
        "num_solved": len(set(solved)),
        "num_regressed": len(set(regressed)),
        "num_new_open": len(new_open),
        "num_new_valid": len(new_valid),
        "regression_free": regression_free,
    }


def analyze_report_pair(baseline: Mapping[str, Any], candidate: Mapping[str, Any]) -> Dict[str, Any]:
    return _report_pair(baseline, candidate)


def _internal_calls_to(stage_b: Mapping[str, Any], function_id: str, function_name: str) -> List[Mapping[str, Any]]:
    calls = as_list(as_mapping(stage_b.get("program_index")).get("calls"))
    out: List[Mapping[str, Any]] = []
    for call in calls:
        if not isinstance(call, Mapping):
            continue
        callee_id = str(call.get("callee_id", call.get("resolved_callee_id", "")) or "")
        callee = str(call.get("callee", call.get("callee_name", "")) or "")
        direct = call.get("direct")
        if direct is False:
            continue
        if (function_id and callee_id == function_id) or (function_name and callee == function_name):
            out.append(call)
    return out


def _open_call_preconditions_for_function(impact: Mapping[str, Any], function_name: str) -> List[Mapping[str, Any]]:
    out = []
    for goal in as_list(impact.get("new_open_call_preconditions")):
        if not isinstance(goal, Mapping):
            continue
        callee = str(goal.get("callee", "") or "")
        text = " ".join([
            str(goal.get("goal_id", "")), str(goal.get("property_id", "")), str(goal.get("property_text", ""))
        ])
        if not function_name or callee == function_name or function_name in text:
            out.append(goal)
    return out



def deferred_group_certification(
    *,
    group: Mapping[str, Any],
    candidates: Mapping[str, Mapping[str, Any]],
    stage_b: Mapping[str, Any],
    materialization: Mapping[str, Any],
) -> Dict[str, Any]:
    """Build a truthful no-WP E1 record for lazy composition certification.

    This does NOT certify the group.  It only records static requires scope and
    makes the group eligible for an exact E3 composition-context WP witness.
    API-boundary assumptions can be identified statically from the absence of
    internal callers; requires with internal callers remain UNESTABLISHED until
    the final strict composition proves that no call precondition is open.
    """
    clause_ids = [str(x) for x in as_list(group.get("clause_ids"))]
    clauses = [candidates[x] for x in clause_ids if x in candidates]
    inserted = set(str(x) for x in as_list(materialization.get("selected_candidate_ids")))
    skipped = set(str(x) for x in as_list(materialization.get("skipped_preexisting_or_duplicate_candidate_ids")))
    require_scopes: List[Dict[str, Any]] = []
    clause_certifications: List[Dict[str, Any]] = []
    boundary_assumptions = 0
    unestablished_requires = 0

    for clause in clauses:
        cid = str(clause.get("candidate_id", ""))
        kind = str(clause.get("clause_kind", "")).upper()
        if cid in skipped and cid not in inserted:
            scope = RequireScope.PREEXISTING.value if kind == "REQUIRES" else "BASELINE_CONTEXT"
            cstatus = "PREEXISTING"
            if kind == "REQUIRES":
                require_scopes.append({
                    "candidate_id": cid,
                    "target_function": str(clause.get("target_function", "")),
                    "scope": scope,
                    "num_internal_callsites": 0,
                    "open_call_preconditions": [],
                })
        elif kind == "REQUIRES":
            fid = str(clause.get("target_function_id", ""))
            fname = str(clause.get("target_function", ""))
            calls = _internal_calls_to(stage_b, fid, fname)
            if not calls:
                scope = RequireScope.API_BOUNDARY_ASSUMPTION.value
                boundary_assumptions += 1
                cstatus = scope
            else:
                scope = RequireScope.UNESTABLISHED.value
                unestablished_requires += 1
                cstatus = "PENDING_COMPOSITION_CALLSITE_PROOF"
            require_scopes.append({
                "candidate_id": cid,
                "target_function": fname,
                "scope": scope,
                "num_internal_callsites": len(calls),
                "open_call_preconditions": [],
            })
        else:
            scope = "COMPOSITION_CONTEXT"
            cstatus = "PENDING_EXACT_COMPOSITION_WP"
        clause_certifications.append({
            "candidate_id": cid,
            "clause_kind": kind,
            "certification_status": cstatus,
            "certification_scope": scope,
            "rendered_acsl": str(clause.get("rendered_acsl", "")),
        })

    if materialization.get("preexisting_only"):
        status = CertificationStatus.PREEXISTING.value
        reason = "All group clauses are already present in the trusted baseline source."
        recovery = False
        probe_mode = "PREEXISTING_NO_WP"
    else:
        status = CertificationStatus.INCONCLUSIVE.value
        reason = (
            "E1 lazy mode deliberately deferred standalone WP. The group is not trusted "
            "until an exact E3 composition-context Stage-A/WP witness accepts it."
        )
        recovery = True
        probe_mode = "DEFERRED_TO_COMPOSITION"

    return {
        "candidate_group_id": str(group.get("candidate_group_id", "")),
        "target_pack_id": str(group.get("target_pack_id", "")),
        "status": status,
        "reason": reason,
        "require_scopes": require_scopes,
        "num_boundary_assumptions": boundary_assumptions,
        "num_unestablished_requires": unestablished_requires,
        "clause_certifications": clause_certifications,
        "proof_impact": {},
        "composition_recovery_eligible": recovery,
        "composition_recovery_reason": "DEFERRED_EXACT_COMPOSITION_WP_REQUIRED" if recovery else "",
        "e1_probe_mode": probe_mode,
    }


def promote_deferred_require_scopes_after_composition(
    cert: Mapping[str, Any], *, final_strict: bool
) -> Dict[str, Any]:
    """Upgrade deferred internal-call requires after an exact strict witness.

    No new theorem claim is made: the E1 group remains INCONCLUSIVE.  This only
    records that the exact final composition has no open call preconditions, so
    internal-call requires are CALLSITE_PROVEN in that final context.  True API
    boundary assumptions remain explicit assumptions.
    """
    out = dict(cert)
    if not final_strict or str(out.get("e1_probe_mode", "")) != "DEFERRED_TO_COMPOSITION":
        return out
    scopes = []
    scope_by_id: Dict[str, str] = {}
    for item in as_list(out.get("require_scopes")):
        if not isinstance(item, Mapping):
            continue
        value = dict(item)
        if str(value.get("scope", "")) == RequireScope.UNESTABLISHED.value and int(value.get("num_internal_callsites", 0) or 0) > 0:
            value["scope"] = RequireScope.CALLSITE_PROVEN.value
        scopes.append(value)
        scope_by_id[str(value.get("candidate_id", ""))] = str(value.get("scope", ""))
    clauses = []
    for item in as_list(out.get("clause_certifications")):
        if not isinstance(item, Mapping):
            continue
        value = dict(item)
        cid = str(value.get("candidate_id", ""))
        kind = str(value.get("clause_kind", "")).upper()
        if kind == "REQUIRES":
            scope = scope_by_id.get(cid, str(value.get("certification_scope", "")))
            value["certification_scope"] = scope
            value["certification_status"] = scope
        else:
            value["certification_scope"] = "COMPOSITION_CONTEXT_EXACT_WP"
            value["certification_status"] = "SUPPORTED_BY_EXACT_COMPOSITION_CONTEXT"
        clauses.append(value)
    out["require_scopes"] = scopes
    out["clause_certifications"] = clauses
    out["num_unestablished_requires"] = sum(1 for x in scopes if str(x.get("scope", "")) == RequireScope.UNESTABLISHED.value)
    out["composition_scope_finalized"] = True
    return out


def classify_group_trial(
    *,
    baseline: Mapping[str, Any],
    candidate_report: Mapping[str, Any],
    group: Mapping[str, Any],
    candidates: Mapping[str, Mapping[str, Any]],
    stage_b: Mapping[str, Any],
    materialization: Mapping[str, Any],
    verifier_execution: Mapping[str, Any],
) -> Dict[str, Any]:
    impact = analyze_report_pair(baseline, candidate_report)
    clause_ids = [str(x) for x in as_list(group.get("clause_ids"))]
    clauses = [candidates[x] for x in clause_ids if x in candidates]
    inserted = set(str(x) for x in as_list(materialization.get("selected_candidate_ids")))
    skipped = set(str(x) for x in as_list(materialization.get("skipped_preexisting_or_duplicate_candidate_ids")))
    requires = [c for c in clauses if str(c.get("clause_kind", "")).upper() == "REQUIRES"]
    proof_bearing = [c for c in clauses if str(c.get("clause_kind", "")).upper() != "REQUIRES"]

    require_scopes: List[Dict[str, Any]] = []
    boundary_assumptions = 0
    unestablished_requires = 0
    for clause in requires:
        cid = str(clause.get("candidate_id", ""))
        if cid in skipped and cid not in inserted:
            scope = RequireScope.PREEXISTING.value
            call_count = 0
            open_calls: List[Mapping[str, Any]] = []
        else:
            fid = str(clause.get("target_function_id", ""))
            fname = str(clause.get("target_function", ""))
            calls = _internal_calls_to(stage_b, fid, fname)
            call_count = len(calls)
            open_calls = _open_call_preconditions_for_function(impact, fname)
            if open_calls:
                scope = RequireScope.UNESTABLISHED.value
                unestablished_requires += 1
            elif call_count == 0:
                scope = RequireScope.API_BOUNDARY_ASSUMPTION.value
                boundary_assumptions += 1
            else:
                scope = RequireScope.CALLSITE_PROVEN.value
        require_scopes.append({
            "candidate_id": cid,
            "target_function": str(clause.get("target_function", "")),
            "scope": scope,
            "num_internal_callsites": call_count,
            "open_call_preconditions": [dict(x) for x in open_calls],
        })

    return_code = verifier_execution.get("return_code")
    execution_failed = (
        bool(verifier_execution.get("timed_out"))
        or bool(verifier_execution.get("error"))
        or (return_code is not None and int(return_code) != 0)
    )
    if materialization.get("preexisting_only"):
        status = CertificationStatus.PREEXISTING.value
        reason = "All group clauses are already present in the trusted baseline source."
    elif execution_failed:
        status = CertificationStatus.ABORTED.value
        reason = "Stage-A verifier execution did not produce a trustworthy materialized report."
    elif not impact.get("reports_usable") or not impact.get("config_comparable"):
        status = CertificationStatus.INCONCLUSIVE.value
        reason = "Baseline/candidate Stage-A reports are not fully comparable under one verification configuration."
    elif not impact.get("reports_soundness_clear", False):
        status = CertificationStatus.INCONCLUSIVE.value
        reason = "Stage A reports a blocking certification-soundness hazard in the baseline or candidate run."
    elif not impact.get("candidate_certification_eligible", True):
        status = CertificationStatus.INCONCLUSIVE.value
        reason = "The candidate Stage-A run is not certification-eligible; it cannot become trusted Stage-E evidence."
    elif impact.get("goal_identity_collisions") or impact.get("smoke_identity_collisions"):
        status = CertificationStatus.INCONCLUSIVE.value
        reason = "Goal identity is ambiguous under the multiplicity-preserving alignment policy."
    elif impact.get("explicit_invalid_new_goals"):
        status = CertificationStatus.INVALID.value
        reason = "Verifier reported an explicit invalid/counterexample result for a new candidate obligation."
    elif impact.get("regressed_baseline_valid_goal_ids") or impact.get("smoke_regressions") or impact.get("missing_previously_valid_smoke_goals"):
        status = CertificationStatus.INCONCLUSIVE.value
        reason = "The group disturbs a previously valid baseline obligation or smoke property."
    elif impact.get("new_open_non_call_obligations"):
        status = CertificationStatus.INCONCLUSIVE.value
        reason = "One or more proof-bearing obligations introduced by the group remain unproved."
    elif unestablished_requires:
        status = CertificationStatus.CONDITIONALLY_COMPATIBLE.value
        reason = "The group introduces call-precondition obligations that may be discharged by a bounded supporting composition."
    else:
        # A non-requires clause must leave observable WP evidence: either it
        # closes a baseline goal or it creates a new valid proof obligation.
        proof_evidence = int(impact.get("num_solved", 0)) + int(impact.get("num_new_valid", 0))
        inserted_proof_bearing = [c for c in proof_bearing if str(c.get("candidate_id", "")) in inserted]
        if inserted_proof_bearing and proof_evidence <= 0:
            status = CertificationStatus.INCONCLUSIVE.value
            reason = "Inserted proof-bearing clause(s) produced no attributable WP proof evidence; certification fails closed."
        elif boundary_assumptions:
            status = CertificationStatus.CERTIFIED_WITH_BOUNDARY_ASSUMPTION.value
            reason = "All generated proof obligations are closed; one or more requires clauses remain explicit API-boundary assumptions."
        else:
            status = CertificationStatus.CERTIFIED.value
            reason = "All generated proof obligations are closed and no baseline regression was observed."

    clause_certifications: List[Dict[str, Any]] = []
    scopes_by_id = {str(x.get("candidate_id", "")): x for x in require_scopes}
    for clause in clauses:
        cid = str(clause.get("candidate_id", ""))
        kind = str(clause.get("clause_kind", "")).upper()
        if cid in skipped and cid not in inserted:
            cstatus = "PREEXISTING"
            scope = RequireScope.PREEXISTING.value if kind == "REQUIRES" else "BASELINE_CONTEXT"
        elif kind == "REQUIRES":
            scope = str(scopes_by_id.get(cid, {}).get("scope", RequireScope.UNESTABLISHED.value))
            cstatus = scope
        elif status in {CertificationStatus.CERTIFIED.value, CertificationStatus.CERTIFIED_WITH_BOUNDARY_ASSUMPTION.value}:
            cstatus = "SUPPORTED_BY_CERTIFIED_GROUP_CONTEXT"
            scope = "GROUP_CONTEXT"
        elif status == CertificationStatus.CONDITIONALLY_COMPATIBLE.value:
            cstatus = "PENDING_SUPPORTING_COMPOSITION"
            scope = "GROUP_CONTEXT"
        else:
            cstatus = status
            scope = "GROUP_CONTEXT"
        clause_certifications.append({
            "candidate_id": cid,
            "clause_kind": kind,
            "certification_status": cstatus,
            "certification_scope": scope,
            "rendered_acsl": str(clause.get("rendered_acsl", "")),
        })

    # An E1 TIMEOUT/UNKNOWN is evidence of uncertainty, not falsity.  Some
    # Stage-D contracts are intentionally distributed across several target
    # packs on the same function (e.g. requires/frame/postcondition siblings).
    # Testing one pack alone can therefore be inconclusive even though the
    # complete host contract is provable.  Mark only clean uncertainty as
    # composition-recoverable; explicit invalidity, baseline regression, smoke
    # regression, identity ambiguity, unusable reports and verifier aborts are
    # never eligible for this recovery route.
    clean_for_composition_retry = bool(
        status in {
            CertificationStatus.INCONCLUSIVE.value,
            CertificationStatus.CONDITIONALLY_COMPATIBLE.value,
        }
        and impact.get("reports_usable")
        and impact.get("reports_soundness_clear", False)
        and impact.get("candidate_certification_eligible", True)
        and impact.get("config_comparable")
        and not impact.get("goal_identity_collisions")
        and not impact.get("smoke_identity_collisions")
        and not impact.get("explicit_invalid_new_goals")
        and not impact.get("regressed_baseline_valid_goal_ids")
        and not impact.get("smoke_regressions")
        and not impact.get("missing_previously_valid_smoke_goals")
        and not execution_failed
        and (
            bool(impact.get("new_open_non_call_obligations"))
            or bool(impact.get("new_open_call_preconditions"))
        )
    )
    recovery_reason = ""
    if clean_for_composition_retry:
        if status == CertificationStatus.CONDITIONALLY_COMPATIBLE.value:
            recovery_reason = "CALLSITE_SUPPORT_MAY_CLOSE_IN_COMPOSITION"
        else:
            recovery_reason = "TIMEOUT_OR_UNKNOWN_MAY_CLOSE_IN_HOST_ENVELOPE_CONTEXT"

    return {
        "candidate_group_id": str(group.get("candidate_group_id", "")),
        "target_pack_id": str(group.get("target_pack_id", "")),
        "status": status,
        "reason": reason,
        "require_scopes": require_scopes,
        "num_boundary_assumptions": boundary_assumptions,
        "num_unestablished_requires": unestablished_requires,
        "clause_certifications": clause_certifications,
        "proof_impact": impact,
        "composition_recovery_eligible": clean_for_composition_retry,
        "composition_recovery_reason": recovery_reason,
    }


def composition_is_strictly_regression_free(impact: Mapping[str, Any]) -> bool:
    return bool(
        impact.get("reports_usable")
        and impact.get("reports_soundness_clear", False)
        and impact.get("candidate_certification_eligible", True)
        and impact.get("config_comparable")
        and not impact.get("goal_identity_collisions")
        and not impact.get("smoke_identity_collisions")
        and not impact.get("regressed_baseline_valid_goal_ids")
        and not impact.get("smoke_regressions")
        and not impact.get("missing_previously_valid_smoke_goals")
        and not impact.get("new_open_non_call_obligations")
        and not impact.get("new_open_call_preconditions")
        and bool(impact.get("composition_proof_evidence_complete", True))
    )

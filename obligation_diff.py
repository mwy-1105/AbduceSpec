"""Multiplicity-preserving comparison of authoritative Stage-A WP reports."""
from __future__ import annotations

from collections import Counter, defaultdict, deque
from typing import Any, Deque, Dict, List, MutableMapping, Sequence, Set, Tuple

from obligations import ProofGoal, RunStatus, normalize_identifier, report_from_any
from source_map import anchor_core


def _goal_ref(goal: ProofGoal) -> Dict[str, Any]:
    return {
        "goal_id": goal.goal_id,
        "property_id": goal.property_id,
        "function": goal.function,
        "caller": goal.caller,
        "callee": goal.callee,
        "kind": goal.kind,
        "verdict": goal.verdict,
        "passed": goal.passed,
        "smoke": goal.smoke,
        "property_text": goal.property_text,
        "file": goal.file,
        "line": goal.line,
        "original_line": goal.original_line,
        "program_anchor": goal.program_anchor,
        "original_program_anchor": goal.original_program_anchor,
        "semantic_signature": goal.semantic_signature,
        "stable_signature": goal.stable_signature,
        "relaxed_signature": goal.relaxed_signature,
        "proof_outcome": goal.proof_outcome,
    }


def _ambiguous_keys(goals: Sequence[ProofGoal], key_name: str) -> Set[str]:
    descriptors: Dict[str, Set[str]] = defaultdict(set)
    for goal in goals:
        key = getattr(goal, key_name, "")
        if key:
            descriptors[key].add(goal.semantic_descriptor())
    return {key for key, values in descriptors.items() if len(values) > 1}


def _match_pass(
    before: Sequence[ProofGoal],
    after: Sequence[ProofGoal],
    unmatched_before: List[int],
    unmatched_after: List[int],
    key_name: str,
    forbidden_keys: Set[str],
) -> Tuple[List[Tuple[int, int, str]], List[int], List[int]]:
    after_index: MutableMapping[str, Deque[int]] = defaultdict(deque)
    for index in unmatched_after:
        key = getattr(after[index], key_name, "")
        if key and key not in forbidden_keys:
            after_index[key].append(index)

    matches: List[Tuple[int, int, str]] = []
    remaining_before: List[int] = []
    consumed_after: Set[int] = set()
    for index in unmatched_before:
        key = getattr(before[index], key_name, "")
        queue = after_index.get(key)
        if key and key not in forbidden_keys and queue:
            matched = queue.popleft()
            consumed_after.add(matched)
            matches.append((index, matched, key_name))
        else:
            remaining_before.append(index)
    remaining_after = [index for index in unmatched_after if index not in consumed_after]
    return matches, remaining_before, remaining_after


def _match_goals(
    before: Sequence[ProofGoal], after: Sequence[ProofGoal]
) -> Tuple[List[Tuple[int, int, str]], List[int], List[int], Dict[str, List[str]]]:
    unmatched_before = list(range(len(before)))
    unmatched_after = list(range(len(after)))
    matches: List[Tuple[int, int, str]] = []
    collision_report: Dict[str, List[str]] = {}
    combined = list(before) + list(after)
    for key_name in ("goal_id", "stable_signature", "semantic_signature", "relaxed_signature"):
        forbidden = _ambiguous_keys(combined, key_name)
        if forbidden:
            collision_report[key_name] = sorted(forbidden)
        new_matches, unmatched_before, unmatched_after = _match_pass(
            before,
            after,
            unmatched_before,
            unmatched_after,
            key_name,
            forbidden,
        )
        matches.extend(new_matches)
    return matches, unmatched_before, unmatched_after, collision_report


def _termination_role(goal: ProofGoal) -> str:
    if normalize_identifier(goal.kind) != "termination":
        return ""
    text = normalize_identifier(
        " ".join([goal.goal_id, goal.property_id, goal.description])
    )
    if "loop_variant" in text or "loop variant" in text or "variant at loop" in text:
        return "LOOP_VARIANT"
    if "terminates" in text or "termination-condition" in text or "termination condition" in text:
        return "FUNCTION_TERMINATION"
    return ""


def _report_property_candidates(
    goal: ProofGoal, report_properties: Sequence[ProofGoal]
) -> List[ProofGoal]:
    """Find unambiguous consolidated properties certifying a vanished WP goal."""
    property_basis = goal.normalized_property_text.strip().lower()
    program_basis = normalize_identifier(
        anchor_core(goal.original_program_anchor or goal.program_anchor)
    )
    termination_role = _termination_role(goal)
    has_specific_basis = bool(property_basis or program_basis or goal.callee)
    if not has_specific_basis and not termination_role:
        # Do not use a merely unique generic Report status as proof of a vanished
        # elementary goal. Generated function-termination goals are the supported
        # anchor-free case because their role is explicit in the WP identifier.
        return []

    candidates = [
        prop
        for prop in report_properties
        if not prop.smoke
        and prop.is_valid
        and normalize_identifier(prop.function) == normalize_identifier(goal.function)
        and normalize_identifier(prop.kind) == normalize_identifier(goal.kind)
    ]
    if goal.callee:
        candidates = [
            prop
            for prop in candidates
            if normalize_identifier(prop.callee) == normalize_identifier(goal.callee)
        ]

    if termination_role:
        candidates = [
            prop for prop in candidates if _termination_role(prop) == termination_role
        ]

    if property_basis:
        candidates = [
            prop
            for prop in candidates
            if prop.normalized_property_text.strip().lower() == property_basis
        ]

    if program_basis:
        anchored = [
            prop
            for prop in candidates
            if normalize_identifier(
                anchor_core(prop.original_program_anchor or prop.program_anchor)
            )
            == program_basis
        ]
        if anchored:
            candidates = anchored

    # Generated termination/exit properties often have neither source text nor
    # anchors. In that case, uniqueness by function and kind is required.
    descriptors = {prop.semantic_descriptor() for prop in candidates}
    return candidates if len(descriptors) == 1 else []


def _resolve_disappeared_with_report(
    before_goals: Sequence[ProofGoal],
    unmatched_before: Sequence[int],
    after_report_properties: Sequence[ProofGoal],
    property_accounting_complete: bool,
) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]], List[int]]:
    if not property_accounting_complete:
        return [], [], list(unmatched_before)

    solved: List[Dict[str, Any]] = []
    unchanged_valid: List[Dict[str, Any]] = []
    unresolved: List[int] = []
    for index in unmatched_before:
        old = before_goals[index]
        if old.smoke:
            unresolved.append(index)
            continue
        candidates = _report_property_candidates(old, after_report_properties)
        if not candidates:
            unresolved.append(index)
            continue
        # Multiple elementary split goals may legitimately be certified by the
        # same consolidated property. Keep the concrete property as evidence.
        evidence = candidates[0]
        entry = {
            "before": _goal_ref(old),
            "after_report_property": _goal_ref(evidence),
            "matched_by": "candidate_report_property",
        }
        if old.is_open:
            solved.append(entry)
        elif old.is_valid:
            unchanged_valid.append(entry)
        else:
            unresolved.append(index)
    return solved, unchanged_valid, unresolved


def _empty_diff(reasons: List[str]) -> Dict[str, Any]:
    return {
        "comparable": False,
        "comparison_eligible": False,
        "impact_eligible": False,
        "candidate_acceptable": False,
        "baseline_certification_eligible": False,
        "candidate_certification_eligible": False,
        "reasons": reasons,
        "num_solved": 0,
        "num_report_backed_solved": 0,
        "num_new": 0,
        "num_still_open": 0,
        "num_regressed": 0,
        "num_disappeared_open": 0,
        "num_disappeared_valid": 0,
        "num_new_smoke_regressions": 0,
        "fatal_regression": True,
        "matching_quality": {},
        "signature_collisions": {},
        "solved": [],
        "report_backed_solved": [],
        "new": [],
        "still_open": [],
        "regressed": [],
        "disappeared_open": [],
        "disappeared_valid": [],
        "unmatched_after_valid": [],
    }


def diff_obligation_reports(before_report: Any, after_report: Any) -> Dict[str, Any]:
    """Compare two reports without treating missing goals as proof progress."""
    before = report_from_any(before_report)
    after = report_from_any(after_report)

    reasons: List[str] = []
    if before.run_status != RunStatus.COMPLETED.value:
        reasons.append(f"baseline run_status={before.run_status}")
    if after.run_status != RunStatus.COMPLETED.value:
        reasons.append(f"candidate run_status={after.run_status}")
    if not before.goals:
        reasons.append("baseline contains no authoritative goals")
    if not after.goals:
        reasons.append("candidate contains no authoritative goals")
    if before.config_fingerprint != after.config_fingerprint:
        reasons.append("verification configurations differ")
    if not before.comparison_eligible:
        reasons.append("baseline report is not comparison_eligible")
    if not after.comparison_eligible:
        reasons.append("candidate report is not comparison_eligible")
    if before.goal_source != after.goal_source:
        reasons.append(f"goal sources differ: {before.goal_source} vs {after.goal_source}")
    if reasons:
        return _empty_diff(reasons)

    matches, unmatched_before, unmatched_after, collisions = _match_goals(
        before.goals, after.goals
    )
    solved: List[Dict[str, Any]] = []
    still_open: List[Dict[str, Any]] = []
    regressed: List[Dict[str, Any]] = []
    unchanged_valid: List[Dict[str, Any]] = []
    smoke_regressions: List[Dict[str, Any]] = []
    matching_quality: Counter[str] = Counter()

    for before_index, after_index, quality in matches:
        matching_quality[quality] += 1
        old = before.goals[before_index]
        new = after.goals[after_index]
        entry = {"before": _goal_ref(old), "after": _goal_ref(new), "matched_by": quality}
        if old.smoke or new.smoke:
            if (not old.smoke_failed) and new.smoke_failed:
                smoke_regressions.append(entry)
            continue
        if old.is_open and new.is_valid:
            solved.append(entry)
        elif old.is_open and new.is_open:
            still_open.append(entry)
        elif old.is_valid and new.is_open:
            regressed.append(entry)
        elif old.is_valid and new.is_valid:
            unchanged_valid.append(entry)

    report_backed_solved, report_backed_unchanged, unmatched_before = (
        _resolve_disappeared_with_report(
            before.goals,
            unmatched_before,
            after.report_properties,
            bool(after.accounting.get("property_accounting_complete", False)),
        )
    )
    solved.extend(report_backed_solved)
    unchanged_valid.extend(report_backed_unchanged)
    if report_backed_solved:
        matching_quality["candidate_report_property"] += len(report_backed_solved)
    if report_backed_unchanged:
        matching_quality["candidate_report_property"] += len(report_backed_unchanged)

    disappeared_open = [
        _goal_ref(before.goals[index])
        for index in unmatched_before
        if before.goals[index].is_open
    ]
    disappeared_valid = [
        _goal_ref(before.goals[index])
        for index in unmatched_before
        if before.goals[index].is_valid
    ]
    new_open = [
        _goal_ref(after.goals[index])
        for index in unmatched_after
        if after.goals[index].is_open
    ]
    unmatched_after_valid = [
        _goal_ref(after.goals[index])
        for index in unmatched_after
        if after.goals[index].is_valid
    ]
    unmatched_after_smoke_failures = [
        _goal_ref(after.goals[index])
        for index in unmatched_after
        if after.goals[index].smoke_failed
    ]
    smoke_regression_count = len(smoke_regressions) + len(unmatched_after_smoke_failures)

    fatal_regression = bool(
        regressed
        or new_open
        or smoke_regression_count
        or disappeared_valid
        or disappeared_open
    )
    candidate_acceptable = bool(
        not fatal_regression and after.certification_eligible
    )
    return {
        "comparable": True,
        "comparison_eligible": True,
        # Backward-compatible name: for a diff this means candidate acceptance,
        # not single-report comparison eligibility.
        "impact_eligible": candidate_acceptable,
        "candidate_acceptable": candidate_acceptable,
        "baseline_certification_eligible": before.certification_eligible,
        "candidate_certification_eligible": after.certification_eligible,
        "reasons": [],
        "num_solved": len(solved),
        "num_report_backed_solved": len(report_backed_solved),
        "num_new": len(new_open),
        "num_still_open": len(still_open),
        "num_regressed": len(regressed),
        "num_disappeared_open": len(disappeared_open),
        "num_disappeared_valid": len(disappeared_valid),
        "num_new_smoke_regressions": smoke_regression_count,
        "fatal_regression": fatal_regression,
        "matching_quality": dict(matching_quality),
        "signature_collisions": collisions,
        "solved": solved,
        "report_backed_solved": report_backed_solved,
        "new": new_open,
        "still_open": still_open,
        "regressed": regressed,
        "smoke_regressions": smoke_regressions + unmatched_after_smoke_failures,
        "disappeared_open": disappeared_open,
        "disappeared_valid": disappeared_valid,
        "unchanged_valid": unchanged_valid,
        "unmatched_after_valid": unmatched_after_valid,
    }


def main() -> None:
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description="Compare two authoritative Stage-A reports.")
    parser.add_argument("--before", required=True)
    parser.add_argument("--after", required=True)
    parser.add_argument("--out")
    args = parser.parse_args()
    before = json.loads(Path(args.before).read_text(encoding="utf-8"))
    after = json.loads(Path(args.after).read_text(encoding="utf-8"))
    result = diff_obligation_reports(before, after)
    text = json.dumps(result, ensure_ascii=False, indent=2)
    if args.out:
        output = Path(args.out)
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(text, encoding="utf-8")
        print(f"Diff report: {output}")
    print(
        f"comparable={result['comparable']} solved={result['num_solved']} "
        f"new={result['num_new']} regressed={result['num_regressed']} "
        f"fatal_regression={result['fatal_regression']}"
    )
    if not args.out:
        print(text)


if __name__ == "__main__":
    main()

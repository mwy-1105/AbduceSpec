"""Classification of the Stage-A proof-demand channel.

This module intentionally separates *proof-goal availability* from source/report
identity.  A clean empty WP goal set is authoritative information, not a failed
Stage-A report.  Conversely, a partial or inconsistent goal inventory must never
be promoted into proof-demand evidence; downstream stages may still use
source-derived Stage-B semantics under their continuation gates.
"""
from __future__ import annotations

from typing import Any, Dict, Mapping


AUTHORITATIVE_GOAL_SET = "AUTHORITATIVE_GOAL_SET"
AUTHORITATIVE_EMPTY_GOAL_SET = "AUTHORITATIVE_EMPTY_GOAL_SET"
UNAVAILABLE_OR_INCONSISTENT = "UNAVAILABLE_OR_INCONSISTENT"
NOT_PROVIDED = "NOT_PROVIDED"

_COUNT_FIELDS = (
    "num_expected_wp_goals",
    "num_expected_wp_json_goals",
    "num_scheduled_wp_goals",
    "num_raw_wp_goals",
    "num_parsed_wp_goals",
    "num_skipped_wp_goals",
)


def _known_nonnegative_int(value: object) -> int | None:
    if value is None or isinstance(value, bool):
        return None
    try:
        parsed = int(value)
    except (TypeError, ValueError):
        return None
    return parsed if parsed >= 0 else None


def classify_stage_a_goal_channel(report: Mapping[str, Any] | None) -> Dict[str, Any]:
    """Classify whether Stage A supplies an authoritative proof-goal inventory.

    Soundness rules:
    - ``COMPLETED`` with complete goal/impact accounting is authoritative.
    - ``NO_GOALS`` is authoritative only when the goal inventory is empty and
      every available goal count is zero.
    - Any other/inconsistent state is unavailable for proof-demand extraction.
      It may still coexist with a source-semantic-only continuation path.
    """
    if not isinstance(report, Mapping) or not report:
        return {
            "mode": NOT_PROVIDED,
            "available": False,
            "empty": True,
            "authoritative": False,
            "reason": "NO_STAGE_A_REPORT",
            "known_goal_counts": {},
        }

    status = str(report.get("run_status", ""))
    metadata = report.get("metadata", {})
    metadata = metadata if isinstance(metadata, Mapping) else {}
    acquisition = metadata.get("acquisition", {})
    acquisition = acquisition if isinstance(acquisition, Mapping) else {}
    scope = acquisition.get("scope", {})
    scope = scope if isinstance(scope, Mapping) else {}
    # StageA.4.4 supports optional function/property-scoped certification.  Such
    # reports are authoritative for that certification scope, but they are not a
    # complete translation-unit proof-demand inventory and must never be fed to
    # Stage B/C as if they were the ordinary Stage-A report.
    if scope and scope.get("full_translation_unit_coverage") is False:
        return {
            "mode": UNAVAILABLE_OR_INCONSISTENT,
            "available": False,
            "empty": not bool(report.get("goals", [])),
            "authoritative": False,
            "reason": "FOCUSED_CERTIFICATION_REPORT_NOT_FULL_PROOF_DEMAND_INVENTORY",
            "known_goal_counts": {},
        }
    goals_raw = report.get("goals", [])
    goals = list(goals_raw) if isinstance(goals_raw, list) else []
    accounting = report.get("accounting", {})
    accounting = accounting if isinstance(accounting, Mapping) else {}

    goal_accounting_complete = bool(accounting.get("goal_accounting_complete", False))
    impact_accounting_complete = bool(accounting.get("impact_accounting_complete", False))
    function_partition_complete = bool(accounting.get("function_partition_complete", False))
    global_partition_complete = bool(accounting.get("global_lemma_partition_complete", False))

    known_counts: Dict[str, int] = {}
    for field in _COUNT_FIELDS:
        parsed = _known_nonnegative_int(accounting.get(field))
        if parsed is not None:
            known_counts[field] = parsed

    zero_known_counts = all(value == 0 for value in known_counts.values())
    empty_inventory = not goals and zero_known_counts
    accounting_authoritative = (
        goal_accounting_complete
        and impact_accounting_complete
        and function_partition_complete
        and global_partition_complete
    )

    if status in {"COMPLETED", "NO_GOALS"} and accounting_authoritative:
        if empty_inventory:
            return {
                "mode": AUTHORITATIVE_EMPTY_GOAL_SET,
                "available": True,
                "empty": True,
                "authoritative": True,
                "reason": "COMPLETE_ZERO_GOAL_INVENTORY",
                "known_goal_counts": known_counts,
            }
        if status == "COMPLETED":
            return {
                "mode": AUTHORITATIVE_GOAL_SET,
                "available": True,
                "empty": False,
                "authoritative": True,
                "reason": "COMPLETE_NONEMPTY_GOAL_INVENTORY",
                "known_goal_counts": known_counts,
            }

    reasons = []
    if status not in {"COMPLETED", "NO_GOALS"}:
        reasons.append(f"RUN_STATUS:{status or 'MISSING'}")
    if not accounting_authoritative:
        reasons.append("GOAL_OR_PARTITION_ACCOUNTING_INCOMPLETE")
    if status == "NO_GOALS" and not empty_inventory:
        reasons.append("NO_GOALS_WITH_NONEMPTY_INVENTORY")
    if not isinstance(goals_raw, list):
        reasons.append("GOALS_NOT_A_LIST")
    return {
        "mode": UNAVAILABLE_OR_INCONSISTENT,
        "available": False,
        "empty": not goals,
        "authoritative": False,
        "reason": ",".join(reasons) or "INCONSISTENT_GOAL_INVENTORY",
        "known_goal_counts": known_counts,
    }


def proof_demand_channel_available(
    stage_a: Mapping[str, Any],
    stage_b: Mapping[str, Any],
) -> bool:
    """True only when Stage-A goals and Stage-B goal bindings are safe to use."""
    channel = classify_stage_a_goal_channel(stage_a)
    bsummary = stage_b.get("summary", {}) if isinstance(stage_b, Mapping) else {}
    return bool(
        channel.get("available")
        and bsummary.get("goal_link_eligible", False)
        and bsummary.get("bundle_structurally_complete", False)
    )

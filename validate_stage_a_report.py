"""Validate Stage A.4.3 report identity, accounting and certification status."""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
from typing import Any, Dict, List, Mapping, Set

from obligations import GoalVerdict, RunStatus, report_from_any
from stage_a_build import (
    IMPLEMENTATION_REVISION,
    PIPELINE_ID,
    SCHEMA_VERSION,
    VALIDATION_SCHEMA_VERSION,
)


def validate_report(payload: Mapping[str, Any]) -> Dict[str, Any]:
    report = report_from_any(payload)
    comparison_checks: List[Dict[str, Any]] = []
    certification_checks: List[Dict[str, Any]] = []

    def add(target: List[Dict[str, Any]], name: str, passed: bool, detail: Any) -> None:
        target.append({"name": name, "passed": bool(passed), "detail": detail})

    implementation = dict(report.metadata.get("implementation") or {})
    add(comparison_checks, "schema_is_current", report.schema_version == SCHEMA_VERSION, {
        "actual": report.schema_version, "expected": SCHEMA_VERSION,
    })
    add(comparison_checks, "implementation_revision_is_current", implementation.get("revision") == IMPLEMENTATION_REVISION, implementation)
    add(comparison_checks, "pipeline_id_is_current", implementation.get("pipeline_id") == PIPELINE_ID, implementation)
    add(comparison_checks, "runtime_paths_recorded", all(implementation.get(key) for key in (
        "entrypoint_path", "verifier_path", "framac_report_path", "obligations_path", "settings_path",
    )), implementation)

    add(comparison_checks, "run_completed", report.run_status == RunStatus.COMPLETED.value, report.run_status)
    add(comparison_checks, "wp_json_used", report.json_report_used, report.goal_source)
    wp_json = dict(report.metadata.get("wp_json") or {})
    add(comparison_checks, "wp_json_parse_success", wp_json.get("parse_status") == "SUCCESS", wp_json)
    compatibility_mode = wp_json.get("compatibility_mode")
    add(comparison_checks, "wp_json_compatibility_is_scoped", compatibility_mode in {None, "OCAML_TRAILING_DECIMAL_POINT"}, {
        "compatibility_mode": compatibility_mode,
        "numeric_literals_repaired": wp_json.get("numeric_literals_repaired", 0),
        "encoding": wp_json.get("encoding"),
    })
    add(comparison_checks, "wp_json_goal_count_matches_expected", report.accounting.get("wp_goal_count_matches_stdout") is not False, report.accounting)
    add(comparison_checks, "goal_accounting_complete", bool(report.accounting.get("goal_accounting_complete")), report.accounting)
    add(comparison_checks, "property_accounting_recorded", "property_accounting_complete" in report.accounting, report.accounting)
    add(comparison_checks, "smoke_assessment_complete", bool(report.accounting.get("smoke_assessment_complete")), report.accounting)
    expected_count = report.accounting.get("num_expected_wp_goals")
    authoritative_accounting = bool(report.goals) or expected_count == 0
    add(comparison_checks, "authoritative_goal_accounting_present", authoritative_accounting, {
        "num_goals": len(report.goals), "num_expected_wp_goals": expected_count,
    })

    acquisition = dict(report.metadata.get("acquisition") or {})
    add(comparison_checks, "single_fast_acquisition_mode", acquisition.get("mode") == "FAST_FUNCTION_PARTITIONED", acquisition.get("mode"))
    add(comparison_checks, "fast_all_leaf_shards_complete", bool(acquisition.get("all_leaf_shards_complete")), acquisition)
    add(comparison_checks, "fast_function_coverage_exact", bool(acquisition.get("function_coverage_exact")), acquisition)
    add(comparison_checks, "fast_global_lemma_shard_complete", bool(acquisition.get("global_lemma_shard_complete")), acquisition)

    performance = dict(report.metadata.get("performance") or {})
    required_performance = {
        "total_seconds", "proof_wall_seconds", "subprocess_sum_seconds",
        "source_scan_seconds", "merge_seconds", "shard_attempts",
        "parallel_jobs", "driver_verification_seconds",
    }
    add(comparison_checks, "performance_statistics_present", required_performance.issubset(performance), {
        "missing": sorted(required_performance - set(performance)),
        "performance": performance,
    })

    heavy_manifests = list(acquisition.get("heavy_property_manifests") or [])
    heavy_coverage = dict(acquisition.get("heavy_property_coverage") or {})
    if heavy_manifests:
        add(
            comparison_checks,
            "heavy_property_manifests_complete",
            bool(acquisition.get("heavy_manifest_all_complete"))
            and all(bool(item.get("manifest_complete")) for item in heavy_manifests),
            heavy_manifests,
        )
        add(
            comparison_checks,
            "heavy_property_coverage_exact",
            bool(heavy_coverage) and all(bool(item.get("exact")) for item in heavy_coverage.values()),
            heavy_coverage,
        )

    smoke_inconsistencies = [
        goal.goal_id for goal in report.goals
        if goal.smoke and ((goal.passed and goal.verdict != GoalVerdict.VALID.value)
                           or ((not goal.passed) and goal.verdict == GoalVerdict.VALID.value))
    ]
    add(comparison_checks, "smoke_verdicts_are_canonical", not smoke_inconsistencies, smoke_inconsistencies)

    malformed_callees = [
        {"goal_id": goal.goal_id, "callee": goal.callee}
        for goal in report.goals
        if goal.callee and (
            re.fullmatch(r"s\d+", goal.callee, re.IGNORECASE)
            or re.search(r"_(?:requires|ensures|assigns)(?:_\d+)?$", goal.callee, re.IGNORECASE)
        )
    ]
    add(comparison_checks, "no_synthetic_or_clause_suffix_callees", not malformed_callees, malformed_callees)

    non_call_callees = []
    for goal in report.goals:
        identity = " ".join([goal.goal_id, goal.property_id, goal.description]).lower()
        call_related = bool(
            goal.kind == "CALL_PRECONDITION"
            or (goal.smoke and ("dead_call" in identity or "at call" in identity))
        )
        if goal.callee and not call_related:
            non_call_callees.append({
                "goal_id": goal.goal_id, "kind": goal.kind, "callee": goal.callee,
            })
    add(comparison_checks, "callee_only_on_call_related_goals", not non_call_callees, non_call_callees)

    descriptors: Dict[str, Set[str]] = defaultdict(set)
    for goal in report.goals:
        descriptors[goal.semantic_signature].add(goal.semantic_descriptor())
    collisions = {
        signature: sorted(values)
        for signature, values in descriptors.items()
        if signature and len(values) > 1
    }
    add(comparison_checks, "no_semantic_signature_collisions", not collisions, collisions)
    add(comparison_checks, "comparison_eligible", report.comparison_eligible, report.summary())

    smoke_failures = [goal.to_dict() for goal in report.goals if goal.smoke_failed]
    soundness = dict(report.metadata.get("soundness") or {})
    blocking = list(soundness.get("blocking_hazards") or [])
    add(certification_checks, "comparison_eligible", report.comparison_eligible, report.summary())
    add(certification_checks, "no_smoke_failures", not smoke_failures, smoke_failures)
    add(certification_checks, "no_blocking_soundness_hazards", not blocking, blocking)
    smoke_profile = dict(report.metadata.get("smoke_profile") or {})
    add(
        certification_checks,
        "full_smoke_profile_for_certification",
        bool(smoke_profile.get("certification_complete", True)),
        smoke_profile,
    )
    add(certification_checks, "certification_eligible", report.certification_eligible, report.summary())

    comparison_passed = all(item["passed"] for item in comparison_checks)
    certification_passed = all(item["passed"] for item in certification_checks)
    return {
        "schema_version": VALIDATION_SCHEMA_VERSION,
        "valid_for_impact_comparison": comparison_passed,
        "valid_for_certification": certification_passed,
        "comparison_checks": comparison_checks,
        "certification_checks": certification_checks,
        "checks": comparison_checks,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Validate an AbduceSpec Stage A.4.3 report.")
    parser.add_argument("--report", required=True)
    parser.add_argument("--out")
    parser.add_argument(
        "--require-certification",
        action="store_true",
        help="Exit non-zero unless the report is also certification eligible.",
    )
    args = parser.parse_args()
    payload = json.loads(Path(args.report).read_text(encoding="utf-8"))
    result = validate_report(payload)
    text = json.dumps(result, ensure_ascii=False, indent=2)
    if args.out:
        output = Path(args.out)
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(text, encoding="utf-8")
        print(f"Validation report: {output}")
    print(f"valid_for_impact_comparison={result['valid_for_impact_comparison']}")
    print(f"valid_for_certification={result['valid_for_certification']}")
    for check in result["comparison_checks"]:
        print(f"  [{'PASS' if check['passed'] else 'FAIL'}] comparison:{check['name']}")
    for check in result["certification_checks"]:
        print(f"  [{'PASS' if check['passed'] else 'FAIL'}] certification:{check['name']}")
    if not args.out:
        print(text)
    if not result["valid_for_impact_comparison"]:
        raise SystemExit(2)
    if args.require_certification and not result["valid_for_certification"]:
        raise SystemExit(3)


if __name__ == "__main__":
    main()

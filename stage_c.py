"""AbduceSpec Stage C: backward proof-demand extraction and interface cuts.

Stage C consumes frozen Stage A.4.3 and Stage B.3 JSON reports.  It performs no
Frama-C run, no mutation, no LLM call, and no candidate generation.  Its output
is a typed, provenance-preserving proof-demand IR for the next synthesis stage.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time
from typing import Any, Dict, Mapping, Optional, Sequence, Tuple

from proof_demand import ProofDemandExtractor
from stage_c_build import (
    IMPLEMENTATION_REVISION,
    PIPELINE_ID,
    SCHEMA_VERSION,
    SUPPORTED_STAGE_A_SCHEMAS,
    SUPPORTED_STAGE_B_PIPELINES,
    SUPPORTED_STAGE_B_SCHEMAS,
)
from stage_c_schema import StageCMode, StageCStatus
from stage_a_goal_channel import classify_stage_a_goal_channel


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _load_json(path: str) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    resolved = Path(path).resolve()
    raw = resolved.read_bytes()
    value = json.loads(raw.decode("utf-8"))
    if not isinstance(value, dict):
        raise ValueError(f"{resolved} must contain a JSON object")
    return value, {"path": str(resolved), "sha256": _sha256_bytes(raw), "size_bytes": len(raw)}


def _validate_pair(stage_a: Mapping[str, Any], stage_b: Mapping[str, Any], *, label: str) -> Dict[str, Any]:
    """Separate source/provenance continuation from proof-demand availability.

    A Stage-A verifier failure or unavailable goal inventory is not source
    semantics.  When source/module/hash identity and Stage-B continuation remain
    safe, Stage C may continue in SOURCE_SEMANTIC_ONLY mode with zero trusted
    proof demands.  No partial/unreliable Stage-A goal is consumed.
    """
    bsummary = stage_b.get("summary", {})
    strict_b = bool(bsummary.get("stage_b_eligible", False))
    generation_b = bool(bsummary.get("stage_b_generation_eligible", strict_b))
    continuation_b = bool(bsummary.get("stage_b_continuation_eligible", generation_b))
    generation_coverage = float(
        bsummary.get("generation_bundle_coverage", bsummary.get("semantic_bundle_coverage", 0.0)) or 0.0
    )
    stage_b_status = str(stage_b.get("run_status", ""))
    stage_a_status = str(stage_a.get("run_status", ""))
    functions = int(stage_b.get("program_index", {}).get("counts", {}).get("functions", 0) or 0)
    goal_channel = classify_stage_a_goal_channel(stage_a)
    proof_demand_channel_available = bool(
        goal_channel.get("available", False)
        and bsummary.get("goal_link_eligible", False)
        and bsummary.get("bundle_structurally_complete", False)
    )

    hard_checks: Dict[str, bool] = {
        "stage_a_schema_supported": stage_a.get("schema_version") in SUPPORTED_STAGE_A_SCHEMAS,
        "stage_b_schema_supported": stage_b.get("schema_version") in SUPPORTED_STAGE_B_SCHEMAS,
        "stage_b_pipeline_supported": stage_b.get("implementation", {}).get("pipeline_id") in SUPPORTED_STAGE_B_PIPELINES,
        "stage_a_report_materialized": bool(stage_a_status),
        "stage_b_report_materialized": stage_b_status in {"COMPLETED", "PARTIAL"},
        "module_matches": str(stage_a.get("module_name", "")) == str(stage_b.get("module_name", "")),
        "source_hash_matches": bool(stage_a.get("source_sha256")) and str(stage_a.get("source_sha256", "")) == str(stage_b.get("source_sha256", "")),
        "stage_b_bound_to_stage_a_hash": bool(stage_b.get("stage_a_input", {}).get("source_hash_matches")),
        "stage_b_program_index_present": functions > 0,
        "stage_b_continuation_eligible": continuation_b,
    }
    quality_checks: Dict[str, bool] = {
        "stage_a_proof_demand_channel_available": proof_demand_channel_available,
        "stage_a_proof_target_state_acceptable": bool(
            stage_a.get("impact_eligible", False)
            or (
                goal_channel.get("available", False)
                and goal_channel.get("empty", False)
            )
        ),
        "stage_b_generation_eligible": generation_b,
        "stage_b_source_semantics_preserved": bool(
            stage_b.get("source_preservation", {}).get(
                "preserved", bsummary.get("source_semantics_preserved", False)
            )
        ),
        "open_goal_link_coverage_complete": float(bsummary.get("open_goal_link_coverage", 0.0) or 0.0) == 1.0,
        "generation_bundle_coverage_complete": generation_coverage == 1.0,
    }
    return {
        "label": label,
        "checks": hard_checks,
        "quality_checks": quality_checks,
        "passed": all(hard_checks.values()),
        "quality_passed": all(quality_checks.values()),
        "proof_demand_channel_available": proof_demand_channel_available,
        "proof_demand_channel_mode": (
            str(goal_channel.get("mode", ""))
            if proof_demand_channel_available
            else "SOURCE_SEMANTIC_ONLY"
        ),
        "stage_a_goal_channel": goal_channel,
        "certification_grade": bool(stage_a.get("certification_eligible", False)) and strict_b and proof_demand_channel_available,
        "comparison_grade": bool(stage_a.get("comparison_eligible", False)) and continuation_b and proof_demand_channel_available,
        "stage_b_certification_eligible": strict_b,
        "stage_b_generation_eligible": generation_b,
        "stage_b_continuation_eligible": continuation_b,
    }


def _empty_proof_demand_extraction() -> Dict[str, Any]:
    """A schema-complete zero-demand result for source-semantic-only continuation."""
    return {
        "demands": [],
        "demand_families": [],
        "positive_examples": [],
        "hard_constraints": [],
        "diagnostics": [],
        "target_accounting": {
            "num_selected_targets": 0,
            "num_demands": 0,
            "num_generation_targets": 0,
            "num_deferred_non_generation_targets": 0,
            "num_synthesis_eligible_demands": 0,
            "num_blocked_generation_targets": 0,
            "num_hard_constraints": 0,
            "num_positive_examples": 0,
            "num_demand_families": 0,
            "num_unresolved_accounting_demands": 0,
            "accounting_complete": True,
            "target_category_counts": {},
            "demand_class_counts": {},
            "demand_coverage": 1.0,
            "interface_localization_coverage": 1.0,
            "interface_predicate_projection_coverage": 1.0,
            "num_interface_projection_failures": 0,
            "num_incomplete_termination_models": 0,
            "num_literal_lexing_anomalies": 0,
            "num_instance_observation_demands": 0,
            "num_generalization_required_demands": 0,
            "num_universal_ready_demands": 0,
            "num_observation_context_failures": 0,
            "all_generation_targets_synthesis_eligible": True,
        },
    }

def run_stage_c(
    *,
    baseline_stage_a_path: str,
    baseline_stage_b_path: str,
    module_name: str = "",
    candidate_stage_a_path: str = "",
    candidate_stage_b_path: str = "",
    diff_report_path: str = "",
    mode: str = "AUTO",
) -> Dict[str, Any]:
    started = time.monotonic()
    diagnostics = []
    try:
        baseline_a, baseline_a_meta = _load_json(baseline_stage_a_path)
        baseline_b, baseline_b_meta = _load_json(baseline_stage_b_path)
        candidate_a: Dict[str, Any] = {}
        candidate_b: Dict[str, Any] = {}
        diff: Dict[str, Any] = {}
        candidate_a_meta: Dict[str, Any] = {}
        candidate_b_meta: Dict[str, Any] = {}
        diff_meta: Dict[str, Any] = {}
        has_differential = bool(candidate_stage_a_path or candidate_stage_b_path or diff_report_path)
        if has_differential:
            if not (candidate_stage_a_path and candidate_stage_b_path and diff_report_path):
                raise ValueError("differential mode requires candidate Stage A, candidate Stage B, and diff report together")
            candidate_a, candidate_a_meta = _load_json(candidate_stage_a_path)
            candidate_b, candidate_b_meta = _load_json(candidate_stage_b_path)
            diff, diff_meta = _load_json(diff_report_path)
        resolved_mode = mode.upper()
        if resolved_mode == "AUTO":
            resolved_mode = StageCMode.DIFFERENTIAL_REPAIR.value if has_differential else StageCMode.ORIGINAL_ONLY.value
        if resolved_mode not in {item.value for item in StageCMode}:
            raise ValueError(f"unsupported Stage C mode: {mode}")
        if resolved_mode == StageCMode.DIFFERENTIAL_REPAIR.value and not has_differential:
            raise ValueError("DIFFERENTIAL_REPAIR mode requires candidate reports and a diff report")

        baseline_validation = _validate_pair(baseline_a, baseline_b, label="BASELINE")
        candidate_validation: Dict[str, Any] = {}
        diff_validation: Dict[str, Any] = {}
        if resolved_mode == StageCMode.DIFFERENTIAL_REPAIR.value:
            candidate_validation = _validate_pair(candidate_a, candidate_b, label="CANDIDATE")
            diff_checks = {
                "comparable": bool(diff.get("comparable", False)),
                "comparison_eligible": bool(diff.get("comparison_eligible", False)),
            }
            diff_validation = {"checks": diff_checks, "passed": all(diff_checks.values())}
        validations = [baseline_validation]
        if candidate_validation:
            validations.append(candidate_validation)
        input_passed = all(item.get("passed") for item in validations) and (not diff_validation or diff_validation.get("passed"))
        input_quality_passed = all(item.get("quality_passed", False) for item in validations)
        if diff_validation:
            input_quality_passed = input_quality_passed and bool(diff_validation.get("passed", False))
        resolved_module = module_name or str(baseline_a.get("module_name", ""))
        module_check = resolved_module == str(baseline_a.get("module_name", ""))
        if candidate_a:
            module_check = module_check and resolved_module == str(candidate_a.get("module_name", ""))
        if not module_check:
            input_passed = False
            diagnostics.append({"category": "MODULE_MISMATCH", "severity": "error", "message": "CLI module does not match input reports"})

        input_validation = {
            "baseline": baseline_validation,
            "candidate": candidate_validation,
            "diff": diff_validation,
            "module_matches": module_check,
            "passed": input_passed,
            "quality_passed": input_quality_passed,
            "policy": "HARD_PROVENANCE_GATES_SOFT_QUALITY_DEGRADATION_V1",
        }
        inputs = {
            "baseline_stage_a": {**baseline_a_meta, "schema_version": baseline_a.get("schema_version", ""), "source_sha256": baseline_a.get("source_sha256", "")},
            "baseline_stage_b": {**baseline_b_meta, "schema_version": baseline_b.get("schema_version", ""), "source_sha256": baseline_b.get("source_sha256", "")},
            "candidate_stage_a": ({**candidate_a_meta, "schema_version": candidate_a.get("schema_version", ""), "source_sha256": candidate_a.get("source_sha256", "")} if candidate_a else {}),
            "candidate_stage_b": ({**candidate_b_meta, "schema_version": candidate_b.get("schema_version", ""), "source_sha256": candidate_b.get("source_sha256", "")} if candidate_b else {}),
            "diff_report": diff_meta,
        }
        if not input_passed:
            return {
                "schema_version": SCHEMA_VERSION,
                "implementation": {"revision": IMPLEMENTATION_REVISION, "pipeline_id": PIPELINE_ID, "stage_c_path": str(Path(__file__).resolve())},
                "module_name": resolved_module,
                "mode": resolved_mode,
                "run_status": StageCStatus.INPUT_ERROR.value,
                "inputs": inputs,
                "input_validation": input_validation,
                "demands": [],
                "demand_families": [],
                "positive_examples": [],
                "hard_constraints": [],
                "diagnostics": diagnostics,
                "summary": {"stage_c_eligible": False, "reason": "INPUT_VALIDATION_FAILED"},
                "duration_seconds": time.monotonic() - started,
            }

        proof_channels = [bool(baseline_validation.get("proof_demand_channel_available", False))]
        if candidate_validation:
            proof_channels.append(bool(candidate_validation.get("proof_demand_channel_available", False)))
        proof_demand_channel_available = all(proof_channels)
        authoritative_empty_channels = [
            bool(
                item.get("stage_a_goal_channel", {}).get("available", False)
                and item.get("stage_a_goal_channel", {}).get("empty", False)
            )
            for item in validations
        ]
        all_authoritative_empty = bool(authoritative_empty_channels) and all(authoritative_empty_channels)
        if proof_demand_channel_available and all_authoritative_empty:
            extracted = _empty_proof_demand_extraction()
            diagnostics.append({
                "category": "AUTHORITATIVE_EMPTY_PROOF_DEMAND_CHANNEL",
                "severity": "info",
                "message": (
                    "Stage A authoritatively reports zero WP goals. Stage C emits "
                    "zero proof demands; Stage D may still perform source-semantic "
                    "contract completion from Stage B."
                ),
            })
        elif proof_demand_channel_available:
            extracted = ProofDemandExtractor(
                baseline_a,
                baseline_b,
                candidate_stage_a=candidate_a,
                candidate_stage_b=candidate_b,
                diff_report=diff,
                mode=resolved_mode,
            ).extract()
        else:
            # Fail closed for proof goals, not for source semantics.  No goal from
            # an unavailable/ambiguous channel is consumed or converted into a
            # demand; Stage D may still synthesize source-derived completion slots.
            extracted = _empty_proof_demand_extraction()
            diagnostics.append({
                "category": "PROOF_DEMAND_CHANNEL_DEGRADED_TO_SOURCE_SEMANTICS",
                "severity": "warning",
                "message": (
                    "The Stage-A/B proof-demand channel is unavailable or not "
                    "structurally linkable. Stage C emits zero proof demands and "
                    "continues only for Stage-B source-semantic completion."
                ),
                "baseline_mode": baseline_validation.get("proof_demand_channel_mode", ""),
                "candidate_mode": candidate_validation.get("proof_demand_channel_mode", "") if candidate_validation else "",
            })
        diagnostics.extend(extracted.get("diagnostics", []))
        accounting = extracted.get("target_accounting", {})
        stage_c_eligible = (
            input_quality_passed
            and accounting.get("demand_coverage") == 1.0
            and accounting.get("interface_localization_coverage") == 1.0
            and accounting.get("interface_predicate_projection_coverage") == 1.0
            and int(accounting.get("num_interface_projection_failures", -1)) == 0
            and int(accounting.get("num_incomplete_termination_models", -1)) == 0
            and int(accounting.get("num_literal_lexing_anomalies", -1)) == 0
            and int(accounting.get("num_observation_context_failures", -1)) == 0
            and bool(accounting.get("all_generation_targets_synthesis_eligible", False))
            and bool(accounting.get("accounting_complete", False))
        )
        stage_c_continuation_eligible = bool(input_passed)
        certification_grade = baseline_validation.get("certification_grade", False)
        if candidate_validation:
            certification_grade = certification_grade and candidate_validation.get("certification_grade", False)
        comparison_grade = baseline_validation.get("comparison_grade", False)
        if candidate_validation:
            comparison_grade = comparison_grade and candidate_validation.get("comparison_grade", False)
        analysis_grade = (
            "CERTIFICATION_GRADE" if certification_grade and stage_c_eligible
            else "COMPARISON_GRADE" if comparison_grade
            else "SOURCE_SEMANTIC_GRADE" if stage_c_continuation_eligible and (
                not proof_demand_channel_available or all_authoritative_empty
            )
            else "DIAGNOSTIC_GRADE"
        )
        summary = {
            **accounting,
            "mode": resolved_mode,
            "analysis_grade": analysis_grade,
            "certification_route_available": bool(certification_grade and stage_c_eligible),
            "extraction_is_independent_of_certification_grade": True,
            "input_quality_passed": bool(input_quality_passed),
            "proof_demand_channel_available": bool(proof_demand_channel_available),
            "proof_demand_channel_mode": (
                baseline_validation.get("proof_demand_channel_mode", "")
                if proof_demand_channel_available else "SOURCE_SEMANTIC_ONLY"
            ),
            "source_semantic_completion_route_available": bool(stage_c_continuation_eligible),
            "stage_c_continuation_eligible": stage_c_continuation_eligible,
            "stage_c_generation_eligible": stage_c_continuation_eligible,
            "num_diagnostics": len(diagnostics),
            "stage_c_eligible": bool(stage_c_eligible),
        }
        return {
            "schema_version": SCHEMA_VERSION,
            "implementation": {"revision": IMPLEMENTATION_REVISION, "pipeline_id": PIPELINE_ID, "stage_c_path": str(Path(__file__).resolve())},
            "module_name": resolved_module,
            "mode": resolved_mode,
            "run_status": StageCStatus.COMPLETED.value,
            "inputs": inputs,
            "input_validation": input_validation,
            "demands": extracted.get("demands", []),
            "demand_families": extracted.get("demand_families", []),
            "positive_examples": extracted.get("positive_examples", []),
            "hard_constraints": extracted.get("hard_constraints", []),
            "diagnostics": diagnostics,
            "summary": summary,
            "duration_seconds": time.monotonic() - started,
        }
    except Exception as error:
        return {
            "schema_version": SCHEMA_VERSION,
            "implementation": {"revision": IMPLEMENTATION_REVISION, "pipeline_id": PIPELINE_ID, "stage_c_path": str(Path(__file__).resolve())},
            "module_name": module_name,
            "mode": mode,
            "run_status": StageCStatus.INTERNAL_ERROR.value,
            "inputs": {},
            "input_validation": {"passed": False},
            "demands": [],
            "demand_families": [],
            "positive_examples": [],
            "hard_constraints": [],
            "diagnostics": [{"category": "STAGE_C_EXCEPTION", "severity": "error", "message": f"{type(error).__name__}: {error}"}],
            "summary": {"stage_c_eligible": False, "reason": "INTERNAL_ERROR"},
            "duration_seconds": time.monotonic() - started,
        }


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="AbduceSpec Stage C proof-demand extraction")
    parser.add_argument("--stage-a-report", dest="baseline_stage_a", required=False)
    parser.add_argument("--stage-b-report", dest="baseline_stage_b", required=False)
    parser.add_argument("--candidate-stage-a-report", default="")
    parser.add_argument("--candidate-stage-b-report", default="")
    parser.add_argument("--diff-report", default="")
    parser.add_argument("--module", default="")
    parser.add_argument("--mode", choices=["AUTO", StageCMode.ORIGINAL_ONLY.value, StageCMode.DIFFERENTIAL_REPAIR.value], default="AUTO")
    parser.add_argument("--out", default="")
    parser.add_argument("--compact", action="store_true")
    parser.add_argument(
        "--strict-exit", action="store_true",
        help="exit 2 only when Stage C is not continuation-eligible; partial/blocked demands remain valid synthesis-pipeline output",
    )
    parser.add_argument(
        "--strict-certification-exit", action="store_true",
        help="exit 2 unless the strict stage_c_eligible certification/readiness gate is true",
    )
    parser.add_argument("--version", action="store_true")
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = _parser()
    args = parser.parse_args(argv)
    if args.version:
        print(f"revision={IMPLEMENTATION_REVISION}")
        print(f"schema_version={SCHEMA_VERSION}")
        print(f"pipeline_id={PIPELINE_ID}")
        print(f"stage_c_path={Path(__file__).resolve()}")
        return 0
    if not args.baseline_stage_a or not args.baseline_stage_b:
        parser.error("--stage-a-report and --stage-b-report are required unless --version is used")
    report = run_stage_c(
        baseline_stage_a_path=args.baseline_stage_a,
        baseline_stage_b_path=args.baseline_stage_b,
        module_name=args.module,
        candidate_stage_a_path=args.candidate_stage_a_report,
        candidate_stage_b_path=args.candidate_stage_b_report,
        diff_report_path=args.diff_report,
        mode=args.mode,
    )
    serialized = json.dumps(report, ensure_ascii=False, indent=None if args.compact else 2, separators=(",", ":") if args.compact else None)
    if args.out:
        output = Path(args.out).resolve()
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(serialized + "\n", encoding="utf-8")
    else:
        print(serialized)
    duration_seconds = float(report.get("duration_seconds", 0.0) or 0.0)
    print(f"Stage C runtime: total={duration_seconds:.2f}s", file=sys.stderr, flush=True)
    summary = report.get("summary", {})
    if args.strict_certification_exit and not summary.get("stage_c_eligible", False):
        return 2
    if args.strict_exit and not summary.get("stage_c_continuation_eligible", False):
        return 2
    return 0 if report.get("run_status") == StageCStatus.COMPLETED.value else 1


if __name__ == "__main__":
    raise SystemExit(main())

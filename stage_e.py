"""AbduceSpec StageE.12.14: utility-seeking certified repair + residual completion.

Stage E0 attributes exact selected-D WP failures and performs bounded,
proof-conditioned ENSURES repair.  Explicitly invalid clauses remain aggressive
correction targets; TIMEOUT/UNKNOWN parents may also be replaced by a certified
high-semantic-retention repair instead of being restricted to exact equivalence.
Stage E1/E2 then search residual proof-demand/source-evidence families and admit
WP-certified high-utility caller-visible ENSURES, including a bounded number of
strong-evidence proof consequences/canonical interface facets.

Stage D remains the broad synthesis stage.  Stage E still does not synthesize
new REQUIRES, ASSIGNS, loop invariants, loop assigns, or loop variants. Oracle,
mutation and Stage-D preview C are not synthesis inputs; Frama-C/WP remains the
final proof authority.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
import time
from typing import Any, Dict, Sequence

from stage_e_build import (
    IMPLEMENTATION_REVISION, PIPELINE_ID, SCHEMA_VERSION,
    DEFAULT_MAX_RESIDUAL_UNITS, DEFAULT_MAX_UNITS_PER_FUNCTION,
    DEFAULT_MAX_ALTERNATIVES_PER_ATOM, DEFAULT_MAX_SCAFFOLD_HINTS_PER_UNIT, DEFAULT_MAX_WP_TRIALS,
    DEFAULT_ABDUCTIVE_LLM_ENABLED, DEFAULT_ABDUCTIVE_API_FUNCTION, DEFAULT_ABDUCTIVE_TIMEOUT_SECONDS,
    DEFAULT_ABDUCTIVE_MAX_CALLS, DEFAULT_ABDUCTIVE_ROUNDS_PER_FUNCTION, DEFAULT_ABDUCTIVE_MAX_CANDIDATES_PER_CALL, DEFAULT_ABDUCTIVE_MAX_FUNCTIONS,
    DEFAULT_PRECISION_GUARD_ENABLED, DEFAULT_PRECISION_GUARD_LLM_ENABLED,
    DEFAULT_PRECISION_GUARD_MAX_LLM_CALLS, DEFAULT_PRECISION_GUARD_MAX_LLM_CANDIDATES_PER_CALL,
    DEFAULT_PRECISION_GUARD_MAX_AUDITED_CLAUSES, DEFAULT_PRECISION_GUARD_MAX_WP_TRIALS,
    DEFAULT_PRECISION_GUARD_RISK_THRESHOLD, DEFAULT_PRECISION_GUARD_BUDGET_SHARE,
    DEFAULT_PRECISION_GUARD_BUDGET_CEILING_SECONDS,
    DEFAULT_PRECISION_GUARD_THEORY_PRUNING, DEFAULT_PROTECT_RESIDUAL_PROOF_BUDGET,
    DEFAULT_MAX_CERTIFIED_VARIANTS_PER_ATOM,
    DEFAULT_DEMAND_FACET_ABDUCTION_ENABLED, DEFAULT_COALESCED_CERTIFICATION_ENABLED,
    DEFAULT_COALESCED_MAX_BATCH_SIZE, DEFAULT_COALESCED_MAX_PROBES,
    DEFAULT_SEMANTIC_DEPTH_EXPANSION_ENABLED, DEFAULT_MAX_SEMANTIC_DEPTH_UNITS,
    DEFAULT_MAX_SEMANTIC_DEPTH_UNITS_PER_FUNCTION, DEFAULT_PROOF_DIVERSIFIED_ABDUCTION_ENABLED,
    DEFAULT_FAILURE_REPAIR_ROUNDS_PER_CLAUSE, DEFAULT_FAILURE_REPAIR_MAX_TARGET_CLAUSES,
    DEFAULT_SEMANTIC_ROLE_DOMINANCE_PRUNING,
)
from stage_e_candidate_recovery import COMPONENT_REVISION as RECOVERY_COMPONENT_REVISION
from stage_e_abductive_synthesis import COMPONENT_REVISION as ABDUCTION_COMPONENT_REVISION
from stage_e_evidence_bridge import COMPONENT_REVISION as EVIDENCE_COMPONENT_REVISION
from stage_e_impact import COMPONENT_REVISION as IMPACT_COMPONENT_REVISION
from stage_e_proof_scaffold import COMPONENT_REVISION as SCAFFOLD_COMPONENT_REVISION
from stage_e_precision_guard import COMPONENT_REVISION as PRECISION_GUARD_COMPONENT_REVISION
from stage_e_reformulation import COMPONENT_REVISION as REFORMULATION_COMPONENT_REVISION
from stage_e_residual_completion import run_residual_completion, COMPONENT_REVISION as COMPLETION_COMPONENT_REVISION
from stage_e_residual_map import COMPONENT_REVISION as RESIDUAL_COMPONENT_REVISION
from stage_e_semantic_gap import COMPONENT_REVISION as SEMANTIC_GAP_COMPONENT_REVISION
from stage_e_semantic_equivalence import COMPONENT_REVISION as SEMANTIC_EQUIV_COMPONENT_REVISION
from stage_e_portfolio import COMPONENT_REVISION as PORTFOLIO_COMPONENT_REVISION
from stage_e_source_recovery import COMPONENT_REVISION as SOURCE_COMPONENT_REVISION
from stage_e_stage_d_replay import COMPONENT_REVISION as REPLAY_COMPONENT_REVISION
from stage_e_utils import COMPONENT_REVISION as UTILS_COMPONENT_REVISION, atomic_write_json
from stage_e_wp import COMPONENT_REVISION as WP_COMPONENT_REVISION
from llm_token_usage import token_usage_session, summarize_token_usage, token_summary_fields

ENTRYPOINT_COMPONENT_REVISION = "StageE.12.14"


def _component_audit() -> Dict[str, Any]:
    expected = IMPLEMENTATION_REVISION
    components = {
        "entrypoint": ENTRYPOINT_COMPONENT_REVISION,
        "residual_completion": COMPLETION_COMPONENT_REVISION,
        "stage_d_replay": REPLAY_COMPONENT_REVISION,
        "residual_map": RESIDUAL_COMPONENT_REVISION,
        "semantic_gap": SEMANTIC_GAP_COMPONENT_REVISION,
        "semantic_equivalence": SEMANTIC_EQUIV_COMPONENT_REVISION,
        "portfolio_refinement": PORTFOLIO_COMPONENT_REVISION,
        "candidate_recovery": RECOVERY_COMPONENT_REVISION,
        "residual_abduction": ABDUCTION_COMPONENT_REVISION,
        "evidence_bridge": EVIDENCE_COMPONENT_REVISION,
        "source_recovery": SOURCE_COMPONENT_REVISION,
        "proof_scaffold": SCAFFOLD_COMPONENT_REVISION,
        "precision_guard": PRECISION_GUARD_COMPONENT_REVISION,
        "proof_shape_reformulation": REFORMULATION_COMPONENT_REVISION,
        "proof_impact": IMPACT_COMPONENT_REVISION,
        "wp": WP_COMPONENT_REVISION,
        "utils": UTILS_COMPONENT_REVISION,
    }
    mismatches = {k:v for k,v in components.items() if v != expected}
    return {"expected_revision": expected, "components": components, "passed": not mismatches, "mismatches": mismatches}


def _require_component_audit() -> Dict[str, Any]:
    audit = _component_audit()
    if not audit["passed"]:
        pairs = ", ".join(f"{k}={v}" for k,v in audit["mismatches"].items())
        raise SystemExit(f"mixed Stage-E runtime components detected; expected {IMPLEMENTATION_REVISION}: {pairs}")
    return audit


_CERTIFIED_CANDIDATE_TRIAL_STATUSES = {"CERTIFIED", "CERTIFIED_WITH_BOUNDARY_ASSUMPTION"}
_INCONCLUSIVE_CANDIDATE_TRIAL_STATUSES = {"INCONCLUSIVE", "ABORTED"}
_REJECTED_CANDIDATE_TRIAL_STATUSES = {"INVALID", "MALFORMED"}
_SKIPPED_CANDIDATE_TRIAL_STATUSES = {"SKIPPED_BUDGET", "SKIPPED_DOMINATED"}


def _mapping(value: Any) -> Dict[str, Any]:
    return value if isinstance(value, dict) else {}


def _sequence(value: Any) -> list[Any]:
    return value if isinstance(value, list) else []


def _has_verifier_execution(trial: Dict[str, Any]) -> bool:
    execution = trial.get("verifier_execution")
    return isinstance(execution, dict) and bool(execution)


def _candidate_trial_statistics(body: Dict[str, Any]) -> Dict[str, Any]:
    """Aggregate actual Stage-E candidate verification attempts for RQ3/RQ4.

    The count intentionally excludes baseline/context-only Stage-A runs.
    It includes:
      * E0 Precision-Guard replacement-candidate verification trials; and
      * E1/E2 residual/refinement candidate trials with a verifier execution.

    This makes num_candidate_trials a candidate-search cost metric rather than
    a count of every internal Stage-A invocation.
    """
    records: list[Dict[str, Any]] = []

    precision_guard = _mapping(body.get("precision_guard"))
    for audit in _sequence(precision_guard.get("audit_records")):
        audit_map = _mapping(audit)
        for trial in _sequence(audit_map.get("replacement_trials")):
            trial_map = _mapping(trial)
            if _has_verifier_execution(trial_map):
                records.append(trial_map)

    delta = _mapping(body.get("delta_certification"))
    for trial in _sequence(delta.get("trials")):
        trial_map = _mapping(trial)
        if _has_verifier_execution(trial_map):
            records.append(trial_map)

    status_counts: Dict[str, int] = {}
    for trial in records:
        status = str(trial.get("status", "") or "UNKNOWN").upper()
        status_counts[status] = status_counts.get(status, 0) + 1

    certified = sum(status_counts.get(x, 0) for x in _CERTIFIED_CANDIDATE_TRIAL_STATUSES)
    inconclusive = sum(status_counts.get(x, 0) for x in _INCONCLUSIVE_CANDIDATE_TRIAL_STATUSES)
    rejected = sum(status_counts.get(x, 0) for x in _REJECTED_CANDIDATE_TRIAL_STATUSES)
    skipped = sum(status_counts.get(x, 0) for x in _SKIPPED_CANDIDATE_TRIAL_STATUSES)
    classified = certified + inconclusive + rejected + skipped
    total = len(records)

    return {
        "num_candidate_trials": total,
        "num_candidate_trials_certified": certified,
        "num_candidate_trials_inconclusive": inconclusive,
        "num_candidate_trials_rejected": rejected,
        "num_candidate_trials_skipped": skipped,
        "num_candidate_trials_other": max(0, total - classified),
        "candidate_trial_certification_rate": (
            float(certified) / float(total) if total else 0.0
        ),
        "candidate_trial_status_counts": dict(sorted(status_counts.items())),
    }


def _derive_outputs(args: argparse.Namespace) -> None:
    module = args.module or (Path(args.file).stem if args.file else "module")
    output_dir = Path(args.out).resolve().parent if args.out else Path("./output").resolve()
    artifact_dir = (
        Path(args.final_out).resolve().parent if args.final_out
        else Path(args.baseline_out).resolve().parent if args.baseline_out
        else output_dir
    )
    if not args.baseline_out:
        args.baseline_out = str(output_dir / f"{module}.stageE.baselineD.c")
    if not args.guarded_out:
        args.guarded_out = str(artifact_dir / f"{module}.stageE.guardedD.c")
    if not args.final_out:
        args.final_out = str(output_dir / f"{module}.stageE.final.c")
    if not args.delta_out:
        args.delta_out = str(output_dir / f"{module}.stageE.delta.c")
    if not args.trusted_out:
        args.trusted_out = str(output_dir / f"{module}.stageE.trusted.c")
    if not args.proof_out:
        args.proof_out = str(output_dir / f"{module}.stageE.proof.c")
    if not args.spec_out:
        args.spec_out = str(output_dir / f"{module}.stageE.spec.json")


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--file", help="Original/trusted C source; Stage-D preview C is not accepted")
    p.add_argument("--stage-a-report")
    p.add_argument("--stage-b-report")
    p.add_argument("--stage-c-report")
    p.add_argument("--stage-d-report")
    p.add_argument("--module", default="")
    p.add_argument("--out", help="Stage-E JSON report")
    p.add_argument("--baseline-out", default="", help="Internally reconstructed Stage-D baseline C for D ablation")
    p.add_argument("--guarded-out", default="", help="Stage-E0 precision-guarded Stage-D baseline; derived automatically when omitted")
    p.add_argument("--final-out", default="", help="Stage-E refined final C used by Precision/Recall and enhanced metrics")
    p.add_argument("--delta-out", default="", help="Original C + E additions only; evaluation-only E ablation artifact")
    p.add_argument("--trusted-out", default="", help="Trusted witness: refined-D + globally certified E when D is certifiable; otherwise original C + globally intrinsic-certified E")
    p.add_argument("--proof-out", default="", help="Refined proof witness including proof-only scaffolds")
    p.add_argument("--spec-out", default="")

    p.add_argument("--stage-a-path", default=str(Path(__file__).resolve().with_name("stage_a.py")))
    p.add_argument("--baseline-mode", choices=["auto","reuse","refresh"], default="auto", help="Stage-A baseline/cache policy for D audit and intrinsic-E proof lane")
    p.add_argument("--process-timeout", type=int, default=600)
    p.add_argument("--cache-dir", default="")
    p.add_argument("--no-cache", action="store_true")

    p.add_argument("--max-residual-units", type=int, default=DEFAULT_MAX_RESIDUAL_UNITS)
    p.add_argument("--max-units-per-function", type=int, default=DEFAULT_MAX_UNITS_PER_FUNCTION)
    p.add_argument("--max-alternatives-per-atom", type=int, default=DEFAULT_MAX_ALTERNATIVES_PER_ATOM, help="Bounded semantically-distinct residual alternatives retained per atom before WP")
    p.add_argument("--max-scaffold-hints-per-unit", type=int, default=DEFAULT_MAX_SCAFFOLD_HINTS_PER_UNIT)
    p.add_argument("--max-wp-trials", type=int, default=DEFAULT_MAX_WP_TRIALS)
    p.add_argument("--wp-trial-timeout-seconds", type=float, default=0.0, help="Per-trial Stage-A cap; 0 uses a proof-baseline-scaled cap")
    p.add_argument("--wp-verifier-budget-seconds", type=float, default=0.0, help="Candidate-trial verifier-seconds budget; 0 is auto")
    p.add_argument("--auto-budget-multiplier", type=float, default=10.0)
    p.add_argument("--auto-budget-floor-seconds", type=float, default=240.0)
    p.add_argument("--auto-budget-ceiling-seconds", type=float, default=1080.0)

    p.add_argument("--precision-guard", action=argparse.BooleanOptionalAction, default=DEFAULT_PRECISION_GUARD_ENABLED, help="Enable oracle-free selected-D precision guard before residual Stage-E work")
    p.add_argument("--precision-guard-llm", action=argparse.BooleanOptionalAction, default=DEFAULT_PRECISION_GUARD_LLM_ENABLED, help="Allow bounded LLM repair only for high-risk selected-D ENSURES; every replacement still requires WP")
    p.add_argument("--precision-guard-max-llm-calls", type=int, default=DEFAULT_PRECISION_GUARD_MAX_LLM_CALLS)
    p.add_argument("--precision-guard-max-llm-candidates-per-call", type=int, default=DEFAULT_PRECISION_GUARD_MAX_LLM_CANDIDATES_PER_CALL)
    p.add_argument("--precision-guard-max-audited-clauses", type=int, default=DEFAULT_PRECISION_GUARD_MAX_AUDITED_CLAUSES)
    p.add_argument("--precision-guard-max-wp-trials", type=int, default=DEFAULT_PRECISION_GUARD_MAX_WP_TRIALS)
    p.add_argument("--precision-guard-risk-threshold", type=float, default=DEFAULT_PRECISION_GUARD_RISK_THRESHOLD)
    p.add_argument("--precision-guard-budget-share", type=float, default=DEFAULT_PRECISION_GUARD_BUDGET_SHARE)
    p.add_argument("--precision-guard-budget-ceiling-seconds", type=float, default=DEFAULT_PRECISION_GUARD_BUDGET_CEILING_SECONDS)
    p.add_argument("--precision-guard-failure-repair-rounds-per-clause", type=int, default=DEFAULT_FAILURE_REPAIR_ROUNDS_PER_CLAUSE, help="Bounded proof-feedback LLM repair rounds for one WP-failed selected-D ENSURES")
    p.add_argument("--precision-guard-failure-repair-max-target-clauses", type=int, default=DEFAULT_FAILURE_REPAIR_MAX_TARGET_CLAUSES, help="Maximum selected-D ENSURES receiving proof-failure-conditioned LLM repair")
    p.add_argument("--precision-guard-theory-pruning", action=argparse.BooleanOptionalAction, default=DEFAULT_PRECISION_GUARD_THEORY_PRUNING, help="Physically remove only conservatively equivalent/entailed selected-D ENSURES; enabled by default and disableable for ablation")
    p.add_argument("--semantic-role-dominance-pruning", action=argparse.BooleanOptionalAction, default=DEFAULT_SEMANTIC_ROLE_DOMINANCE_PRUNING, help="Prune WP-certified Stage-E clauses only when a same-role certified clause conservatively entails them; enabled by default")
    p.add_argument("--protect-residual-proof-budget", action=argparse.BooleanOptionalAction, default=DEFAULT_PROTECT_RESIDUAL_PROOF_BUDGET, help="Give residual RPCA its full configured proof budget independently of E0 Precision Guard cost")
    p.add_argument("--max-certified-variants-per-atom", type=int, default=DEFAULT_MAX_CERTIFIED_VARIANTS_PER_ATOM, help="Bounded number of independently certified, semantically non-dominated E consequences retained per residual atom")

    p.add_argument("--allow-new-requires", action="store_true", help="Ablation only; disabled by default because function bodies cannot prove API preconditions")
    p.add_argument("--include-stage-d-llm-alternatives", action=argparse.BooleanOptionalAction, default=True, help="Use residual dormant Stage-D alternatives by default; disable only for ablation")
    p.add_argument("--abductive-llm", action=argparse.BooleanOptionalAction, default=DEFAULT_ABDUCTIVE_LLM_ENABLED, help="Enable proof-demand-conditioned residual abduction; every hypothesis still requires WP certification")
    p.add_argument("--abductive-api-function", default=DEFAULT_ABDUCTIVE_API_FUNCTION)
    p.add_argument("--abductive-timeout-seconds", type=int, default=DEFAULT_ABDUCTIVE_TIMEOUT_SECONDS)
    p.add_argument("--abductive-max-calls", type=int, default=DEFAULT_ABDUCTIVE_MAX_CALLS)
    p.add_argument("--abductive-rounds-per-function", type=int, default=DEFAULT_ABDUCTIVE_ROUNDS_PER_FUNCTION)
    p.add_argument("--abductive-max-candidates-per-call", type=int, default=DEFAULT_ABDUCTIVE_MAX_CANDIDATES_PER_CALL)
    p.add_argument("--abductive-max-functions", type=int, default=DEFAULT_ABDUCTIVE_MAX_FUNCTIONS)
    p.add_argument("--demand-facet-abduction", action=argparse.BooleanOptionalAction, default=DEFAULT_DEMAND_FACET_ABDUCTION_ENABLED, help="Use residual Stage-C instance observations as source-justified abduction targets; observations are never copied as universal contracts")
    p.add_argument("--coalesced-certification", action=argparse.BooleanOptionalAction, default=DEFAULT_COALESCED_CERTIFICATION_ENABLED, help="Batch small independent same-function ENSURES for one focused-WP probe while retaining singleton fallbacks")
    p.add_argument("--coalesced-max-batch-size", type=int, default=DEFAULT_COALESCED_MAX_BATCH_SIZE)
    p.add_argument("--coalesced-max-probes", type=int, default=DEFAULT_COALESCED_MAX_PROBES)
    p.add_argument("--semantic-depth-expansion", action=argparse.BooleanOptionalAction, default=DEFAULT_SEMANTIC_DEPTH_EXPANSION_ENABLED, help="Expose bounded caller-facing logical facets already entailed by selected Stage-D ENSURES; each facet still requires independent WP certification")
    p.add_argument("--max-semantic-depth-units", type=int, default=DEFAULT_MAX_SEMANTIC_DEPTH_UNITS)
    p.add_argument("--max-semantic-depth-units-per-function", type=int, default=DEFAULT_MAX_SEMANTIC_DEPTH_UNITS_PER_FUNCTION)
    p.add_argument("--proof-diversified-abduction", action=argparse.BooleanOptionalAction, default=DEFAULT_PROOF_DIVERSIFIED_ABDUCTION_ENABLED, help="Allow LLM alternatives for real residual atoms even when deterministic hypotheses exist but are not yet certified")

    p.add_argument("--quiet-runtime", action="store_true")
    p.add_argument("--compact", action="store_true")
    p.add_argument("--strict-exit", action="store_true")
    p.add_argument("--version", action="store_true")
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    component_audit = _require_component_audit()
    if args.version:
        print(f"revision={IMPLEMENTATION_REVISION}")
        print(f"schema_version={SCHEMA_VERSION}")
        print(f"pipeline_id={PIPELINE_ID}")
        print("component_audit=PASS")
        return 0

    required = ["file","stage_a_report","stage_b_report","stage_c_report","stage_d_report","out"]
    missing = [x for x in required if not getattr(args, x)]
    if missing:
        raise SystemExit("missing required arguments: " + ", ".join("--" + x.replace("_", "-") for x in missing))
    _derive_outputs(args)
    for path in (args.out,args.baseline_out,args.guarded_out,args.final_out,args.delta_out,args.trusted_out,args.proof_out,args.spec_out):
        Path(path).resolve().parent.mkdir(parents=True, exist_ok=True)

    print(f"Stage E {IMPLEMENTATION_REVISION} | schema={SCHEMA_VERSION} | pipeline={PIPELINE_ID}", file=sys.stderr, flush=True)
    started = time.monotonic()
    with token_usage_session() as usage_log:
        try:
            body = run_residual_completion(
                source_file=args.file,
                stage_a_report_path=args.stage_a_report,
                stage_b_report_path=args.stage_b_report,
                stage_c_report_path=args.stage_c_report,
                stage_d_report_path=args.stage_d_report,
                module_name=args.module,
                baseline_out=args.baseline_out,
                guarded_out=args.guarded_out,
                final_out=args.final_out,
                delta_out=args.delta_out,
                trusted_out=args.trusted_out,
                proof_out=args.proof_out,
                spec_out=args.spec_out,
                stage_a_entrypoint=args.stage_a_path,
                baseline_mode=args.baseline_mode,
                process_timeout=args.process_timeout,
                cache_dir=args.cache_dir,
                use_cache=not args.no_cache,
                max_residual_units=args.max_residual_units,
                max_units_per_function=args.max_units_per_function,
                max_alternatives_per_atom=args.max_alternatives_per_atom,
                max_scaffold_hints_per_unit=args.max_scaffold_hints_per_unit,
                max_wp_trials=args.max_wp_trials,
                wall_budget_seconds=args.wp_verifier_budget_seconds,
                wp_trial_timeout_seconds=args.wp_trial_timeout_seconds,
                auto_budget_multiplier=args.auto_budget_multiplier,
                auto_budget_floor_seconds=args.auto_budget_floor_seconds,
                auto_budget_ceiling_seconds=args.auto_budget_ceiling_seconds,
                precision_guard_enabled=args.precision_guard,
                precision_guard_llm_enabled=args.precision_guard_llm,
                precision_guard_max_llm_calls=args.precision_guard_max_llm_calls,
                precision_guard_max_llm_candidates_per_call=args.precision_guard_max_llm_candidates_per_call,
                precision_guard_max_audited_clauses=args.precision_guard_max_audited_clauses,
                precision_guard_max_wp_trials=args.precision_guard_max_wp_trials,
                precision_guard_risk_threshold=args.precision_guard_risk_threshold,
                precision_guard_budget_share=args.precision_guard_budget_share,
                precision_guard_budget_ceiling_seconds=args.precision_guard_budget_ceiling_seconds,
                precision_guard_failure_repair_rounds_per_clause=args.precision_guard_failure_repair_rounds_per_clause,
                precision_guard_failure_repair_max_target_clauses=args.precision_guard_failure_repair_max_target_clauses,
                precision_guard_theory_pruning=args.precision_guard_theory_pruning,
                semantic_role_dominance_pruning=args.semantic_role_dominance_pruning,
                protect_residual_proof_budget=args.protect_residual_proof_budget,
                max_certified_variants_per_atom=args.max_certified_variants_per_atom,
                allow_new_requires=args.allow_new_requires,
                include_stage_d_llm_alternatives=args.include_stage_d_llm_alternatives,
                abductive_llm_enabled=args.abductive_llm,
                abductive_api_function=args.abductive_api_function,
                abductive_timeout_seconds=args.abductive_timeout_seconds,
                abductive_max_calls=args.abductive_max_calls,
                abductive_rounds_per_function=args.abductive_rounds_per_function,
                abductive_max_candidates_per_call=args.abductive_max_candidates_per_call,
                abductive_max_functions=args.abductive_max_functions,
                demand_facet_abduction_enabled=args.demand_facet_abduction,
                coalesced_certification_enabled=args.coalesced_certification,
                coalesced_max_batch_size=args.coalesced_max_batch_size,
                coalesced_max_probes=args.coalesced_max_probes,
                semantic_depth_expansion_enabled=args.semantic_depth_expansion,
                max_semantic_depth_units=args.max_semantic_depth_units,
                max_semantic_depth_units_per_function=args.max_semantic_depth_units_per_function,
                proof_diversified_abduction_enabled=args.proof_diversified_abduction,
                runtime_progress=not args.quiet_runtime,
            )
        except Exception as exc:
            body = {
                "run_status": "INTERNAL_ERROR",
                "error": f"{type(exc).__name__}: {exc}",
                "summary": {"num_stage_e_added_clauses": 0, "num_wp_trials": 0, "num_llm_calls": 0, "stage_d_preview_c_used": False},
                "duration_seconds": time.monotonic() - started,
            }

        usage = summarize_token_usage(
            usage_log,
            reported_calls=int(body.get("summary", {}).get("num_llm_calls", 0) or 0),
            backend="project_api",
        )

    if isinstance(body, dict):
        body_summary = body.get("summary")
        if not isinstance(body_summary, dict):
            body_summary = {}
            body["summary"] = body_summary
        body_summary.update(_candidate_trial_statistics(body))
        body_summary.update(token_summary_fields(usage))

    report: Dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "implementation": {
            "revision": IMPLEMENTATION_REVISION,
            "pipeline_id": PIPELINE_ID,
            "component_audit": component_audit,
            "entrypoint_path": str(Path(__file__).resolve()),
            "python_executable": sys.executable,
            "python_version": sys.version.split()[0],
        },
        "module_name": args.module or Path(args.file).stem,
        **body,
    }
    report["llm_token_usage"] = usage
    atomic_write_json(args.out, report, compact=args.compact)
    status = str(report.get("run_status", ""))
    summary = report.get("summary") if isinstance(report.get("summary"), dict) else {}
    reported_seconds = float(summary.get("stage_e_total_duration_seconds", report.get("duration_seconds", 0.0)) or 0.0)
    driver_seconds = time.monotonic() - started
    total_seconds = max(reported_seconds, driver_seconds)
    llm_calls = int(summary.get("num_llm_calls", 0) or 0)
    repair_llm_calls = int(summary.get("precision_guard_llm_calls", 0) or 0)
    residual_llm_calls = int(summary.get("residual_abduction_llm_calls", 0) or 0)
    modified_stage_d_clauses = int(summary.get("num_stage_d_precision_hard_changed_clauses", 0) or 0)
    replacement_clauses = int(summary.get("num_stage_d_precision_replacement_clauses", 0) or 0)
    removed_stage_d_clauses = int(summary.get("num_stage_d_precision_removed_clauses", 0) or 0)
    new_stage_e_clauses = int(summary.get("num_stage_e_added_clauses", 0) or 0)
    pruned_e_duplicates = int(summary.get("num_stage_e_pruned_semantic_duplicates", 0) or 0)
    pruned_e_dominated = int(summary.get("num_stage_e_pruned_role_dominated_clauses", 0) or 0)
    theory_pruned_d = int(summary.get("precision_guard_num_theory_pruned_clauses", summary.get("num_stage_d_precision_theory_pruned_clauses", 0)) or 0)

    semantic_gap_total = int(summary.get("num_semantic_gap_atoms", 0) or 0)
    semantic_gap_recoverable = int(summary.get("num_recoverable_semantic_gap_atoms", 0) or 0)
    semantic_gap_closed = int(summary.get("num_closed_semantic_gap_atoms", 0) or 0)
    semantic_gap_closure = (
        float(semantic_gap_closed) / float(semantic_gap_total)
        if semantic_gap_total else 1.0
    )

    candidate_trials = int(summary.get("num_candidate_trials", 0) or 0)
    candidate_certified = int(summary.get("num_candidate_trials_certified", 0) or 0)
    candidate_inconclusive = int(summary.get("num_candidate_trials_inconclusive", 0) or 0)
    candidate_rejected = int(summary.get("num_candidate_trials_rejected", 0) or 0)
    candidate_skipped = int(summary.get("num_candidate_trials_skipped", 0) or 0)
    candidate_other = int(summary.get("num_candidate_trials_other", 0) or 0)
    candidate_certification_rate = float(summary.get("candidate_trial_certification_rate", 0.0) or 0.0)
    pre_wp_filtered = int(summary.get("num_pre_wp_admissibility_rejections", 0) or 0)
    proof_authority_unavailable = bool(summary.get("global_proof_authority_unavailable", False))
    focus_supported = bool(summary.get("stage_a_function_focus_supported", False))
    focus_precertificates = int(summary.get("num_focused_intrinsic_precertificates", 0) or 0)
    focus_composition_certificates = int(summary.get("num_focused_composition_certificates", 0) or 0)
    focus_composition_failures = int(summary.get("num_focused_composition_failures", 0) or 0)
    outer_timeout_policy = str(summary.get("wp_outer_timeout_policy_version", "") or "")

    print(f"Stage E finished: {status} | report={Path(args.out).resolve()}", file=sys.stderr, flush=True)
    print(f"Stage E total time: {total_seconds:.2f}s", file=sys.stderr, flush=True)
    print(f"LLM calls: {llm_calls} (repair={repair_llm_calls}, residual={residual_llm_calls})", file=sys.stderr, flush=True)
    if usage["status"] == "EXACT_PROVIDER_REPORTED":
        print(f"Stage E LLM tokens: input={usage['input_tokens']} output={usage['output_tokens']} "
              f"total={usage['total_tokens']} cached_input={usage['known_cached_input_tokens']} "
              f"reasoning_output={usage['known_reasoning_output_tokens']} status={usage['status']}",
              file=sys.stderr, flush=True)
    else:
        print(f"Stage E LLM tokens: status={usage['status']} "
              f"known_input={usage['known_input_tokens']} known_output={usage['known_output_tokens']} "
              f"known_total={usage['known_total_tokens']} "
              f"provider_responses={usage['provider_responses_with_usage']} "
              f"reported_calls={usage['reported_llm_calls']}", file=sys.stderr, flush=True)
    print(
        f"Modified Stage-D clauses: {modified_stage_d_clauses} "
        f"(replacement_clauses={replacement_clauses}, removed={removed_stage_d_clauses})",
        file=sys.stderr, flush=True,
    )
    print(f"New Stage-E clauses: {new_stage_e_clauses}", file=sys.stderr, flush=True)
    print(
        f"Semantic-role pruning: D_theory_pruned={theory_pruned_d} "
        f"E_duplicates={pruned_e_duplicates} E_dominated={pruned_e_dominated}",
        file=sys.stderr, flush=True,
    )
    print(
        f"Semantic gaps: closed={semantic_gap_closed}/{semantic_gap_total} "
        f"recoverable={semantic_gap_recoverable} closure={semantic_gap_closure:.3f}",
        file=sys.stderr, flush=True,
    )
    print(
        f"Candidate trials: total={candidate_trials} certified={candidate_certified} "
        f"inconclusive={candidate_inconclusive} rejected={candidate_rejected} "
        f"skipped={candidate_skipped} other={candidate_other} "
        f"certification_rate={candidate_certification_rate:.3f}",
        file=sys.stderr, flush=True,
    )
    print(
        f"Pre-WP filtered candidates: {pre_wp_filtered} | "
        f"proof_authority_unavailable={proof_authority_unavailable}",
        file=sys.stderr, flush=True,
    )
    print(
        f"Stage-A focused admission: supported={focus_supported} "
        f"precertificates={focus_precertificates} "
        f"composition_certificates={focus_composition_certificates} "
        f"composition_failures={focus_composition_failures} "
        f"outer_timeout_policy={outer_timeout_policy or 'legacy'}",
        file=sys.stderr, flush=True,
    )
    if args.strict_exit and status not in {"COMPLETED"}:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

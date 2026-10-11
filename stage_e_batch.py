"""Batch runner for AbduceSpec StageE.12.14.

Manifest entries contain the original C source and Stage A/B/C/D JSON reports.
There is intentionally no Stage-D preview-C field.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any, Dict, List, Mapping

BATCH_SCHEMA = "abducespec.stageE.batch.v9.2"


def _load(path: str) -> Any:
    return json.loads(Path(path).read_text(encoding="utf-8"))


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--stage-e-path", default=str(Path(__file__).resolve().with_name("stage_e.py")))
    ap.add_argument("--summary-out", default="")
    args = ap.parse_args()

    payload = _load(args.manifest)
    entries = payload.get("entries", payload) if isinstance(payload, Mapping) else payload
    if not isinstance(entries, list):
        raise SystemExit("manifest must be a list or {'entries': [...]} object")

    rows: List[Dict[str, Any]] = []
    started = time.monotonic()
    for i, item in enumerate(entries, 1):
        if not isinstance(item, Mapping):
            continue
        # Fail closed on obsolete preview fields so an old manifest cannot
        # silently reintroduce the retired data-flow edge.
        obsolete = [k for k in ("stage_d_preview", "stage_d_preview_audit", "require_external_preview_parity") if k in item]
        if obsolete:
            rows.append({
                "module": str(item.get("module", "")),
                "return_code": 2,
                "run_status": "MANIFEST_ERROR",
                "error": "obsolete Stage-D preview fields are forbidden: " + ", ".join(obsolete),
            })
            continue

        module = str(item.get("module", "") or Path(str(item.get("file", "module.c"))).stem)
        out = str(item["out"])
        out_dir = Path(out).resolve().parent
        cmd = [
            sys.executable, args.stage_e_path,
            "--file", str(item["file"]),
            "--stage-a-report", str(item["stage_a_report"]),
            "--stage-b-report", str(item["stage_b_report"]),
            "--stage-c-report", str(item["stage_c_report"]),
            "--stage-d-report", str(item["stage_d_report"]),
            "--module", module,
            "--out", out,
            "--baseline-out", str(item.get("baseline_out", out_dir / f"{module}.stageE.baselineD.c")),
            "--guarded-out", str(item.get("guarded_out", out_dir / f"{module}.stageE.guardedD.c")),
            "--final-out", str(item.get("final_out", out_dir / f"{module}.stageE.final.c")),
            "--delta-out", str(item.get("delta_out", out_dir / f"{module}.stageE.delta.c")),
            "--trusted-out", str(item.get("trusted_out", out_dir / f"{module}.stageE.trusted.c")),
            "--proof-out", str(item.get("proof_out", out_dir / f"{module}.stageE.proof.c")),
            "--spec-out", str(item.get("spec_out", out_dir / f"{module}.stageE.spec.json")),
        ]
        for opt in item.get("extra_args", []) or []:
            cmd.append(str(opt))

        print(f"[Stage E batch {i}/{len(entries)}] {module}", flush=True)
        t0 = time.monotonic()
        proc = subprocess.run(cmd, text=True, capture_output=True, check=False)
        row: Dict[str, Any] = {
            "module": module,
            "return_code": proc.returncode,
            "duration_seconds": time.monotonic() - t0,
            "stdout_tail": proc.stdout[-4000:],
            "stderr_tail": proc.stderr[-4000:],
        }
        rp = Path(out)
        if rp.is_file():
            try:
                rep = _load(str(rp))
                sm = rep.get("summary", {}) or {}
                im = rep.get("intrinsic_metrics", {}) or {}
                row.update({
                    "run_status": rep.get("run_status"),
                    "residual_units": sm.get("num_residual_units", 0),
                    "stage_e_added_clauses": sm.get("num_stage_e_added_clauses", 0),
                    "true_novel_stage_e_additions": sm.get("num_true_novel_stage_e_additions", 0),
                    "semantic_depth_refinement_units": sm.get("num_semantic_depth_refinement_units", 0),
                    "certified_semantic_depth_refinements": sm.get("num_certified_semantic_depth_refinements", 0),
                    "global_additions": sm.get("num_global_wp_certified_additions", 0),
                    "comparison_additions": sm.get("num_comparison_grade_additions", 0),
                    "direct_success": sm.get("num_direct_wp_success", 0),
                    "scaffold_retries": sm.get("num_scaffold_retries", 0),
                    "scaffolded_success": sm.get("num_scaffolded_wp_success", 0),
                    "wp_trials": sm.get("num_wp_trials", 0),
                    "llm_calls": sm.get("num_llm_calls", 0),
                    "precision_guard_llm_calls": sm.get("precision_guard_llm_calls", 0),
                    "failure_conditioned_llm_calls": sm.get("num_failure_conditioned_llm_calls", 0),
                    "failure_repair_target_clauses": sm.get("num_failure_repair_target_clauses", 0),
                    "targeted_failure_repairs_succeeded": sm.get("num_targeted_failure_repairs_succeeded", 0),
                    "targeted_failure_repairs_unresolved": sm.get("num_targeted_failure_repairs_unresolved", 0),
                    "repair_candidate_annotation_errors": sm.get("num_repair_candidate_annotation_errors", 0),
                    "direct_target_property_certificates": sm.get("num_direct_target_property_certificates", 0),
                    "coordinate_stable_repair_trials": sm.get("num_coordinate_stable_repair_trials", 0),
                    "certified_stage_d_component_repairs": sm.get("num_certified_stage_d_component_repairs", 0),
                    "attributed_unproved_stage_d_clauses": sm.get("num_attributed_unproved_stage_d_clauses", 0),
                    "residual_abduction_llm_calls": sm.get("residual_abduction_llm_calls", 0),
                    "precision_guard_wp_trials": sm.get("precision_guard_wp_trials", 0),
                    "precision_guard_verifier_seconds": sm.get("precision_guard_verifier_seconds", 0.0),
                    "precision_guard_theory_pruning": sm.get("precision_guard_theory_pruning_enabled", False),
                    "residual_proof_budget_protected": sm.get("residual_proof_budget_protected", False),
                    "residual_frontier_non_shrinking": sm.get("residual_frontier_non_shrinking", False),
                    "exact_d_semantic_gap_atoms": sm.get("num_exact_d_semantic_gap_atoms", 0),
                    "precision_guard_reopened_gap_atoms": sm.get("num_precision_guard_reopened_semantic_gap_atoms", 0),
                    "additional_certified_semantic_variants": sm.get("num_additional_certified_semantic_variants", 0),
                    "residual_demand_facet_opportunities": sm.get("num_residual_demand_facet_opportunities", 0),
                    "demand_facet_candidates": sm.get("num_demand_facet_candidates", 0),
                    "coalesced_certification_probes": sm.get("num_coalesced_certification_probes", 0),
                    "coalesced_probe_successes": sm.get("num_coalesced_probe_successes", 0),
                    "proof_diversified_abduction": sm.get("proof_diversified_abduction_enabled", False),
                    "adaptive_budget_factor": sm.get("wp_adaptive_budget_factor", 1.0),
                    "adaptive_budget_reason": sm.get("wp_adaptive_budget_reason", ""),
                    "zero_addition_classification": sm.get("zero_addition_classification", ""),
                    "additional_certified_demand_variants": sm.get("num_additional_certified_demand_variants", 0),
                    "stage_e_total_duration_seconds": sm.get("stage_e_total_duration_seconds", row.get("duration_seconds", 0.0)),
                    "stage_d_baseline_artifact_preserved": sm.get("stage_d_baseline_artifact_preserved", False),
                    "exact_stage_d_clauses": sm.get("num_exact_stage_d_clauses", 0),
                    "guarded_stage_d_clauses": sm.get("num_stage_d_effective_clauses", 0),
                    "precision_removed_clauses": sm.get("num_stage_d_precision_removed_clauses", 0),
                    "precision_replacement_clauses": sm.get("num_stage_d_precision_replacement_clauses", 0),
                    "timeout_high_retention_replacements": sm.get("num_timeout_high_retention_replacements", 0),
                    "timeout_low_retention_shadowed": sm.get("num_timeout_low_retention_shadowed", 0),
                    "avg_timeout_replacement_retention_score": sm.get("avg_timeout_replacement_retention_score", 0.0),
                    "metric_utility_promoted_stage_e_clauses": sm.get("num_metric_utility_promoted_stage_e_clauses", 0),
                    "high_utility_proof_consequence_promotions": sm.get("num_high_utility_proof_consequence_promotions", 0),
                    "stage_d_pruned_equivalent_clauses": sm.get("num_stage_d_pruned_equivalent_clauses", 0),
                    "stage_d_pruned_entailed_clauses": sm.get("num_stage_d_pruned_entailed_clauses", 0),
                    "stage_d_pruned_dominated_clauses": sm.get("num_stage_d_pruned_dominated_clauses", 0),
                    "true_novel_stage_e_additions": sm.get("num_true_novel_stage_e_additions", 0),
                    "semantic_noop_candidates_rejected": sm.get("num_semantic_noop_candidates_rejected", 0),
                    "stage_d_demand_closure": (im.get("residual_stage_c_demand_closure", {}) or {}).get("value"),
                    "completion_closure": (im.get("residual_completion_closure", {}) or {}).get("value"),
                })
            except Exception as exc:
                row["report_error"] = f"{type(exc).__name__}: {exc}"
        rows.append(row)

    summary = {
        "schema_version": BATCH_SCHEMA,
        "num_entries": len(rows),
        "num_success": sum(1 for x in rows if x.get("return_code") == 0),
        "total_residual_units": sum(int(x.get("residual_units", 0) or 0) for x in rows),
        "total_stage_e_added_clauses": sum(int(x.get("stage_e_added_clauses", 0) or 0) for x in rows),
        "total_true_novel_stage_e_additions": sum(int(x.get("true_novel_stage_e_additions", 0) or 0) for x in rows),
        "total_semantic_noop_candidates_rejected": sum(int(x.get("semantic_noop_candidates_rejected", 0) or 0) for x in rows),
        "total_stage_d_pruned_equivalent_clauses": sum(int(x.get("stage_d_pruned_equivalent_clauses", 0) or 0) for x in rows),
        "total_stage_d_pruned_entailed_clauses": sum(int(x.get("stage_d_pruned_entailed_clauses", 0) or 0) for x in rows),
        "total_stage_d_pruned_dominated_clauses": sum(int(x.get("stage_d_pruned_dominated_clauses", 0) or 0) for x in rows),
        "total_wp_trials": sum(int(x.get("wp_trials", 0) or 0) for x in rows),
        "total_true_novel_stage_e_additions": sum(int(x.get("true_novel_stage_e_additions", 0) or 0) for x in rows),
        "total_semantic_depth_refinement_units": sum(int(x.get("semantic_depth_refinement_units", 0) or 0) for x in rows),
        "total_certified_semantic_depth_refinements": sum(int(x.get("certified_semantic_depth_refinements", 0) or 0) for x in rows),
        "total_llm_calls": sum(int(x.get("llm_calls", 0) or 0) for x in rows),
        "total_precision_guard_llm_calls": sum(int(x.get("precision_guard_llm_calls", 0) or 0) for x in rows),
        "total_failure_conditioned_llm_calls": sum(int(x.get("failure_conditioned_llm_calls", 0) or 0) for x in rows),
        "total_failure_repair_target_clauses": sum(int(x.get("failure_repair_target_clauses", 0) or 0) for x in rows),
        "total_targeted_failure_repairs_succeeded": sum(int(x.get("targeted_failure_repairs_succeeded", 0) or 0) for x in rows),
        "total_targeted_failure_repairs_unresolved": sum(int(x.get("targeted_failure_repairs_unresolved", 0) or 0) for x in rows),
        "total_repair_candidate_annotation_errors": sum(int(x.get("repair_candidate_annotation_errors", 0) or 0) for x in rows),
        "total_direct_target_property_certificates": sum(int(x.get("direct_target_property_certificates", 0) or 0) for x in rows),
        "total_coordinate_stable_repair_trials": sum(int(x.get("coordinate_stable_repair_trials", 0) or 0) for x in rows),
        "total_certified_stage_d_component_repairs": sum(int(x.get("certified_stage_d_component_repairs", 0) or 0) for x in rows),
        "total_attributed_unproved_stage_d_clauses": sum(int(x.get("attributed_unproved_stage_d_clauses", 0) or 0) for x in rows),
        "total_residual_abduction_llm_calls": sum(int(x.get("residual_abduction_llm_calls", 0) or 0) for x in rows),
        "total_precision_guard_wp_trials": sum(int(x.get("precision_guard_wp_trials", 0) or 0) for x in rows),
        "total_precision_guard_removed_clauses": sum(int(x.get("precision_removed_clauses", 0) or 0) for x in rows),
        "total_precision_guard_replacement_clauses": sum(int(x.get("precision_replacement_clauses", 0) or 0) for x in rows),
        "total_timeout_high_retention_replacements": sum(int(x.get("timeout_high_retention_replacements", 0) or 0) for x in rows),
        "total_timeout_low_retention_shadowed": sum(int(x.get("timeout_low_retention_shadowed", 0) or 0) for x in rows),
        "total_metric_utility_promoted_stage_e_clauses": sum(int(x.get("metric_utility_promoted_stage_e_clauses", 0) or 0) for x in rows),
        "total_high_utility_proof_consequence_promotions": sum(int(x.get("high_utility_proof_consequence_promotions", 0) or 0) for x in rows),
        "total_precision_guard_reopened_gap_atoms": sum(int(x.get("precision_guard_reopened_gap_atoms", 0) or 0) for x in rows),
        "total_additional_certified_semantic_variants": sum(int(x.get("additional_certified_semantic_variants", 0) or 0) for x in rows),
        "total_residual_demand_facet_opportunities": sum(int(x.get("residual_demand_facet_opportunities", 0) or 0) for x in rows),
        "total_demand_facet_candidates": sum(int(x.get("demand_facet_candidates", 0) or 0) for x in rows),
        "total_coalesced_certification_probes": sum(int(x.get("coalesced_certification_probes", 0) or 0) for x in rows),
        "total_coalesced_probe_successes": sum(int(x.get("coalesced_probe_successes", 0) or 0) for x in rows),
        "total_additional_certified_demand_variants": sum(int(x.get("additional_certified_demand_variants", 0) or 0) for x in rows),
        "num_non_shrinking_residual_frontiers": sum(1 for x in rows if x.get("residual_frontier_non_shrinking") is True),
        "num_residual_budgets_protected": sum(1 for x in rows if x.get("residual_proof_budget_protected") is True),
        "sum_precision_guard_verifier_seconds": sum(float(x.get("precision_guard_verifier_seconds", 0.0) or 0.0) for x in rows),
        "sum_stage_e_reported_seconds": sum(float(x.get("stage_e_total_duration_seconds", 0.0) or 0.0) for x in rows),
        "total_scaffold_retries": sum(int(x.get("scaffold_retries", 0) or 0) for x in rows),
        "duration_seconds": time.monotonic() - started,
        "entries": rows,
    }
    text = json.dumps(summary, ensure_ascii=False, indent=2)
    if args.summary_out:
        Path(args.summary_out).parent.mkdir(parents=True, exist_ok=True)
        Path(args.summary_out).write_text(text + "\n", encoding="utf-8")
    print(text)
    return 0 if summary["num_success"] == summary["num_entries"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

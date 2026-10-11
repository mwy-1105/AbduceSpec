"""Invariant validator for AbduceSpec StageE.12.14 reports.

The validator distinguishes three artifacts and trust boundaries:

* ``baselineD.c``: exact selected Stage-D replay, preserved for D-only ablation;
* ``guardedD.c``: Stage-E0 precision-guarded D baseline;
* ``final.c``: guarded D plus independently certified residual Stage-E additions.

Precision-guard contraction is allowed only when it is theory-preserving or backed
by an explicit INVALID result / an independently WP-certified replacement.  WP
UNKNOWN/TIMEOUT never licenses deletion.  No oracle or Stage-D preview C may feed
synthesis.
"""
from __future__ import annotations

import argparse
from pathlib import Path
from typing import Any, Dict, List, Mapping, Sequence, Tuple

from stage_e_build import (
    IMPLEMENTATION_REVISION, PIPELINE_ID, SCHEMA_VERSION,
    VALIDATION_SCHEMA_VERSION, SPEC_SCHEMA_VERSION,
    STAGE_D_BASELINE_REPLAY_POLICY_VERSION, RESIDUAL_MAP_POLICY_VERSION,
    CANDIDATE_RECOVERY_POLICY_VERSION, SCAFFOLD_POLICY_VERSION,
    AUGMENTATION_POLICY_VERSION, TRUST_POLICY_VERSION,
    SEMANTIC_GAP_POLICY_VERSION, LOCAL_CONTEXT_POLICY_VERSION, PORTFOLIO_POLICY_VERSION,
    PRECISION_GUARD_POLICY_VERSION,
)
from stage_e_utils import as_list, as_mapping, load_json, sha256_file

COMPONENT_REVISION = "StageE.12.14"
Check = Tuple[str, bool, str, str]


def _add(checks: List[Check], name: str, ok: bool, detail: str = "", severity: str = "FAIL") -> None:
    checks.append((name, bool(ok), detail, severity))


def _ids(value: Any) -> set[str]:
    return {str(x) for x in as_list(value) if str(x)}


def _hash_check(checks: List[Check], output: Mapping[str, Any], name: str) -> None:
    path = str(output.get("path", "") or "")
    expected = str(output.get("sha256", "") or "")
    _add(checks, f"{name}_path_recorded", bool(path), path)
    _add(checks, f"{name}_hash_recorded", bool(expected), expected)
    if not path:
        return
    p = Path(path)
    if not p.is_file():
        _add(checks, f"{name}_file_present", False, path, "WARN")
        return
    _add(checks, f"{name}_sha256", sha256_file(str(p)) == expected, path)


def _finish(checks: Sequence[Check], status: str) -> Dict[str, Any]:
    failed = [x for x in checks if not x[1] and x[3] == "FAIL"]
    warnings = [x for x in checks if not x[1] and x[3] == "WARN"]
    return {
        "validation_schema_version": VALIDATION_SCHEMA_VERSION,
        "stage_e_status": status,
        "result": "PASS" if not failed else "FAIL",
        "num_checks": len(checks),
        "num_failures": len(failed),
        "num_warnings": len(warnings),
        "failures": [{"name": x[0], "detail": x[2]} for x in failed],
        "warnings": [{"name": x[0], "detail": x[2]} for x in warnings],
        "checks": [
            {"name": x[0], "passed": x[1], "detail": x[2], "severity": x[3]}
            for x in checks
        ],
    }


def _accepted_trial_ids(records: Sequence[Mapping[str, Any]]) -> set[str]:
    return {
        str(x.get("candidate_id", ""))
        for x in records
        if bool(x.get("accepted", False)) and str(x.get("candidate_id", ""))
    }


def validate(report: Mapping[str, Any]) -> Dict[str, Any]:
    checks: List[Check] = []
    impl = as_mapping(report.get("implementation"))
    status = str(report.get("run_status", ""))

    _add(checks, "validator_component_revision", COMPONENT_REVISION == IMPLEMENTATION_REVISION, COMPONENT_REVISION)
    _add(checks, "revision", str(impl.get("revision", "")) == IMPLEMENTATION_REVISION, str(impl.get("revision", "")))
    _add(checks, "schema", str(report.get("schema_version", "")) == SCHEMA_VERSION, str(report.get("schema_version", "")))
    _add(checks, "pipeline", str(impl.get("pipeline_id", "")) == PIPELINE_ID, str(impl.get("pipeline_id", "")))
    audit = as_mapping(impl.get("component_audit"))
    _add(checks, "runtime_component_audit_passed", bool(audit.get("passed", False)), str(audit.get("mismatches", {})))

    if status == "INPUT_ERROR":
        _add(checks, "input_error_truthful", not bool(as_mapping(report.get("input_validation")).get("passed", True)), status)
        return _finish(checks, status)
    if status in {"INTERNAL_ERROR", "BASELINE_REPLAY_ERROR", "PROOF_BASELINE_ERROR"}:
        _add(checks, "error_state_reported", bool(report.get("error") or as_mapping(report.get("stage_d_baseline")).get("error")), status, "WARN")
        return _finish(checks, status)

    _add(checks, "completed", status == "COMPLETED", status)
    validation = as_mapping(report.get("input_validation"))
    _add(checks, "input_validation_passed", bool(validation.get("passed", False)))

    boundary = as_mapping(validation.get("dataflow_boundary"))
    if boundary:
        synth_inputs = {str(x) for x in as_list(boundary.get("synthesis_inputs")) if str(x)}
        _add(checks, "structured_synthesis_inputs_exact", synth_inputs == {"ORIGINAL_C", "STAGE_A_JSON", "STAGE_B_JSON", "STAGE_C_JSON", "STAGE_D_JSON"}, str(sorted(synth_inputs)))
        _add(checks, "stage_d_preview_not_input", boundary.get("stage_d_preview_c_is_input") is False)
        _add(checks, "oracle_not_input", boundary.get("oracle_is_input") is False)

    summary = as_mapping(report.get("summary"))
    _add(checks, "summary_preview_unused", summary.get("stage_d_preview_c_used") is False)
    _add(checks, "summary_oracle_unused", summary.get("oracle_used") is False)

    # --- Exact D / precision-guarded D -------------------------------------------------
    dbase = as_mapping(report.get("stage_d_baseline"))
    exact_replay = as_mapping(dbase.get("exact_replay") or dbase.get("replay"))
    guarded_replay = as_mapping(dbase.get("effective_guarded_replay"))
    _add(checks, "stage_d_replay_policy", str(dbase.get("policy_version", "")) == STAGE_D_BASELINE_REPLAY_POLICY_VERSION, str(dbase.get("policy_version", "")))
    _add(checks, "stage_d_replay_no_external_c", exact_replay.get("no_external_baseline_c_consumed") is True or dbase.get("stage_d_preview_c_consumed") is False)
    _add(checks, "exact_d_ablation_path_recorded", bool(dbase.get("baseline_c_path")), str(dbase.get("baseline_c_path", "")))
    _add(checks, "guarded_d_ablation_path_recorded", bool(dbase.get("guarded_baseline_c_path")), str(dbase.get("guarded_baseline_c_path", "")))

    pg = as_mapping(report.get("precision_guard"))
    pgs = as_mapping(pg.get("summary"))
    _add(checks, "precision_guard_policy", str(pg.get("policy_version", "")) == PRECISION_GUARD_POLICY_VERSION, str(pg.get("policy_version", "")))
    _add(checks, "precision_guard_oracle_unused", pgs.get("oracle_used", False) is False)
    _add(checks, "precision_guard_preview_unused", pgs.get("stage_d_preview_c_used", False) is False)

    exact_ids = _ids(pg.get("exact_stage_d_candidate_ids")) or _ids(exact_replay.get("effective_stage_d_candidate_ids"))
    retained_ids = _ids(pg.get("retained_stage_d_candidate_ids"))
    removed_ids = _ids(pg.get("removed_stage_d_candidate_ids"))
    theory_ids = _ids(pg.get("theory_pruned_stage_d_candidate_ids"))
    hard_ids = _ids(pg.get("hard_changed_stage_d_candidate_ids"))
    replacement_ids = _ids(pg.get("replacement_candidate_ids"))
    guarded_ids = _ids(guarded_replay.get("effective_stage_d_candidate_ids"))

    _add(checks, "precision_guard_exact_ids_match_replay", exact_ids == _ids(exact_replay.get("effective_stage_d_candidate_ids")), f"guard={len(exact_ids)} replay={len(_ids(exact_replay.get('effective_stage_d_candidate_ids')))}")
    _add(checks, "precision_guard_retained_subset", retained_ids <= exact_ids)
    _add(checks, "precision_guard_removed_partition", removed_ids == exact_ids - retained_ids, f"removed={len(removed_ids)} expected={len(exact_ids-retained_ids)}")
    _add(checks, "precision_guard_removal_reasons_partition", removed_ids == theory_ids | hard_ids, f"removed={len(removed_ids)} theory={len(theory_ids)} hard={len(hard_ids)}")
    _add(checks, "precision_guard_theory_hard_disjoint", not (theory_ids & hard_ids))
    theory_pruning_enabled = bool(pg.get("theory_pruning_enabled", pgs.get("theory_pruning_enabled", False)))
    _add(checks, "precision_guard_theory_pruning_flag_consistent", theory_pruning_enabled == bool(pgs.get("theory_pruning_enabled", theory_pruning_enabled)))
    if not theory_pruning_enabled:
        _add(checks, "shadow_theory_calibration_does_not_prune", not theory_ids, str(sorted(theory_ids)))
    diagnostic_theory_ids = _ids(pg.get("diagnostic_theory_redundant_stage_d_candidate_ids"))
    _add(checks, "physical_theory_prunes_subset_diagnostics", theory_ids <= diagnostic_theory_ids, f"physical={len(theory_ids)} diagnostic={len(diagnostic_theory_ids)}")
    _add(checks, "guarded_d_effective_partition", guarded_ids == retained_ids | replacement_ids, f"guarded={len(guarded_ids)} retained={len(retained_ids)} replacement={len(replacement_ids)}")
    _add(checks, "replacement_ids_not_exact_d", not (replacement_ids & exact_ids))

    theory_records = [x for x in as_list(pg.get("theory_pruning_records")) if isinstance(x, Mapping)]
    theory_record_ids = {str(x.get("candidate_id", "")) for x in theory_records if str(x.get("candidate_id", ""))}
    _add(checks, "theory_prunes_have_conservative_record", theory_ids <= theory_record_ids)

    audit_records = [x for x in as_list(pg.get("audit_records")) if isinstance(x, Mapping)]
    hard_by_id = {str(x.get("parent_candidate_id", "")): x for x in audit_records if str(x.get("parent_candidate_id", ""))}
    _add(checks, "hard_changes_have_audit_record", hard_ids <= set(hard_by_id))
    all_selected_replacements: set[str] = set()
    all_certified_replacement_trials: set[str] = set()
    invalid_removals: set[str] = set()
    bad_uncertain_removals: List[str] = []
    for parent_id in hard_ids:
        rec = as_mapping(hard_by_id.get(parent_id))
        decision = str(rec.get("decision", ""))
        if decision.startswith("REPLACE_WITH_"):
            rids = _ids(rec.get("selected_replacement_candidate_ids"))
            rid = str(rec.get("selected_replacement_candidate_id", ""))
            if rid:
                rids.add(rid)
            all_selected_replacements |= rids
            accepted_trials = _accepted_trial_ids([x for x in as_list(rec.get("replacement_trials")) if isinstance(x, Mapping)])
            all_certified_replacement_trials |= accepted_trials
            if not rids or not rids <= accepted_trials:
                bad_uncertain_removals.append(parent_id)
        elif decision == "REMOVE_EXPLICITLY_INVALID_PARENT":
            parent_trial = as_mapping(rec.get("parent_trial"))
            pi = as_mapping(parent_trial.get("proof_impact"))
            if str(parent_trial.get("status", "")) == "INVALID" or bool(as_list(pi.get("explicit_invalid_new_goals"))):
                invalid_removals.add(parent_id)
            else:
                bad_uncertain_removals.append(parent_id)
        else:
            bad_uncertain_removals.append(parent_id)
    _add(checks, "hard_removal_never_based_on_uncertainty", not bad_uncertain_removals, str(bad_uncertain_removals))
    _add(checks, "selected_replacements_match_report", all_selected_replacements == replacement_ids, f"audit={sorted(all_selected_replacements)} report={sorted(replacement_ids)}")
    _add(checks, "replacement_wp_witnesses", replacement_ids <= all_certified_replacement_trials, f"replacement={len(replacement_ids)} certified={len(all_certified_replacement_trials)}")
    _add(checks, "precision_guard_clause_boundary", all(str(as_mapping(hard_by_id.get(x)).get("parent_clause_kind", "")).upper() in {"ENSURES", "ASSIGNS"} for x in hard_ids))

    # LLM accounting is allowed in both E0 and residual RPCA, but neither is trust.
    pg_llm = int(summary.get("precision_guard_llm_calls", pgs.get("num_llm_calls", 0)) or 0)
    residual_llm = int(summary.get("residual_abduction_llm_calls", 0) or 0)
    total_llm = int(summary.get("num_llm_calls", 0) or 0)
    _add(checks, "llm_call_count_partition", total_llm == pg_llm + residual_llm, f"total={total_llm} guard={pg_llm} residual={residual_llm}")
    _add(checks, "llm_used_matches_count", bool(summary.get("llm_used", False)) == bool(total_llm > 0))
    targeted_calls = int(summary.get("num_failure_conditioned_llm_calls", pgs.get("num_failure_conditioned_llm_calls", 0)) or 0)
    targeted_targets = int(summary.get("num_failure_repair_target_clauses", pgs.get("num_failure_repair_target_clauses", 0)) or 0)
    _add(checks, "failure_conditioned_llm_calls_partition", 0 <= targeted_calls <= pg_llm, f"targeted={targeted_calls} guard={pg_llm}")
    _add(checks, "failure_repair_target_count_nonnegative", targeted_targets >= 0, str(targeted_targets))

    # --- Proof authority / residual pipeline ------------------------------------------
    gate = as_mapping(report.get("augmentation_gate"))
    mode = str(gate.get("mode", ""))
    _add(checks, "augmentation_gate_policy", str(gate.get("policy_version", "")) == TRUST_POLICY_VERSION, str(gate.get("policy_version", "")))
    _add(checks, "augmentation_gate_mode", mode in {
        "GLOBAL_D_DELTA_WITH_INTRINSIC_FALLBACK",
        "COMPARISON_D_DELTA_WITH_INTRINSIC_FALLBACK",
        "INTRINSIC_E_CERTIFICATION_D_AUDIT_UNUSABLE",
        "FOCUSED_FIRST_GLOBAL_PROOF_AUTHORITY_UNUSABLE",
    }, mode)
    _add(checks, "augmentation_gate_passed", bool(gate.get("passed", False)))
    _add(checks, "d_audit_not_hard_gate", gate.get("d_baseline_audit_is_hard_gate") is False)

    residual = as_mapping(report.get("residual_coverage"))
    _add(checks, "residual_map_policy", str(residual.get("policy_version", "")) == RESIDUAL_MAP_POLICY_VERSION, str(residual.get("policy_version", "")))
    semantic = as_mapping(report.get("semantic_gap"))
    _add(checks, "semantic_gap_policy", str(semantic.get("policy_version", "")) == SEMANTIC_GAP_POLICY_VERSION, str(semantic.get("policy_version", "")))
    frontier = as_mapping(report.get("residual_frontier"))
    exact_gap_ids = _ids(frontier.get("exact_d_gap_atom_ids")) or _ids(semantic.get("exact_d_gap_atom_ids"))
    reopened_gap_ids = _ids(frontier.get("precision_guard_reopened_gap_atom_ids")) or _ids(semantic.get("precision_guard_reopened_gap_atom_ids"))
    union_gap_ids = _ids(semantic.get("gap_atom_ids"))
    _add(checks, "residual_frontier_non_shrinking", exact_gap_ids <= union_gap_ids, f"exact={len(exact_gap_ids)} union={len(union_gap_ids)}")
    _add(checks, "precision_guard_reopened_gaps_in_union", reopened_gap_ids <= union_gap_ids, f"reopened={len(reopened_gap_ids)} union={len(union_gap_ids)}")
    _add(checks, "residual_frontier_summary_non_shrinking", bool(summary.get("residual_frontier_non_shrinking", False)))
    _add(checks, "residual_proof_budget_protection_consistent", bool(summary.get("residual_proof_budget_protected", False)) == bool(frontier.get("residual_proof_budget_protected", False)))
    recovery = as_mapping(report.get("candidate_recovery"))
    _add(checks, "candidate_recovery_policy", str(recovery.get("policy_version", "")) == CANDIDATE_RECOVERY_POLICY_VERSION, str(recovery.get("policy_version", "")))
    _add(checks, "candidate_recovery_oracle_unused", recovery.get("oracle_used") is False)

    probes = [x for x in as_list(recovery.get("coalesced_certification_probes")) if isinstance(x, Mapping)]
    _add(checks, "coalesced_probe_count_consistent", int(summary.get("num_coalesced_certification_probes", len(probes)) or 0) == len(probes), f"summary={summary.get('num_coalesced_certification_probes')} actual={len(probes)}")
    _add(checks, "coalesced_probes_have_fallbacks", all(len(_ids(p.get("candidate_ids"))) >= 2 and len(_ids(p.get("coalesced_fallback_unit_ids"))) >= 2 for p in probes))

    cert = as_mapping(report.get("delta_certification"))
    _add(checks, "delta_certification_policy", str(cert.get("policy_version", "")) == AUGMENTATION_POLICY_VERSION, str(cert.get("policy_version", "")))
    _add(checks, "tri_lane_comparison_baseline", str(cert.get("comparison_baseline", "")) == "FOCUSED_FIRST_D_LOCAL_OR_INTRINSIC_IMPLEMENTATION", str(cert.get("comparison_baseline", "")))
    _add(checks, "independent_candidate_certification", cert.get("candidate_units_are_independently_certified") is True)
    accepted = _ids(cert.get("accepted_candidate_ids"))
    global_ids = _ids(cert.get("accepted_global_candidate_ids"))
    comparison_ids = _ids(cert.get("accepted_comparison_candidate_ids"))
    local_ids = _ids(cert.get("accepted_local_context_candidate_ids"))
    _add(checks, "acceptance_grades_disjoint", not (global_ids & comparison_ids) and not (global_ids & local_ids) and not (comparison_ids & local_ids))
    _add(checks, "acceptance_grades_partition", accepted == global_ids | comparison_ids | local_ids, f"accepted={len(accepted)} global={len(global_ids)} comparison={len(comparison_ids)} local={len(local_ids)}")

    trials = [x for x in as_list(cert.get("trials")) if isinstance(x, Mapping)]
    accepted_witnesses: set[str] = set()
    for trial in trials:
        if bool(trial.get("accepted", False)):
            accepted_witnesses |= _ids(trial.get("candidate_ids"))
    _add(checks, "accepted_have_wp_witness", accepted <= accepted_witnesses)
    actual_wp_trials = sum(1 for t in trials if str(t.get("phase", "")) != "ADMISSION")
    _add(checks, "residual_wp_trial_count", int(summary.get("num_wp_trials", -1)) == actual_wp_trials, f"reported={summary.get('num_wp_trials')} actual={actual_wp_trials}")
    _add(checks, "precision_guard_wp_trial_count", int(summary.get("precision_guard_wp_trials", -1)) == int(pgs.get("num_wp_trials", -2)), f"summary={summary.get('precision_guard_wp_trials')} guard={pgs.get('num_wp_trials')}")
    variant_cap = max(1, int(cert.get("max_certified_variants_per_atom", 1) or 1))
    variant_counts = {str(k): int(v or 0) for k, v in as_mapping(cert.get("certified_variant_counts")).items()}
    _add(checks, "certified_variant_cap_respected", all(0 <= v <= variant_cap for v in variant_counts.values()), f"cap={variant_cap} counts={variant_counts}")
    _add(checks, "additional_variant_count", int(summary.get("num_additional_certified_semantic_variants", -1)) == sum(max(0, v-1) for v in variant_counts.values()))

    refinement_counts = {str(k): int(v or 0) for k, v in as_mapping(cert.get("certified_refinement_variant_counts")).items()}
    _add(checks, "certified_semantic_depth_cap_respected", all(0 <= v <= variant_cap for v in refinement_counts.values()), f"cap={variant_cap} counts={refinement_counts}")
    _add(checks, "semantic_depth_certified_count", int(summary.get("num_certified_semantic_depth_refinements", 0) or 0) == sum(refinement_counts.values()))

    demand_variant_counts = {str(k): int(v or 0) for k, v in as_mapping(cert.get("certified_demand_variant_counts")).items()}
    _add(checks, "certified_demand_variant_cap_respected", all(0 <= v <= variant_cap for v in demand_variant_counts.values()), f"cap={variant_cap} counts={demand_variant_counts}")
    _add(checks, "additional_demand_variant_count", int(summary.get("num_additional_certified_demand_variants", 0) or 0) == sum(max(0, v-1) for v in demand_variant_counts.values()))

    zero = as_mapping(report.get("zero_addition_analysis"))
    zero_class = str(summary.get("zero_addition_classification", zero.get("classification", "")))
    budget_useful = bool(summary.get("budget_increase_likely_useful", zero.get("budget_increase_likely_useful", False)))
    _add(checks, "zero_addition_diagnosis_present", bool(zero_class))
    _add(checks, "budget_recommendation_only_when_budget_limited", (not budget_useful) or zero_class == "PROOF_BUDGET_LIMITED", zero_class)
    _add(checks, "zero_addition_expected_consistent", bool(summary.get("zero_addition_expected", zero.get("zero_addition_expected", False))) == (zero_class == "NO_ACTIONABLE_STAGE_E_RESIDUAL"))

    local_ctx = as_mapping(report.get("target_local_context"))
    _add(checks, "local_context_policy", str(local_ctx.get("policy_version", "")) == LOCAL_CONTEXT_POLICY_VERSION, str(local_ctx.get("policy_version", "")))
    _add(checks, "local_context_acceptance_matches", _ids(local_ctx.get("accepted_candidate_ids")) == local_ids)
    scaff = as_mapping(report.get("proof_scaffolding"))
    _add(checks, "scaffold_policy", str(scaff.get("policy_version", "")) == SCAFFOLD_POLICY_VERSION, str(scaff.get("policy_version", "")))
    _add(checks, "scaffolds_excluded_from_metric", scaff.get("proof_only_scaffolds_excluded_from_metric_output") is True)

    # --- Final portfolio is non-contracting relative to guarded D ---------------------
    portfolio = as_mapping(report.get("portfolio_refinement"))
    _add(checks, "portfolio_policy", str(portfolio.get("policy_version", "")) == PORTFOLIO_POLICY_VERSION, str(portfolio.get("policy_version", "")))
    _add(checks, "semantic_role_pruning_flag_consistent", bool(portfolio.get("semantic_role_dominance_pruning_enabled", True)) == bool(summary.get("semantic_role_dominance_pruning_enabled", True)), f"portfolio={portfolio.get('semantic_role_dominance_pruning_enabled')} summary={summary.get('semantic_role_dominance_pruning_enabled')}")
    _add(checks, "exact_d_ablation_artifact_preserved", portfolio.get("baseline_ablation_artifact_preserved") is True and summary.get("stage_d_baseline_artifact_preserved") is True)
    retained_d = _ids(portfolio.get("final_retained_d_ids"))
    novel_e = _ids(portfolio.get("accepted_novel_e_ids"))
    true_novel_e = _ids(portfolio.get("accepted_true_novel_e_ids"))
    interface_refinement_e = _ids(portfolio.get("accepted_interface_refinement_e_ids"))
    equivalent_pruned_e = _ids(portfolio.get("rejected_semantically_equivalent_e_ids"))
    duplicate_pruned_e = _ids(portfolio.get("rejected_duplicate_e_ids"))
    role_dominated_e = _ids(portfolio.get("rejected_role_dominated_e_ids"))
    nonmetric_e = _ids(portfolio.get("certified_nonmetric_e_ids"))
    final_ids = _ids(portfolio.get("final_candidate_ids"))
    _add(checks, "portfolio_guarded_d_non_contracting", retained_d == guarded_ids, f"portfolio_d={len(retained_d)} guarded={len(guarded_ids)}")
    _add(checks, "portfolio_final_partition", final_ids == guarded_ids | novel_e, f"final={len(final_ids)} guarded={len(guarded_ids)} e={len(novel_e)}")
    accounted_certified_e = novel_e | equivalent_pruned_e | duplicate_pruned_e | role_dominated_e | nonmetric_e
    _add(checks, "portfolio_metric_e_subset_certification", novel_e <= accepted, f"portfolio={len(novel_e)} accepted={len(accepted)}")
    _add(checks, "portfolio_pruned_e_subset_certification", (equivalent_pruned_e | duplicate_pruned_e | role_dominated_e | nonmetric_e) <= accepted, f"pruned={len(equivalent_pruned_e | duplicate_pruned_e | role_dominated_e | nonmetric_e)} accepted={len(accepted)}")
    _add(checks, "portfolio_certified_e_accounted", accepted <= accounted_certified_e, f"accepted={len(accepted)} accounted={len(accounted_certified_e)}")
    _add(checks, "portfolio_role_pruned_e_excluded_from_final", not (role_dominated_e & final_ids), f"role_pruned={len(role_dominated_e)}")
    _add(checks, "portfolio_duplicate_e_excluded_from_final", not (duplicate_pruned_e & final_ids), f"duplicates={len(duplicate_pruned_e)}")
    _add(checks, "summary_e_duplicate_pruning_count", int(summary.get("num_stage_e_pruned_semantic_duplicates", len(duplicate_pruned_e)) or 0) == len(duplicate_pruned_e), f"summary={summary.get('num_stage_e_pruned_semantic_duplicates')} actual={len(duplicate_pruned_e)}")
    _add(checks, "summary_e_role_dominance_pruning_count", int(summary.get("num_stage_e_pruned_role_dominated_clauses", len(role_dominated_e)) or 0) == len(role_dominated_e), f"summary={summary.get('num_stage_e_pruned_role_dominated_clauses')} actual={len(role_dominated_e)}")
    _add(checks, "portfolio_novel_refinement_partition", novel_e == true_novel_e | interface_refinement_e and not (true_novel_e & interface_refinement_e))
    _add(checks, "summary_true_novel_count", int(summary.get("num_true_novel_stage_e_additions", len(true_novel_e)) or 0) == len(true_novel_e))
    _add(checks, "summary_interface_refinement_count", int(summary.get("num_certified_semantic_depth_refinements", 0) or 0) >= len(interface_refinement_e))
    _add(checks, "portfolio_guarded_baseline_preserved", portfolio.get("guarded_stage_d_baseline_physically_preserved") is True)

    finalization = as_mapping(report.get("finalization"))
    _add(checks, "finalization_exact_d_artifact_preserved", finalization.get("stage_d_baseline_artifact_preserved") is True)
    _add(checks, "finalization_guarded_d_inclusion_preserved", finalization.get("guarded_stage_d_baseline_inclusion_preserved") is True and summary.get("guarded_stage_d_baseline_inclusion_preserved") is True)
    _add(checks, "final_materialization_guarded_non_contracting", _ids(as_mapping(finalization.get("final_materialization")).get("retained_baseline_candidate_ids")) == guarded_ids)

    _add(checks, "precision_removed_count", int(summary.get("num_stage_d_precision_removed_clauses", -1)) == len(removed_ids))
    _add(checks, "precision_replacement_count", int(summary.get("num_stage_d_precision_replacement_clauses", -1)) == len(replacement_ids))
    _add(checks, "exact_d_count", int(summary.get("num_exact_stage_d_clauses", -1)) == len(exact_ids))
    _add(checks, "effective_d_count", int(summary.get("num_stage_d_effective_clauses", -1)) == len(guarded_ids))
    _add(checks, "metric_added_count", int(summary.get("num_stage_e_added_clauses", -1)) == len(novel_e))
    _add(checks, "final_count", int(summary.get("num_final_effective_candidate_clauses", -1)) == len(final_ids))

    gap_ids = _ids(semantic.get("gap_atom_ids"))
    recoverable_gap_ids = _ids(recovery.get("recoverable_semantic_atom_ids"))
    _add(checks, "semantic_gap_count", int(summary.get("num_semantic_gap_atoms", -1)) == len(gap_ids))
    _add(checks, "semantic_gap_recoverable_count", int(summary.get("num_recoverable_semantic_gap_atoms", -1)) == len(recoverable_gap_ids))

    # --- Output integrity --------------------------------------------------------------
    outputs = as_mapping(report.get("outputs"))
    d_out = as_mapping(outputs.get("stage_d_reconstructed_baseline_c"))
    guarded_out = as_mapping(outputs.get("stage_e_precision_guarded_d_c"))
    e_only = as_mapping(outputs.get("stage_e_delta_only_c"))
    de_out = as_mapping(outputs.get("stage_e_refined_final_c"))
    trusted = as_mapping(outputs.get("trusted_refined_stage_e_c"))
    proof = as_mapping(outputs.get("proof_carrying_witness_c"))
    spec_out = as_mapping(outputs.get("specification_ir"))
    _add(checks, "e_only_never_synthesis_input", e_only.get("used_as_synthesis_input") is False)
    _hash_check(checks, d_out, "exact_d_baseline")
    _hash_check(checks, guarded_out, "guarded_d_baseline")
    _hash_check(checks, e_only, "e_only")
    _hash_check(checks, de_out, "stage_e_refined")
    _hash_check(checks, trusted, "trusted")
    _hash_check(checks, proof, "proof_witness")
    _hash_check(checks, spec_out, "spec_ir")

    # Zero residual additions must still reproduce guarded-D exactly.  If the
    # guard also made no change, all three metric artifacts are byte-identical.
    if not accepted:
        _add(checks, "zero_residual_change_exact_guarded_d", str(guarded_out.get("sha256", "")) == str(de_out.get("sha256", "")), f"guarded={guarded_out.get('sha256')} final={de_out.get('sha256')}")
    if not removed_ids and not replacement_ids:
        _add(checks, "zero_precision_change_exact_d", str(d_out.get("sha256", "")) == str(guarded_out.get("sha256", "")), f"D={d_out.get('sha256')} guarded={guarded_out.get('sha256')}")

    spec_path = str(spec_out.get("path", "") or "")
    if spec_path and Path(spec_path).is_file():
        try:
            spec = load_json(spec_path)
            _add(checks, "spec_schema", str(spec.get("schema_version", "")) == SPEC_SCHEMA_VERSION, str(spec.get("schema_version", "")))
            _add(checks, "spec_preview_unused", spec.get("stage_d_preview_c_used") is False)
            _add(checks, "spec_oracle_unused", spec.get("oracle_used") is False)
            _add(checks, "spec_exact_d_matches", _ids(spec.get("stage_d_baseline_candidate_ids")) == exact_ids)
            _add(checks, "spec_guarded_d_matches", _ids(spec.get("stage_e_guarded_stage_d_candidate_ids")) == guarded_ids)
            _add(checks, "spec_precision_replacements_match", _ids(spec.get("precision_guard_replacement_candidate_ids")) == replacement_ids)
            _add(checks, "spec_precision_removed_match", _ids(spec.get("precision_guard_removed_stage_d_candidate_ids")) == removed_ids)
        except Exception as exc:
            _add(checks, "spec_readable", False, f"{type(exc).__name__}: {exc}")

    return _finish(checks, status)


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--report", required=True)
    ap.add_argument("--out", default="")
    args = ap.parse_args(argv)
    result = validate(load_json(args.report))
    import json
    text = json.dumps(result, ensure_ascii=False, indent=2)
    if args.out:
        Path(args.out).parent.mkdir(parents=True, exist_ok=True)
        Path(args.out).write_text(text + "\n", encoding="utf-8")
    print(text)
    return 0 if result["result"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())

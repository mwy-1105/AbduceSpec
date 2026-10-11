#!/usr/bin/env python3
"""Validate Stage D.3.7 coverage, safe-subset preview, typing, provenance, and runtime accounting."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from typing import Any, Dict, List, Mapping, Sequence

from stage_d_build import (
    IMPLEMENTATION_REVISION,
    LLM_TRIGGER_POLICY_VERSION,
    PIPELINE_ID,
    SCHEMA_VERSION,
    SEMANTIC_COMPLETION_POLICY_VERSION,
    SEMANTIC_PROJECTION_POLICY_VERSION,
    INTERFACE_CLOSURE_POLICY_VERSION,
    PATH_FACET_POLICY_VERSION,
    SELECTION_POLICY_VERSION,
    SAFETY_LOOP_REGION_POLICY_VERSION,
    RETURN_SUMMARY_POLICY_VERSION,
    AGGREGATE_RESULT_POLICY_VERSION,
    LOOP_FRAME_POLICY_VERSION,
)
from stage_d_settings import (
    FULL_TYPE_COMPLETENESS,
    MAX_CANDIDATES_PER_TARGET,
    MAX_CLAUSES_PER_GROUP,
    MAX_GROUPS_PER_TARGET,
)
from stage_d_utils import load_json
from typed_acsl_ir import free_symbols

_DEFERRED_CONSTRAINT_KINDS = {
    "PREDICATE_OPAQUE_EXTERNAL_PRECONDITION",
    "FUNCTION_TERMINATION_PROOF_PARTITION",
    "EXTERNAL_CALL_SEMANTICS",
    "FUNCTION_EXIT_PROOF_INTRINSIC",
}

_COMPLETION_ROLES = {
    "POINTER_MEMORY_SAFETY",
    "FUNCTION_FRAME",
    "RETURN_RELATION",
    "WRITE_RELATION",
    "LOOP_CONTROL_INVARIANT",
    "LOOP_WRITE_INVARIANT",
    "LOOP_FRAME",
    "LOOP_TERMINATION",
}


def validate(report: Mapping[str, Any]) -> Dict[str, Any]:
    checks: List[Dict[str, Any]] = []

    def check(name: str, passed: bool, detail: str = "") -> None:
        checks.append({"name": name, "passed": bool(passed), "detail": detail})

    implementation = report.get("implementation", {})
    generation = report.get("generation", {})
    validation = report.get("input_validation", {})
    summary = report.get("summary", {})
    completion = report.get("semantic_completion", {})
    status = str(report.get("run_status", ""))

    check("schema_version", report.get("schema_version") == SCHEMA_VERSION, str(report.get("schema_version")))
    check("implementation_revision", implementation.get("revision") == IMPLEMENTATION_REVISION, str(implementation.get("revision")))
    check("pipeline_id", implementation.get("pipeline_id") == PIPELINE_ID, str(implementation.get("pipeline_id")))
    check("run_status_known", status in {"COMPLETED", "INPUT_ERROR", "PARTIAL", "INTERNAL_ERROR"}, status)
    check("generation_mode", generation.get("mode") in {"deterministic", "hybrid", "llm"}, str(generation.get("mode")))
    check("semantic_completion_mode", generation.get("semantic_completion_mode") in {"full", "off"}, str(generation.get("semantic_completion_mode")))
    check("semantic_completion_policy", generation.get("semantic_completion_policy") == SEMANTIC_COMPLETION_POLICY_VERSION, str(generation.get("semantic_completion_policy")))
    check("llm_trigger_policy", generation.get("llm_trigger_policy") == LLM_TRIGGER_POLICY_VERSION, str(generation.get("llm_trigger_policy")))
    check("interface_closure_policy", generation.get("interface_closure_policy") == INTERFACE_CLOSURE_POLICY_VERSION, str(generation.get("interface_closure_policy")))
    check("path_facet_policy", generation.get("path_facet_policy") == PATH_FACET_POLICY_VERSION, str(generation.get("path_facet_policy")))
    check("selection_policy", generation.get("selection_policy_version") == SELECTION_POLICY_VERSION, str(generation.get("selection_policy_version")))
    check("safety_loop_region_policy", generation.get("safety_loop_region_policy") == SAFETY_LOOP_REGION_POLICY_VERSION, str(generation.get("safety_loop_region_policy")))
    check("return_summary_policy", generation.get("return_summary_policy") == RETURN_SUMMARY_POLICY_VERSION, str(generation.get("return_summary_policy")))
    check("aggregate_result_policy", generation.get("aggregate_result_policy") == AGGREGATE_RESULT_POLICY_VERSION, str(generation.get("aggregate_result_policy")))
    check("loop_frame_policy", generation.get("loop_frame_policy") == LOOP_FRAME_POLICY_VERSION, str(generation.get("loop_frame_policy")))

    projection = report.get("semantic_projection", {})
    if status == "COMPLETED":
        check("semantic_projection_policy", projection.get("policy_version") == SEMANTIC_PROJECTION_POLICY_VERSION, str(projection.get("policy_version")))
        check("semantic_projection_fail_closed", projection.get("fail_closed") is True)
        check("semantic_projection_features", isinstance(projection.get("features"), list) and bool(projection.get("features")))
        macros = projection.get("transparent_macro_names", [])
        check("semantic_projection_macro_accounting", isinstance(macros, list) and int(projection.get("num_transparent_macros", -1)) == len(macros))

    if status == "INPUT_ERROR":
        failed_gates = [str(name) for name, value in validation.get("checks", {}).items() if not bool(value)]
        check("run_status_completed", False, "INPUT_ERROR")
        check("input_validation_failed", not bool(validation.get("passed", True)), str(failed_gates))
        check("input_error_has_reason", bool(failed_gates or validation.get("error")), str(failed_gates or validation.get("error", "")))
        check("input_error_work_outcome", summary.get("work_outcome") == "INPUT_GATE_FAILED", str(summary.get("work_outcome")))
        check("input_error_not_eligible", summary.get("stage_d_eligible") is False)
        check("input_error_not_previewable", summary.get("preview_materializable") is False)
        check("input_error_preview_unavailable", summary.get("preview_completeness") == "UNAVAILABLE", str(summary.get("preview_completeness")))
        check("input_error_no_target_packs", not report.get("target_packs", []))
        check("input_error_no_candidates", not report.get("candidates", []))
        check("input_error_no_candidate_groups", not report.get("candidate_groups", []))
        check("input_error_no_fallback_requests", not report.get("fallback_requests", []))
        check("input_error_no_llm_execution", int(report.get("llm_execution", {}).get("executed", 0) or 0) == 0)
        diagnostics = report.get("diagnostics", [])
        check("input_error_diagnostic", any(str(item.get("severity", "")).upper() == "ERROR" for item in diagnostics if isinstance(item, Mapping)))
        passed = sum(1 for x in checks if x["passed"])
        failed = len(checks) - passed
        return {"passed": passed, "failed": failed, "ok": False, "checks": checks}

    check("run_status_completed", status == "COMPLETED", status)
    check("input_validation_passed", bool(validation.get("passed", False)))
    input_checks = validation.get("checks", {})
    if isinstance(input_checks, Mapping):
        check("all_input_gates_passed", all(bool(x) for x in input_checks.values()), str([k for k, v in input_checks.items() if not v]))
    quality_checks = validation.get("quality_checks", {})
    if isinstance(quality_checks, Mapping):
        check(
            "input_quality_accounting_consistent",
            bool(validation.get("quality_passed", False)) == all(bool(x) for x in quality_checks.values()),
            {"reported": validation.get("quality_passed"), "failed": [k for k, v in quality_checks.items() if not v]},
        )
    check(
        "stage_d_continuation_eligibility_consistent",
        bool(summary.get("stage_d_continuation_eligible", False)) == (status == "COMPLETED" and bool(validation.get("passed", False))),
        summary.get("stage_d_continuation_eligible"),
    )

    candidates = list(report.get("candidates", []))
    groups = list(report.get("candidate_groups", []))
    packs = list(report.get("target_packs", []))
    constraints = list(report.get("hard_constraints", []))
    candidate_ids = [str(x.get("candidate_id", "")) for x in candidates]
    group_ids = [str(x.get("candidate_group_id", "")) for x in groups]
    pack_ids = [str(x.get("target_pack_id", "")) for x in packs]
    candidate_map = {str(x.get("candidate_id", "")): x for x in candidates}
    pack_map = {str(x.get("target_pack_id", "")): x for x in packs}
    check("candidate_ids_nonempty_unique", (not candidates or all(candidate_ids)) and len(candidate_ids) == len(set(candidate_ids)))
    check("group_ids_nonempty_unique", (not groups or all(group_ids)) and len(group_ids) == len(set(group_ids)))
    check("pack_ids_nonempty_unique", (not packs or all(pack_ids)) and len(pack_ids) == len(set(pack_ids)))

    groups_by_target = Counter(str(x.get("target_pack_id", "")) for x in groups)
    candidates_by_target = Counter(str(x.get("target_pack_id", "")) for x in candidates)
    check("group_budget", all(v <= MAX_GROUPS_PER_TARGET for v in groups_by_target.values()), str(dict(groups_by_target)))
    check("candidate_budget", all(v <= MAX_CANDIDATES_PER_TARGET for v in candidates_by_target.values()), str(dict(candidates_by_target)))

    pack_demand_map = {str(p.get("target_pack_id", "")): set(str(x) for x in p.get("demand_ids", [])) for p in packs}
    stage_c_demand_ids = set().union(*pack_demand_map.values()) if pack_demand_map else set()
    pack_completion_map = {str(p.get("target_pack_id", "")): set(str(x) for x in p.get("completion_slot_ids", [])) for p in packs}

    completion_mode = str(completion.get("mode", generation.get("semantic_completion_mode", "off")))
    slots = list(completion.get("slots", [])) if completion_mode == "full" else []
    slot_ids = [str(x.get("completion_slot_id", "")) for x in slots]
    check("completion_slot_ids_unique", (not slot_ids or all(slot_ids)) and len(slot_ids) == len(set(slot_ids)))
    slot_map = {str(x.get("completion_slot_id", "")): x for x in slots}
    for index, slot in enumerate(slots):
        sid = str(slot.get("completion_slot_id", ""))
        role = str(slot.get("completion_role", ""))
        prefix = f"completion[{index}]/{sid}"
        check(prefix + "/role_known", role in _COMPLETION_ROLES, role)
        if role in {"POINTER_MEMORY_SAFETY", "RETURN_RELATION", "WRITE_RELATION", "LOOP_CONTROL_INVARIANT", "LOOP_WRITE_INVARIANT", "LOOP_TERMINATION"}:
            check(prefix + "/subject_nonempty", bool(str(slot.get("subject", "")).strip()))
    required_all = {sid for sid, x in slot_map.items() if x.get("required", False)}
    preexisting_required = {sid for sid, x in slot_map.items() if x.get("required", False) and x.get("preexisting_annotation_ids", [])}
    required_generation = required_all - preexisting_required
    pack_completion_ids = set().union(*pack_completion_map.values()) if pack_completion_map else set()
    check("completion_pack_references", pack_completion_ids <= required_generation, str(sorted(pack_completion_ids - required_generation)))
    check("completion_required_slots_have_packs", required_generation <= pack_completion_ids, str(sorted(required_generation - pack_completion_ids)))

    transition_ids_by_pack = {
        str(p.get("target_pack_id", "")): {str(x.get("transition_id", "")) for x in p.get("semantic_transitions", [])}
        for p in packs
    }
    fully_typed = 0
    type_incomplete = 0
    directly_promoted = 0
    for index, candidate in enumerate(candidates):
        cid = str(candidate.get("candidate_id", ""))
        prefix = f"candidate[{index}]/{cid}"
        pack_id = str(candidate.get("target_pack_id", ""))
        static = candidate.get("static_checks", {})
        check(prefix + "/pack_reference", pack_id in pack_map)
        check(prefix + "/uncertified", candidate.get("certification_state") == "UNCERTIFIED")
        check(prefix + "/status_enum", candidate.get("status") in {"STATICALLY_ADMISSIBLE", "BLOCKED"})
        check(prefix + "/rendered_nonempty", bool(str(candidate.get("rendered_acsl", ""))))
        check(prefix + "/clause_kind", candidate.get("clause_kind") in {"REQUIRES", "ENSURES", "ASSIGNS", "LOOP_INVARIANT", "LOOP_ASSIGNS", "LOOP_VARIANT"}, str(candidate.get("clause_kind")))
        expected = "STATICALLY_ADMISSIBLE" if static.get("passed") else "BLOCKED"
        check(prefix + "/status_matches_static", candidate.get("status") == expected)
        if candidate.get("clause_kind") not in {"ASSIGNS", "LOOP_ASSIGNS"}:
            check(prefix + "/free_symbol_accounting", sorted(static.get("free_symbols", [])) == sorted(free_symbols(candidate.get("typed_ir", {}))))
        source_demands = set(str(x) for x in candidate.get("source_demand_ids", []))
        supported = set(str(x) for x in candidate.get("supported_demand_ids", []))
        check(prefix + "/source_demand_references", source_demands <= stage_c_demand_ids, str(sorted(source_demands - stage_c_demand_ids)))
        check(prefix + "/supported_demand_references", supported <= source_demands and supported <= pack_demand_map.get(pack_id, set()), str(sorted(supported - source_demands)))
        candidate_completion = set(str(x) for x in candidate.get("covered_completion_slot_ids", []) if str(x))
        check(prefix + "/completion_references", candidate_completion <= pack_completion_map.get(pack_id, set()), str(sorted(candidate_completion - pack_completion_map.get(pack_id, set()))))
        transitions = set(str(x) for x in candidate.get("source_transition_ids", []) if str(x))
        check(prefix + "/transition_references", transitions <= transition_ids_by_pack.get(pack_id, set()), str(sorted(transitions - transition_ids_by_pack.get(pack_id, set()))))
        completeness = float(static.get("type_completeness", 0.0))
        if candidate.get("status") == "STATICALLY_ADMISSIBLE" and completeness >= FULL_TYPE_COMPLETENESS:
            fully_typed += 1
        if completeness < FULL_TYPE_COMPLETENESS:
            type_incomplete += 1
        if candidate.get("metadata", {}).get("direct_instance_observation_promotion", False):
            directly_promoted += 1
        if candidate.get("status") == "STATICALLY_ADMISSIBLE":
            check(prefix + "/no_static_failures", not static.get("failures", []), str(static.get("failures", [])))

    covered_demands: set[str] = set()
    covered_completion: set[str] = set()
    demand_coverage_by_pack: Dict[str, set[str]] = defaultdict(set)
    objective_complete_packs: set[str] = set()
    incomplete_groups = 0
    incomplete_typed_group_clauses: List[str] = []
    for index, group in enumerate(groups):
        gid = str(group.get("candidate_group_id", ""))
        prefix = f"group[{index}]/{gid}"
        pack_id = str(group.get("target_pack_id", ""))
        clause_ids = [str(x) for x in group.get("clause_ids", [])]
        complete = bool(group.get("group_complete", False))
        check(prefix + "/pack_reference", pack_id in pack_map)
        check(prefix + "/clause_count_budget", 0 < len(clause_ids) <= MAX_CLAUSES_PER_GROUP)
        check(prefix + "/clause_references", all(x in candidate_map for x in clause_ids))
        check(prefix + "/clause_pack_consistency", all(str(candidate_map.get(x, {}).get("target_pack_id", "")) == pack_id for x in clause_ids))
        check(prefix + "/complete_has_no_omissions", complete == (len(group.get("omitted_clause_ids", [])) == 0))
        if not complete:
            incomplete_groups += 1
        expected = "STATICALLY_ADMISSIBLE" if complete and all(candidate_map.get(x, {}).get("status") == "STATICALLY_ADMISSIBLE" for x in clause_ids) else "BLOCKED"
        check(prefix + "/status_matches_clauses", group.get("status") == expected)
        check(prefix + "/uncertified", group.get("certification_state") == "UNCERTIFIED")
        source = set(str(x) for x in group.get("source_demand_ids", []))
        covered = set(str(x) for x in group.get("covered_demand_ids", []))
        check(prefix + "/demand_references", covered <= source and source <= pack_demand_map.get(pack_id, set()), str(sorted((covered - source) | (source - pack_demand_map.get(pack_id, set())))))
        declared_completion = set(str(x) for x in group.get("covered_completion_slot_ids", []))
        check(prefix + "/completion_references", declared_completion <= pack_completion_map.get(pack_id, set()), str(sorted(declared_completion - pack_completion_map.get(pack_id, set()))))
        pack_objective_demands = pack_demand_map.get(pack_id, set())
        pack_objective_completion = pack_completion_map.get(pack_id, set())
        expected_objective_complete = (
            pack_objective_demands <= covered
            and pack_objective_completion <= declared_completion
        )
        check(prefix + "/objective_complete_consistent", bool(group.get("objective_complete", False)) == expected_objective_complete, str(group.get("objective_complete")))
        ranking = group.get("ranking", {}) if isinstance(group.get("ranking", {}), Mapping) else {}
        check(prefix + "/selection_policy_recorded", ranking.get("selection_policy_version") == SELECTION_POLICY_VERSION, str(ranking.get("selection_policy_version")))
        clause_supported = set(str(did) for cid in clause_ids for did in candidate_map.get(cid, {}).get("supported_demand_ids", []))
        if str(group.get("coverage_basis", "")) == "CLAUSE_SEMANTIC_SUPPORT":
            check(prefix + "/semantic_coverage_exact", covered == clause_supported, str(sorted(covered ^ clause_supported)))
        if group.get("status") == "STATICALLY_ADMISSIBLE":
            covered_demands.update(covered)
            covered_completion.update(declared_completion)
            demand_coverage_by_pack[pack_id].update(covered)
            if expected_objective_complete and (pack_objective_demands or pack_objective_completion):
                objective_complete_packs.add(pack_id)
            for cid in clause_ids:
                if float(candidate_map[cid].get("static_checks", {}).get("type_completeness", 0.0)) < FULL_TYPE_COMPLETENESS:
                    incomplete_typed_group_clauses.append(cid)

    demand_packs = {pid: demands for pid, demands in pack_demand_map.items() if demands}
    covered_targets = {pid for pid, demands in demand_packs.items() if demands <= demand_coverage_by_pack.get(pid, set())}
    expected_demand_coverage = 1.0 if not stage_c_demand_ids else len(covered_demands & stage_c_demand_ids) / len(stage_c_demand_ids)
    expected_target_coverage = 1.0 if not demand_packs else len(covered_targets) / len(demand_packs)
    # New reports must never rank an objective-incomplete group ahead of an
    # admissible objective-complete alternative for the same target pack.
    groups_by_target: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
    for group in report.get("candidate_groups", []) or []:
        if isinstance(group, Mapping) and group.get("status") == "STATICALLY_ADMISSIBLE" and bool(group.get("group_complete", False)):
            groups_by_target[str(group.get("target_pack_id", ""))].append(group)
    complete_first_violations: List[str] = []
    for target_id, target_groups in groups_by_target.items():
        complete = [g for g in target_groups if bool(g.get("objective_complete", False))]
        if not complete:
            continue
        best = min(target_groups, key=lambda g: int(g.get("rank_within_target", 10**9) or 10**9))
        if not bool(best.get("objective_complete", False)):
            complete_first_violations.append(target_id)
    check("objective_complete_first_ranking", not complete_first_violations, str(sorted(complete_first_violations)))

    generated_completion_covered = covered_completion & required_generation
    total_completion_covered = generated_completion_covered | preexisting_required
    expected_completion_generation_coverage = 1.0 if not required_generation else len(generated_completion_covered) / len(required_generation)
    expected_semantic_completion_coverage = 1.0 if not required_all else len(total_completion_covered) / len(required_all)
    objective_pack_ids = {
        pid for pid in pack_map
        if pack_demand_map.get(pid, set()) or pack_completion_map.get(pid, set())
    }
    expected_objective_pack_coverage = 1.0 if not objective_pack_ids else len(objective_complete_packs & objective_pack_ids) / len(objective_pack_ids)

    check("completion_summary_policy", completion.get("policy") in {SEMANTIC_COMPLETION_POLICY_VERSION, "CONTRACT_SLOT_COVERAGE_FROM_STAGE_B"}, str(completion.get("policy")))
    check("completion_summary_required_count", int(completion.get("num_required_slots", -1)) == len(required_all))
    check("completion_summary_generation_count", int(completion.get("num_required_generation_slots", -1)) == len(required_generation))
    check("completion_summary_uncovered_count", int(completion.get("num_uncovered_required_slots", -1)) == len(required_all - total_completion_covered))
    check("completion_summary_coverage", abs(float(completion.get("coverage", -1)) - expected_semantic_completion_coverage) < 1e-12)

    check("summary_candidate_count", int(summary.get("num_candidates", -1)) == len(candidates))
    check("summary_group_count", int(summary.get("num_candidate_groups", -1)) == len(groups))
    check("summary_target_count", int(summary.get("num_target_packs", -1)) == len(packs))
    check("summary_proof_demand_count", int(summary.get("num_proof_demand_targets", -1)) == len(stage_c_demand_ids))
    check("summary_completion_target_count", int(summary.get("num_completion_generation_slots", -1)) == len(required_generation))
    check("summary_generation_target_count", int(summary.get("num_generation_targets", -1)) == len(stage_c_demand_ids) + len(required_generation))
    check("summary_demand_coverage", abs(float(summary.get("demand_candidate_coverage", -1)) - expected_demand_coverage) < 1e-12)
    check("summary_target_coverage", abs(float(summary.get("target_candidate_coverage", -1)) - expected_target_coverage) < 1e-12)
    check("summary_objective_pack_coverage", abs(float(summary.get("objective_pack_coverage", -1)) - expected_objective_pack_coverage) < 1e-12)
    check("summary_objective_pack_count", int(summary.get("num_objective_packs", -1)) == len(objective_pack_ids))
    check("summary_objective_complete_pack_count", int(summary.get("num_objective_complete_packs", -1)) == len(objective_complete_packs & objective_pack_ids))
    check("summary_incomplete_objective_pack_count", int(summary.get("num_incomplete_objective_packs", -1)) == len(objective_pack_ids - objective_complete_packs))
    check("summary_completion_generation_coverage", abs(float(summary.get("completion_generation_coverage", -1)) - expected_completion_generation_coverage) < 1e-12)
    check("summary_semantic_completion_coverage", abs(float(summary.get("semantic_completion_coverage", -1)) - expected_semantic_completion_coverage) < 1e-12)
    check("summary_typed_coverage", abs(float(summary.get("typed_candidate_coverage", -1)) - (1.0 if not candidates else fully_typed / len(candidates))) < 1e-12)
    check("summary_type_incomplete", int(summary.get("num_type_incomplete_candidates", -1)) == type_incomplete)
    check("summary_incomplete_groups", int(summary.get("num_incomplete_groups", -1)) == incomplete_groups)
    check("summary_uncovered_demands", int(summary.get("num_uncovered_demands", -1)) == len(stage_c_demand_ids - covered_demands))
    check("summary_uncovered_completion", int(summary.get("num_uncovered_completion_slots", -1)) == len(required_generation - covered_completion))
    check("all_candidates_uncertified", bool(summary.get("all_candidates_uncertified", False)) and all(x.get("certification_state") == "UNCERTIFIED" for x in candidates))
    check("no_direct_instance_promotions", directly_promoted == 0 and int(summary.get("num_instance_observations_directly_promoted", -1)) == 0)

    deferred_constraints = sum(1 for item in constraints if str(item.get("kind", "")) in _DEFERRED_CONSTRAINT_KINDS)
    check("summary_hard_constraint_count", int(summary.get("num_hard_constraints", -1)) == len(constraints))
    check("summary_deferred_constraint_count", int(summary.get("num_deferred_non_generation_constraints", -1)) == deferred_constraints)

    fallback_requests = list(report.get("fallback_requests", []))
    llm_execution = report.get("llm_execution", {})
    executed = int(llm_execution.get("executed", 0) or 0)
    check("summary_fallback_request_count", int(summary.get("num_fallback_requests", -1)) == len(fallback_requests))
    check("summary_llm_execution_count", int(summary.get("num_llm_executed_requests", -1)) == executed)
    check("summary_llm_triggered", bool(summary.get("llm_triggered", False)) == (executed > 0))
    llm_failures = int(llm_execution.get("failures", 0) or 0)
    failed_requests = [x for x in fallback_requests if x.get("status") == "FAILED"]
    check("llm_failed_request_count", len(failed_requests) == llm_failures, f"failed_requests={len(failed_requests)} failures={llm_failures}")
    check("summary_llm_failure_count", int(summary.get("num_llm_failures", llm_failures)) == llm_failures)
    if "llm_failure_codes" in summary:
        check("summary_llm_failure_codes", dict(summary.get("llm_failure_codes", {}) or {}) == dict(llm_execution.get("failure_codes", {}) or {}))
    for index, request in enumerate(failed_requests):
        check(f"llm_failed_request/{index}/error_code", bool(str(request.get("error_code", ""))))
        check(f"llm_failed_request/{index}/failure_stage", bool(str(request.get("failure_stage", ""))))
    circuit_open = bool(llm_execution.get("circuit_opened", False))
    circuit_requests = [x for x in fallback_requests if x.get("status") == "BACKEND_CIRCUIT_OPEN"]
    check("llm_circuit_skipped_count", len(circuit_requests) == int(llm_execution.get("circuit_skipped_requests", 0) or 0))
    if circuit_open:
        check("llm_circuit_has_failure_code", bool(str(llm_execution.get("circuit_failure_code", ""))))
    if "llm_backend_circuit_opened" in summary:
        check("summary_llm_circuit_open", bool(summary.get("llm_backend_circuit_opened", False)) == circuit_open)
        check("summary_llm_circuit_code", str(summary.get("llm_backend_circuit_failure_code", "")) == str(llm_execution.get("circuit_failure_code", "")))
        check("summary_llm_circuit_skipped", int(summary.get("llm_backend_circuit_skipped_requests", 0) or 0) == len(circuit_requests))
    preflight = llm_execution.get("preflight", {})
    if isinstance(preflight, Mapping) and preflight.get("ok") is False:
        check("llm_preflight_failure_executes_no_requests", executed == 0)
        check("llm_preflight_failure_marks_requests", all(x.get("status") == "BACKEND_UNAVAILABLE" for x in fallback_requests))

    llm_total_duration = float(llm_execution.get("total_duration_seconds", 0.0) or 0.0)
    llm_backend_duration = float(llm_execution.get("backend_duration_seconds", 0.0) or 0.0)
    llm_average_duration = float(llm_execution.get("average_request_duration_seconds", 0.0) or 0.0)
    llm_max_duration = float(llm_execution.get("max_request_duration_seconds", 0.0) or 0.0)
    runtime_total = float(summary.get("runtime_total_seconds", report.get("duration_seconds", 0.0)) or 0.0)
    check("runtime_total_nonnegative", runtime_total >= 0.0, str(runtime_total))
    check("report_duration_nonnegative", float(report.get("duration_seconds", 0.0) or 0.0) >= 0.0)
    check("runtime_total_matches_report", abs(runtime_total - float(report.get("duration_seconds", 0.0) or 0.0)) < 1e-6)
    check("llm_runtime_nonnegative", llm_total_duration >= 0.0 and llm_backend_duration >= 0.0 and llm_average_duration >= 0.0 and llm_max_duration >= 0.0)
    check("llm_backend_not_over_total", llm_backend_duration <= llm_total_duration + 1e-6, f"backend={llm_backend_duration} total={llm_total_duration}")
    expected_avg = (llm_total_duration / executed) if executed else 0.0
    check("llm_average_consistent", abs(llm_average_duration - expected_avg) < 1e-6, f"reported={llm_average_duration} expected={expected_avg}")
    check("summary_llm_runtime_total", abs(float(summary.get("llm_total_duration_seconds", -1.0)) - llm_total_duration) < 1e-6)
    check("summary_llm_backend_runtime", abs(float(summary.get("llm_backend_duration_seconds", -1.0)) - llm_backend_duration) < 1e-6)
    check("summary_llm_average_runtime", abs(float(summary.get("llm_average_request_duration_seconds", -1.0)) - llm_average_duration) < 1e-6)
    check("summary_llm_max_runtime", abs(float(summary.get("llm_max_request_duration_seconds", -1.0)) - llm_max_duration) < 1e-6)
    non_llm = float(summary.get("non_llm_estimated_seconds", -1.0))
    check("summary_non_llm_runtime", non_llm >= 0.0 and abs(non_llm - max(0.0, runtime_total - llm_total_duration)) < 1e-5, str(non_llm))
    expected_fraction = 0.0 if runtime_total <= 0.0 else llm_total_duration / runtime_total
    check("summary_llm_runtime_fraction", abs(float(summary.get("llm_runtime_fraction", -1.0)) - expected_fraction) < 1e-6)
    runtime_requests = [x for x in fallback_requests if x.get("status") in {"COMPLETED", "NO_ADMISSIBLE_OUTPUT", "FAILED"}]
    request_runtime_values = [float(x.get("runtime", {}).get("duration_seconds", 0.0) or 0.0) for x in runtime_requests]
    check("llm_request_runtime_count", len(runtime_requests) == executed, f"runtime_requests={len(runtime_requests)} executed={executed}")
    check("llm_request_runtime_sum", abs(sum(request_runtime_values) - llm_total_duration) < 1e-5, f"sum={sum(request_runtime_values)} total={llm_total_duration}")

    total_objectives = len(stage_c_demand_ids) + len(required_generation)
    if executed > 0:
        check("llm_triggered_has_no_skip_reason", not str(summary.get("llm_skip_reason", "")), str(summary.get("llm_skip_reason", "")))
    elif total_objectives == 0:
        check("llm_zero_target_skip_reason", summary.get("llm_skip_reason") == "NO_GENERATION_TARGETS", str(summary.get("llm_skip_reason")))
    elif generation.get("mode") == "deterministic":
        check("llm_deterministic_skip_reason", summary.get("llm_skip_reason") == "GENERATION_MODE_DETERMINISTIC", str(summary.get("llm_skip_reason")))
    elif not fallback_requests and generation.get("mode") == "hybrid":
        check("llm_covered_skip_reason", summary.get("llm_skip_reason") == "DETERMINISTIC_COVERAGE_COMPLETE", str(summary.get("llm_skip_reason")))
    elif fallback_requests and generation.get("llm_backend") == "none":
        check("llm_backend_disabled_skip_reason", summary.get("llm_skip_reason") == "LLM_BACKEND_DISABLED", str(summary.get("llm_skip_reason")))

    previewable_pack_ids = {
        str(group.get("target_pack_id", ""))
        for group in groups
        if group.get("status") == "STATICALLY_ADMISSIBLE"
        and group.get("group_complete", True)
        and group.get("clause_ids", [])
    }
    expected_preview_materializable = (
        status == "COMPLETED"
        and bool(validation.get("passed", False))
        and directly_promoted == 0
        and (
            not objective_pack_ids
            or bool(previewable_pack_ids)
        )
    )
    check(
        "preview_materializable_consistent",
        bool(summary.get("preview_materializable", False)) == expected_preview_materializable,
        str(summary.get("preview_materializable")),
    )
    expected_preview_completeness = (
        "COMPLETE" if bool(summary.get("stage_d_eligible", False))
        else "PARTIAL" if expected_preview_materializable
        else "UNAVAILABLE"
    )
    # stage_d_eligible is validated immediately below; the completeness field
    # may therefore be checked again after the exact expected eligibility is
    # known.
    check(
        "previewable_pack_count",
        int(summary.get("num_previewable_packs", -1)) == len(previewable_pack_ids),
        str(summary.get("num_previewable_packs")),
    )

    expected_eligible = (
        status == "COMPLETED"
        and validation.get("passed", False)
        and validation.get("quality_passed", False)
        and expected_demand_coverage == 1.0
        and expected_target_coverage == 1.0
        and expected_completion_generation_coverage == 1.0
        and expected_semantic_completion_coverage == 1.0
        and expected_objective_pack_coverage == 1.0
        and directly_promoted == 0
        and int(summary.get("num_budget_exhaustions", 1)) == 0
        and not incomplete_typed_group_clauses
    )
    check("stage_d_eligibility_consistent", bool(summary.get("stage_d_eligible", False)) == expected_eligible)
    expected_preview_completeness = (
        "COMPLETE" if expected_eligible
        else "PARTIAL" if expected_preview_materializable
        else "UNAVAILABLE"
    )
    check(
        "preview_completeness_consistent",
        summary.get("preview_completeness") == expected_preview_completeness,
        str(summary.get("preview_completeness")),
    )
    if total_objectives == 0 and expected_eligible:
        expected_outcome = "NO_GENERATION_TARGETS"
    elif expected_eligible:
        expected_outcome = "COMPLETE_CANDIDATE_ENVELOPE_READY" if completion_mode == "full" else "CANDIDATES_READY"
    elif expected_semantic_completion_coverage < 1.0:
        expected_outcome = "INCOMPLETE_SEMANTIC_COMPLETION"
    elif expected_objective_pack_coverage < 1.0:
        expected_outcome = "INCOMPLETE_CANDIDATE_ENVELOPE"
    else:
        expected_outcome = "INCOMPLETE_CANDIDATE_COVERAGE"
    check("work_outcome_consistent", summary.get("work_outcome") == expected_outcome, str(summary.get("work_outcome")))

    passed = sum(1 for x in checks if x["passed"])
    failed = len(checks) - passed
    return {"passed": passed, "failed": failed, "ok": failed == 0, "checks": checks}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", required=True)
    parser.add_argument("--print", dest="print_report", action="store_true")
    args = parser.parse_args(argv)
    result = validate(load_json(args.report))
    for item in result["checks"]:
        if not item["passed"]:
            detail = f": {item['detail']}" if item.get("detail") else ""
            print(f"[FAIL] {item['name']}{detail}")
    print(f"Stage D validation: passed={result['passed']} failed={result['failed']} ok={result['ok']}")
    if args.print_report:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    return 0 if result["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""AbduceSpec Stage D.3.8: generalized Typed ACSL semantic completion."""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, Mapping, Optional, Sequence

from candidate_generators import CandidateStore, compose_complete_envelope_groups, generate_candidates
from candidate_ranking import rank_groups
from llm_fallback import build_fallback_requests, execute_fallback_requests
from llm_token_usage import token_usage_session, summarize_token_usage, token_summary_fields
from semantic_completion import build_unified_target_packs, plan_completion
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
from stage_d_index import StageDInputs
from stage_d_schema import CandidateStatus, StageDStatus
from stage_d_settings import (
    DEFAULT_GENERATION_MODE,
    DEFAULT_LLM_API_FUNCTION,
    DEFAULT_LLM_BACKEND,
    DEFAULT_LLM_CACHE_DIR,
    DEFAULT_LLM_MAX_REQUESTS,
    DEFAULT_LLM_MAX_CONSECUTIVE_BACKEND_FAILURES,
    DEFAULT_LLM_TIMEOUT_SECONDS,
    DEFAULT_SEMANTIC_COMPLETION,
    FULL_TYPE_COMPLETENESS,
    MAX_GROUPS_PER_TARGET,
)
from stage_d_utils import dump_json, load_json, safe_ratio, sha256_file

_GENERATION_MODES = {"deterministic", "hybrid", "llm"}
_LLM_BACKENDS = {"none", "project_api", "subprocess"}
_COMPLETION_MODES = {"full", "off"}
_DEFERRED_CONSTRAINT_KINDS = {
    "PREDICATE_OPAQUE_EXTERNAL_PRECONDITION",
    "FUNCTION_TERMINATION_PROOF_PARTITION",
    "EXTERNAL_CALL_SEMANTICS",
    "FUNCTION_EXIT_PROOF_INTRINSIC",
}


def _input_descriptor(path: str, report: Mapping[str, Any]) -> Dict[str, Any]:
    target = Path(path)
    return {
        "path": str(target.resolve()),
        "sha256": sha256_file(target),
        "size_bytes": target.stat().st_size,
        "schema_version": report.get("schema_version", ""),
        "pipeline_id": report.get("implementation", {}).get("pipeline_id", ""),
    }


def _generation_descriptor(mode: str, completion_mode: str, llm_config: Mapping[str, Any]) -> Dict[str, Any]:
    return {
        "mode": mode,
        "semantic_completion_mode": completion_mode,
        "semantic_completion_enabled": completion_mode == "full",
        "semantic_completion_policy": SEMANTIC_COMPLETION_POLICY_VERSION,
        "interface_closure_policy": INTERFACE_CLOSURE_POLICY_VERSION,
        "path_facet_policy": PATH_FACET_POLICY_VERSION,
        "selection_policy_version": SELECTION_POLICY_VERSION,
        "safety_loop_region_policy": SAFETY_LOOP_REGION_POLICY_VERSION,
        "return_summary_policy": RETURN_SUMMARY_POLICY_VERSION,
        "aggregate_result_policy": AGGREGATE_RESULT_POLICY_VERSION,
        "loop_frame_policy": LOOP_FRAME_POLICY_VERSION,
        "deterministic_generation_enabled": mode in {"deterministic", "hybrid"},
        "llm_fallback_enabled": mode in {"hybrid", "llm"} and str(llm_config.get("backend", "none")) != "none",
        "llm_trigger_policy": LLM_TRIGGER_POLICY_VERSION,
        "llm_backend": str(llm_config.get("backend", "none")),
        "llm_api_function": str(llm_config.get("api_function", "")),
        "llm_model_label": str(llm_config.get("model_label", "")),
        "llm_timeout_seconds": int(llm_config.get("timeout_seconds", DEFAULT_LLM_TIMEOUT_SECONDS)),
        "llm_max_requests": int(llm_config.get("max_requests", DEFAULT_LLM_MAX_REQUESTS)),
        "llm_cache_dir": str(llm_config.get("cache_dir", DEFAULT_LLM_CACHE_DIR)),
        "runtime_progress_enabled": bool(llm_config.get("runtime_progress", True)),
        "llm_show_dialogue": bool(llm_config.get("show_dialogue", False)),
        "llm_progress_interval_seconds": float(llm_config.get("progress_interval_seconds", 5.0) or 5.0),
        "project_root": str(llm_config.get("project_root", "")),
        "llm_max_consecutive_backend_failures": int(llm_config.get("max_consecutive_backend_failures", 2) or 2),
    }


def _deferred_constraint_count(constraints: Sequence[Mapping[str, Any]]) -> int:
    return sum(1 for item in constraints if str(item.get("kind", "")) in _DEFERRED_CONSTRAINT_KINDS)


def _empty_completion(mode: str) -> Dict[str, Any]:
    return {
        "policy": SEMANTIC_COMPLETION_POLICY_VERSION,
        "mode": mode,
        "slots": [],
        "num_slots": 0,
        "num_required_slots": 0,
        "num_required_generation_slots": 0,
        "num_preexisting_slots": 0,
        "num_not_required_slots": 0,
        "num_candidate_covered_slots": 0,
        "num_uncovered_required_slots": 0,
        "coverage": 1.0 if mode == "off" else 0.0,
    }


def _zero_summary(
    *,
    stage_d_eligible: bool,
    work_outcome: str,
    hard_constraints: Sequence[Mapping[str, Any]] = (),
    analysis_grade: str = "UNKNOWN",
    certification_route_available: bool = False,
    llm_skip_reason: str = "",
) -> Dict[str, Any]:
    return {
        "work_outcome": work_outcome,
        "num_target_packs": 0,
        "num_generation_targets": 0,
        "num_proof_demand_targets": 0,
        "num_completion_generation_slots": 0,
        "num_candidates": 0,
        "num_statically_admissible_candidates": 0,
        "num_blocked_candidates": 0,
        "num_candidate_groups": 0,
        "num_statically_admissible_groups": 0,
        "typed_candidate_coverage": 1.0 if stage_d_eligible else 0.0,
        "demand_candidate_coverage": 1.0 if stage_d_eligible else 0.0,
        "target_candidate_coverage": 1.0 if stage_d_eligible else 0.0,
        "objective_pack_coverage": 1.0 if stage_d_eligible else 0.0,
        "num_objective_packs": 0,
        "num_objective_complete_packs": 0,
        "num_incomplete_objective_packs": 0,
        "semantic_completion_coverage": 1.0 if stage_d_eligible else 0.0,
        "semantic_support_coverage": 1.0 if stage_d_eligible else 0.0,
        "deterministic_demand_coverage": 1.0 if stage_d_eligible else 0.0,
        "deterministic_completion_coverage": 1.0 if stage_d_eligible else 0.0,
        "num_deterministically_covered_demands": 0,
        "num_deterministically_covered_completion_slots": 0,
        "num_uncovered_demands": 0,
        "num_uncovered_completion_slots": 0,
        "num_scope_failures": 0,
        "num_type_incomplete_candidates": 0,
        "num_incomplete_typed_group_clauses": 0,
        "num_residual_call_failures": 0,
        "num_instance_observation_demands": 0,
        "num_instance_observations_directly_promoted": 0,
        "num_budget_exhaustions": 0,
        "num_suppressed_candidates": 0,
        "num_incomplete_groups": 0,
        "num_fallback_requests": 0,
        "num_pending_fallback_requests": 0,
        "num_llm_executed_requests": 0,
        "num_llm_accepted_groups": 0,
        "num_llm_failures": 0,
        "llm_failure_codes": {},
        "llm_backend_circuit_opened": False,
        "llm_backend_circuit_failure_code": "",
        "llm_backend_circuit_skipped_requests": 0,
        "llm_triggered": False,
        "llm_skip_reason": llm_skip_reason,
        "num_hard_constraints": len(hard_constraints),
        "num_deferred_non_generation_constraints": _deferred_constraint_count(hard_constraints),
        "num_diagnostics": 0,
        "analysis_grade": analysis_grade,
        "certification_route_available": bool(certification_route_available),
        "all_candidates_uncertified": True,
        "preview_materializable": False,
        "preview_completeness": "UNAVAILABLE",
        "num_previewable_packs": 0,
        "runtime_total_seconds": 0.0,
        "llm_total_duration_seconds": 0.0,
        "llm_backend_duration_seconds": 0.0,
        "llm_average_request_duration_seconds": 0.0,
        "llm_max_request_duration_seconds": 0.0,
        "non_llm_estimated_seconds": 0.0,
        "llm_runtime_fraction": 0.0,
        "stage_d_continuation_eligible": False,
        "stage_d_eligible": bool(stage_d_eligible),
    }


def _empty_report(
    *,
    module_name: str,
    status: str,
    inputs_desc: Mapping[str, Any],
    validation: Mapping[str, Any],
    generation: Mapping[str, Any],
    message: str,
    started: float,
    hard_constraints: Sequence[Mapping[str, Any]] = (),
) -> Dict[str, Any]:
    analysis_grade = str(validation.get("analysis_grade", "UNKNOWN"))
    certification_route = bool(validation.get("certification_route_available", False))
    return {
        "schema_version": SCHEMA_VERSION,
        "implementation": {
            "revision": IMPLEMENTATION_REVISION,
            "pipeline_id": PIPELINE_ID,
            "stage_d_path": str(Path(__file__).resolve()),
        },
        "module_name": module_name,
        "run_status": status,
        "generation": dict(generation),
        "inputs": dict(inputs_desc),
        "input_validation": dict(validation),
        "semantic_completion": _empty_completion(str(generation.get("semantic_completion_mode", "off"))),
        "target_packs": [],
        "candidates": [],
        "candidate_groups": [],
        "hard_constraints": [dict(x) for x in hard_constraints],
        "fallback_requests": [],
        "llm_execution": {
            "backend": str(generation.get("llm_backend", "none")),
            "executed": 0,
            "accepted_groups": 0,
            "accepted_clauses": 0,
            "failures": 0,
            "cache_hits": 0,
            "total_duration_seconds": 0.0,
            "backend_duration_seconds": 0.0,
            "average_request_duration_seconds": 0.0,
            "max_request_duration_seconds": 0.0,
        },
        "diagnostics": [{
            "code": "INPUT_BUILD_FAILED" if status == StageDStatus.INPUT_ERROR.value else "INTERNAL_ERROR",
            "severity": "ERROR",
            "message": message,
        }],
        "summary": _zero_summary(
            stage_d_eligible=False,
            work_outcome="INPUT_GATE_FAILED" if status == StageDStatus.INPUT_ERROR.value else "INTERNAL_ERROR",
            hard_constraints=hard_constraints,
            analysis_grade=analysis_grade,
            certification_route_available=certification_route,
            llm_skip_reason="INPUT_GATE_FAILED" if status == StageDStatus.INPUT_ERROR.value else "INTERNAL_ERROR",
        ),
        "duration_seconds": time.perf_counter() - started,
    }


def _llm_skip_reason(
    *,
    mode: str,
    backend: str,
    num_objectives: int,
    fallback_requests: Sequence[Mapping[str, Any]],
    executed: int,
    llm_execution: Optional[Mapping[str, Any]] = None,
) -> str:
    if num_objectives == 0:
        return "NO_GENERATION_TARGETS"
    if mode == "deterministic":
        return "GENERATION_MODE_DETERMINISTIC"
    if not fallback_requests:
        return "DETERMINISTIC_COVERAGE_COMPLETE" if mode == "hybrid" else "NO_FALLBACK_REQUESTS"
    if backend == "none":
        return "LLM_BACKEND_DISABLED"
    execution = dict(llm_execution or {})
    preflight = execution.get("preflight", {})
    if isinstance(preflight, Mapping) and preflight.get("ok") is False:
        return "LLM_BACKEND_PREFLIGHT_FAILED"
    if executed > 0:
        return ""
    return "LLM_NOT_EXECUTED"


def _finalize_completion(plan: Mapping[str, Any], covered_generation_slots: set[str], *, mode: str) -> Dict[str, Any]:
    if mode == "off":
        return _empty_completion("off")
    slots = []
    required_all: set[str] = set()
    required_generation: set[str] = set()
    preexisting_required: set[str] = set()
    for raw in plan.get("slots", []):
        item = dict(raw)
        slot_id = str(item.get("completion_slot_id", ""))
        required = bool(item.get("required", False))
        preexisting = bool(item.get("preexisting_annotation_ids", []))
        if required:
            required_all.add(slot_id)
        if required and preexisting:
            preexisting_required.add(slot_id)
            item["completion_state"] = "COVERED_PREEXISTING_SOURCE_CONTRACT"
        elif required and slot_id in covered_generation_slots:
            required_generation.add(slot_id)
            item["completion_state"] = "COVERED_BY_UNCERTIFIED_CANDIDATE"
        elif required:
            item["completion_state"] = "UNCOVERED_REQUIRED_SLOT"
        else:
            item["completion_state"] = "NOT_REQUIRED_BY_EXTRACTED_SEMANTICS"
        slots.append(item)
    total_covered = preexisting_required | required_generation
    return {
        "policy": SEMANTIC_COMPLETION_POLICY_VERSION,
        "mode": mode,
        "slots": slots,
        "num_slots": len(slots),
        "num_required_slots": len(required_all),
        "num_required_generation_slots": sum(1 for x in plan.get("slots", []) if x.get("required") and not x.get("preexisting_annotation_ids")),
        "num_preexisting_slots": sum(1 for x in slots if x.get("preexisting_annotation_ids")),
        "num_not_required_slots": sum(1 for x in slots if not x.get("required")),
        "num_candidate_covered_slots": len(required_generation),
        "num_uncovered_required_slots": len(required_all - total_covered),
        "coverage": safe_ratio(len(total_covered), len(required_all)),
    }


def run_stage_d(
    *,
    source_file: str,
    stage_b_report_path: str,
    stage_c_report_path: str,
    module_name: str = "",
    generation_mode: str = DEFAULT_GENERATION_MODE,
    semantic_completion: str = DEFAULT_SEMANTIC_COMPLETION,
    llm_backend: str = DEFAULT_LLM_BACKEND,
    llm_api_function: str = DEFAULT_LLM_API_FUNCTION,
    llm_command: str = "",
    llm_model_label: str = "",
    llm_timeout_seconds: int = DEFAULT_LLM_TIMEOUT_SECONDS,
    llm_max_requests: int = DEFAULT_LLM_MAX_REQUESTS,
    llm_cache_dir: str = DEFAULT_LLM_CACHE_DIR,
    runtime_progress: bool = True,
    llm_show_dialogue: bool = False,
    llm_progress_interval_seconds: float = 5.0,
    project_root: str = ".",
    llm_max_consecutive_backend_failures: int = DEFAULT_LLM_MAX_CONSECUTIVE_BACKEND_FAILURES,
) -> Dict[str, Any]:
    started = time.perf_counter()
    mode = str(generation_mode or DEFAULT_GENERATION_MODE).lower()
    completion_mode = str(semantic_completion or DEFAULT_SEMANTIC_COMPLETION).lower()
    backend = str(llm_backend or DEFAULT_LLM_BACKEND).lower()
    llm_config = {
        "backend": backend,
        "api_function": llm_api_function,
        "command": llm_command,
        "model_label": llm_model_label,
        "timeout_seconds": llm_timeout_seconds,
        "max_requests": llm_max_requests,
        "cache_dir": llm_cache_dir,
        "runtime_progress": bool(runtime_progress),
        "show_dialogue": bool(llm_show_dialogue),
        "progress_interval_seconds": max(0.05, float(llm_progress_interval_seconds or 5.0)),
        "stage_started_perf": started,
        "project_root": str(Path(project_root or ".").resolve()),
        "max_consecutive_backend_failures": max(
            1,
            int(llm_max_consecutive_backend_failures or DEFAULT_LLM_MAX_CONSECUTIVE_BACKEND_FAILURES),
        ),
    }
    generation = _generation_descriptor(mode, completion_mode, llm_config)
    stage_b = load_json(stage_b_report_path)
    stage_c = load_json(stage_c_report_path)
    stage_b_desc = _input_descriptor(stage_b_report_path, stage_b)
    stage_c_desc = _input_descriptor(stage_c_report_path, stage_c)
    inputs_desc = {
        "source_file": {"path": str(Path(source_file).resolve())},
        "stage_b": stage_b_desc,
        "stage_c": stage_c_desc,
    }
    hard_constraints = list(stage_c.get("hard_constraints", []))

    def progress(message: str) -> None:
        if runtime_progress:
            print(f"[Stage D][runtime] {message}", file=sys.stderr, flush=True)

    progress(
        f"START module={module_name or stage_c.get('module_name', '') or '?'} "
        f"mode={mode} completion={completion_mode} backend={backend}"
    )

    if mode not in _GENERATION_MODES or backend not in _LLM_BACKENDS or completion_mode not in _COMPLETION_MODES:
        return _empty_report(
            module_name=module_name or str(stage_c.get("module_name", "")),
            status=StageDStatus.INPUT_ERROR.value,
            inputs_desc=inputs_desc,
            validation={"passed": False},
            generation=generation,
            message=f"invalid generation/completion/backend mode: {mode}/{completion_mode}/{backend}",
            started=started,
            hard_constraints=hard_constraints,
        )
    try:
        inputs = StageDInputs.build(
            stage_b,
            stage_c,
            source_file,
            requested_module=module_name,
            stage_b_report_sha256=str(stage_b_desc.get("sha256", "")),
        )
    except Exception as exc:
        return _empty_report(
            module_name=module_name or str(stage_c.get("module_name", "")),
            status=StageDStatus.INPUT_ERROR.value,
            inputs_desc=inputs_desc,
            validation={"passed": False, "error": f"{type(exc).__name__}: {exc}"},
            generation=generation,
            message=str(exc),
            started=started,
            hard_constraints=hard_constraints,
        )
    inputs_desc["source_file"] = {
        "path": inputs.source_path,
        "sha256": inputs.source_sha256,
        "size_bytes": Path(inputs.source_path).stat().st_size,
    }
    if not inputs.validation.get("passed", False):
        return _empty_report(
            module_name=inputs.module_name,
            status=StageDStatus.INPUT_ERROR.value,
            inputs_desc=inputs_desc,
            validation=inputs.validation,
            generation=generation,
            message="one or more Stage D input gates failed",
            started=started,
            hard_constraints=hard_constraints,
        )

    completion_plan = plan_completion(inputs) if completion_mode == "full" else _empty_completion("off")
    packs = build_unified_target_packs(inputs, completion_plan, semantic_completion=completion_mode == "full")
    progress(
        f"planning complete elapsed={time.perf_counter() - started:.2f}s "
        f"packs={len(packs)} completion_slots={len(completion_plan.get('slots', []))}"
    )

    all_demand_ids = {
        str(x.get("demand_id", ""))
        for x in stage_c.get("demands", [])
        if x.get("synthesis_eligible", False) and str(x.get("demand_id", ""))
    }
    generation_completion_ids = {
        str(x.get("completion_slot_id", ""))
        for x in completion_plan.get("slots", [])
        if x.get("required", False) and not x.get("preexisting_annotation_ids", []) and str(x.get("completion_slot_id", ""))
    } if completion_mode == "full" else set()

    store = generate_candidates(inputs, packs) if mode in {"deterministic", "hybrid"} else CandidateStore(inputs)
    initial_groups = rank_groups(store.groups, store.clauses)
    initial_admissible_groups = [
        g for g in initial_groups
        if g.get("status") == CandidateStatus.STATICALLY_ADMISSIBLE.value and g.get("group_complete", True)
    ]
    initial_covered_demands = {
        str(x) for group in initial_admissible_groups for x in group.get("covered_demand_ids", []) if str(x)
    }
    initial_covered_completion = {
        str(x) for group in initial_admissible_groups for x in group.get("covered_completion_slot_ids", []) if str(x)
    }
    deterministic_covered_demands = initial_covered_demands & all_demand_ids
    deterministic_covered_completion = initial_covered_completion & generation_completion_ids

    fallback_requests = build_fallback_requests(
        packs,
        initial_covered_demands,
        initial_covered_completion,
        generation_mode=mode,
        semantics=store.semantics,
        types=inputs.types,
    )
    llm_execution: Dict[str, Any] = {
        "backend": backend,
        "executed": 0,
        "accepted_groups": 0,
        "accepted_clauses": 0,
        "failures": 0,
        "cache_hits": 0,
        "total_duration_seconds": 0.0,
        "backend_duration_seconds": 0.0,
        "average_request_duration_seconds": 0.0,
        "max_request_duration_seconds": 0.0,
        "preflight": {},
        "failure_codes": {},
        "circuit_opened": False,
        "circuit_failure_code": "",
        "circuit_skipped_requests": 0,
    }
    progress(
        f"deterministic generation complete elapsed={time.perf_counter() - started:.2f}s "
        f"candidates={len(store.clauses)} groups={len(store.groups)} "
        f"fallback_requests={len(fallback_requests)}"
    )
    if mode in {"hybrid", "llm"} and fallback_requests and backend != "none":
        llm_execution = execute_fallback_requests(
            fallback_requests,
            store=store,
            pack_by_id={str(x.get("target_pack_id", "")): x for x in packs},
            config=llm_config,
        )
    progress(
        f"LLM phase complete elapsed={time.perf_counter() - started:.2f}s "
        f"executed={llm_execution.get('executed', 0)} "
        f"llm_time={float(llm_execution.get('total_duration_seconds', 0.0) or 0.0):.2f}s"
    )

    # A complete Stage-D target must have at least one directly materializable
    # group.  Coverage spread over mutually independent alternatives is not a
    # complete candidate envelope.  Compose only complementary, disjoint
    # objective groups and then rank again.
    precomposition_ranked = rank_groups(store.groups, store.clauses)
    compose_complete_envelope_groups(store, packs, precomposition_ranked)
    ranked_groups = rank_groups(store.groups, store.clauses)
    candidates = sorted(store.clauses.values(), key=lambda x: str(x.get("candidate_id", "")))
    admissible_candidates = [x for x in candidates if x.get("status") == CandidateStatus.STATICALLY_ADMISSIBLE.value]
    blocked_candidates = [x for x in candidates if x.get("status") == CandidateStatus.BLOCKED.value]
    admissible_groups = [
        x for x in ranked_groups
        if x.get("status") == CandidateStatus.STATICALLY_ADMISSIBLE.value and x.get("group_complete", True)
    ]
    covered_demands = {
        str(did) for group in admissible_groups for did in group.get("covered_demand_ids", []) if str(did)
    }
    covered_completion = {
        str(cid) for group in admissible_groups for cid in group.get("covered_completion_slot_ids", []) if str(cid)
    }

    # Demand target-pack coverage remains separately visible from completion.
    pack_demand_map = {
        str(p.get("target_pack_id", "")): set(str(x) for x in p.get("demand_ids", []))
        for p in packs if p.get("demand_ids", [])
    }
    group_coverage_by_pack: Dict[str, set[str]] = {pid: set() for pid in pack_demand_map}
    for group in admissible_groups:
        group_coverage_by_pack.setdefault(str(group.get("target_pack_id", "")), set()).update(str(x) for x in group.get("covered_demand_ids", []))
    covered_targets = {pid for pid, demands in pack_demand_map.items() if demands <= group_coverage_by_pack.get(pid, set())}

    objective_pack_map = {
        str(p.get("target_pack_id", "")): (
            {("D", str(x)) for x in p.get("demand_ids", []) if str(x)}
            | {("C", str(x)) for x in p.get("completion_slot_ids", []) if str(x)}
        )
        for p in packs
        if p.get("demand_ids", []) or p.get("completion_slot_ids", [])
    }
    objective_complete_packs = set()
    for group in admissible_groups:
        pid = str(group.get("target_pack_id", ""))
        objectives = objective_pack_map.get(pid, set())
        covered_objectives = (
            {("D", str(x)) for x in group.get("covered_demand_ids", []) if str(x)}
            | {("C", str(x)) for x in group.get("covered_completion_slot_ids", []) if str(x)}
        )
        if objectives and objectives <= covered_objectives:
            objective_complete_packs.add(pid)
    objective_pack_coverage = safe_ratio(len(objective_complete_packs), len(objective_pack_map))

    source_semantic_demands = {
        str(did)
        for candidate in admissible_candidates
        if candidate.get("support_kind") == "SOURCE_DERIVED"
        and candidate.get("clause_kind") in {"ENSURES", "LOOP_VARIANT", "LOOP_INVARIANT", "LOOP_ASSIGNS"}
        for did in candidate.get("supported_demand_ids", [])
    }
    scope_failures = sum(1 for x in blocked_candidates if "FREE_SYMBOL_OUT_OF_INTERFACE_SCOPE" in x.get("static_checks", {}).get("failures", []))
    fully_typed_candidates = [x for x in admissible_candidates if float(x.get("static_checks", {}).get("type_completeness", 0.0)) >= FULL_TYPE_COMPLETENESS]
    type_incomplete_candidates = [x for x in candidates if float(x.get("static_checks", {}).get("type_completeness", 0.0)) < FULL_TYPE_COMPLETENESS]
    residual_call_failures = sum(1 for x in blocked_candidates if "C_CALL_NOT_ALLOWED_IN_ACSL_TERM" in x.get("static_checks", {}).get("failures", []))
    instance_demands = [x for x in stage_c.get("demands", []) if x.get("demand_semantics") == "INSTANCE_OBSERVATION"]
    directly_promoted = [x for x in candidates if x.get("metadata", {}).get("direct_instance_observation_promotion", False)]
    incomplete_groups = [x for x in ranked_groups if not x.get("group_complete", True)]
    budget_exhaustions = len(store.budget_exhausted_target_ids)
    pending_fallback = [x for x in fallback_requests if x.get("status") not in {"COMPLETED", "NO_ADMISSIBLE_OUTPUT"}]
    admissible_group_clause_ids = {cid for group in admissible_groups for cid in group.get("clause_ids", [])}
    incomplete_typed_group_clauses = [
        cid for cid in admissible_group_clause_ids
        if float(store.clauses.get(cid, {}).get("static_checks", {}).get("type_completeness", 0.0)) < FULL_TYPE_COMPLETENESS
    ]
    group_budget_ok = all(
        sum(1 for group in ranked_groups if group.get("target_pack_id") == pack.get("target_pack_id")) <= MAX_GROUPS_PER_TARGET
        for pack in packs
    )

    demand_coverage = safe_ratio(len(covered_demands & all_demand_ids), len(all_demand_ids))
    target_coverage = safe_ratio(len(covered_targets), len(pack_demand_map))
    completion_generation_coverage = safe_ratio(len(covered_completion & generation_completion_ids), len(generation_completion_ids))
    finalized_completion = _finalize_completion(completion_plan, covered_completion, mode=completion_mode)
    semantic_completion_coverage = float(finalized_completion.get("coverage", 1.0))

    stage_d_eligible = (
        inputs.validation.get("passed", False)
        and inputs.validation.get("quality_passed", False)
        and demand_coverage == 1.0
        and target_coverage == 1.0
        and completion_generation_coverage == 1.0
        and semantic_completion_coverage == 1.0
        and objective_pack_coverage == 1.0
        and len(directly_promoted) == 0
        and budget_exhaustions == 0
        # Incomplete/blocked alternatives are diagnostic search residue; they
        # do not invalidate an independently complete admissible envelope.
        and not incomplete_typed_group_clauses
        and group_budget_ok
    )

    # Preview materialization is intentionally weaker than Stage-E handoff
    # eligibility.  It is a *safe subset* view, not a claim that every proof
    # demand or semantic-completion objective has a candidate.  Refusing the
    # entire preview because one LOCAL_ASSERT or residual loop objective is
    # unsupported hides dozens of independently admissible interface clauses
    # and makes diagnostic replay impossible.  Trust is therefore based on the
    # transitive source/report binding and per-clause static admission; omitted
    # packs/demands/slots remain explicit and --require-complete stays strict.
    previewable_pack_ids = {
        str(group.get("target_pack_id", ""))
        for group in admissible_groups
        if group.get("clause_ids")
    }
    all_objective_pack_ids = set(objective_pack_map)
    preview_omitted_pack_ids = sorted(all_objective_pack_ids - previewable_pack_ids)
    preview_uncovered_demand_ids = sorted(all_demand_ids - covered_demands)
    preview_uncovered_completion_slot_ids = sorted(generation_completion_ids - covered_completion)
    preview_materializable = (
        bool(inputs.validation.get("passed", False))
        and len(directly_promoted) == 0
        and (not all_objective_pack_ids or bool(previewable_pack_ids))
    )
    preview_completeness = (
        "COMPLETE" if stage_d_eligible
        else "PARTIAL" if preview_materializable
        else "UNAVAILABLE"
    )
    executed_llm = int(llm_execution.get("executed", 0))
    total_objectives = len(all_demand_ids) + len(generation_completion_ids)
    skip_reason = _llm_skip_reason(
        mode=mode,
        backend=backend,
        num_objectives=total_objectives,
        fallback_requests=fallback_requests,
        executed=executed_llm,
        llm_execution=llm_execution,
    )
    if total_objectives == 0 and stage_d_eligible:
        work_outcome = "NO_GENERATION_TARGETS"
    elif stage_d_eligible:
        work_outcome = "COMPLETE_CANDIDATE_ENVELOPE_READY" if completion_mode == "full" else "CANDIDATES_READY"
    elif semantic_completion_coverage < 1.0:
        work_outcome = "INCOMPLETE_SEMANTIC_COMPLETION"
    elif objective_pack_coverage < 1.0:
        work_outcome = "INCOMPLETE_CANDIDATE_ENVELOPE"
    else:
        work_outcome = "INCOMPLETE_CANDIDATE_COVERAGE"

    summary = {
        "work_outcome": work_outcome,
        "num_target_packs": len(packs),
        "num_generation_targets": total_objectives,
        "num_proof_demand_targets": len(all_demand_ids),
        "num_completion_generation_slots": len(generation_completion_ids),
        "num_candidates": len(candidates),
        "num_statically_admissible_candidates": len(admissible_candidates),
        "num_blocked_candidates": len(blocked_candidates),
        "num_candidate_groups": len(ranked_groups),
        "num_statically_admissible_groups": len(admissible_groups),
        "typed_candidate_coverage": safe_ratio(len(fully_typed_candidates), len(candidates)),
        "demand_candidate_coverage": demand_coverage,
        "target_candidate_coverage": target_coverage,
        "objective_pack_coverage": objective_pack_coverage,
        "num_objective_packs": len(objective_pack_map),
        "num_objective_complete_packs": len(objective_complete_packs),
        "num_incomplete_objective_packs": len(set(objective_pack_map) - objective_complete_packs),
        "semantic_completion_coverage": semantic_completion_coverage,
        "completion_generation_coverage": completion_generation_coverage,
        "semantic_support_coverage": safe_ratio(len(source_semantic_demands & all_demand_ids), len(all_demand_ids)),
        "deterministic_demand_coverage": safe_ratio(len(deterministic_covered_demands), len(all_demand_ids)),
        "deterministic_completion_coverage": safe_ratio(len(deterministic_covered_completion), len(generation_completion_ids)),
        "num_deterministically_covered_demands": len(deterministic_covered_demands),
        "num_deterministically_covered_completion_slots": len(deterministic_covered_completion),
        "num_uncovered_demands": len(all_demand_ids - covered_demands),
        "num_uncovered_completion_slots": len(generation_completion_ids - covered_completion),
        "num_scope_failures": scope_failures,
        "num_type_incomplete_candidates": len(type_incomplete_candidates),
        "num_incomplete_typed_group_clauses": len(incomplete_typed_group_clauses),
        "num_residual_call_failures": residual_call_failures,
        "num_instance_observation_demands": len(instance_demands),
        "num_instance_observations_directly_promoted": len(directly_promoted),
        "num_budget_exhaustions": budget_exhaustions,
        "num_suppressed_candidates": store.suppressed_candidate_count,
        "num_incomplete_groups": len(incomplete_groups),
        "num_fallback_requests": len(fallback_requests),
        "num_pending_fallback_requests": len(pending_fallback),
        "num_llm_executed_requests": executed_llm,
        "num_llm_accepted_groups": int(llm_execution.get("accepted_groups", 0)),
        "num_llm_failures": int(llm_execution.get("failures", 0)),
        "llm_failure_codes": dict(llm_execution.get("failure_codes", {}) or {}),
        "llm_backend_circuit_opened": bool(llm_execution.get("circuit_opened", False)),
        "llm_backend_circuit_failure_code": str(llm_execution.get("circuit_failure_code", "")),
        "llm_backend_circuit_skipped_requests": int(llm_execution.get("circuit_skipped_requests", 0) or 0),
        "llm_triggered": executed_llm > 0,
        "llm_skip_reason": skip_reason,
        "num_hard_constraints": len(hard_constraints),
        "num_deferred_non_generation_constraints": _deferred_constraint_count(hard_constraints),
        "num_diagnostics": len(store.diagnostics),
        "analysis_grade": stage_c.get("summary", {}).get("analysis_grade", "UNKNOWN"),
        "certification_route_available": bool(stage_c.get("summary", {}).get("certification_route_available", False)),
        "all_candidates_uncertified": all(x.get("certification_state") == "UNCERTIFIED" for x in candidates),
        "preview_materializable": preview_materializable,
        "preview_completeness": preview_completeness,
        "num_previewable_packs": len(previewable_pack_ids),
        "num_preview_omitted_packs": len(preview_omitted_pack_ids),
        "preview_omitted_pack_ids": preview_omitted_pack_ids,
        "preview_uncovered_demand_ids": preview_uncovered_demand_ids,
        "preview_uncovered_completion_slot_ids": preview_uncovered_completion_slot_ids,
        "stage_d_continuation_eligible": bool(inputs.validation.get("passed", False)),
        "stage_d_eligible": stage_d_eligible,
    }
    total_duration = time.perf_counter() - started
    llm_total_duration = float(llm_execution.get("total_duration_seconds", 0.0) or 0.0)
    summary.update({
        "runtime_total_seconds": total_duration,
        "llm_total_duration_seconds": llm_total_duration,
        "llm_backend_duration_seconds": float(llm_execution.get("backend_duration_seconds", 0.0) or 0.0),
        "llm_average_request_duration_seconds": float(llm_execution.get("average_request_duration_seconds", 0.0) or 0.0),
        "llm_max_request_duration_seconds": float(llm_execution.get("max_request_duration_seconds", 0.0) or 0.0),
        "non_llm_estimated_seconds": max(0.0, total_duration - llm_total_duration),
        "llm_runtime_fraction": safe_ratio(llm_total_duration, total_duration),
    })
    progress(
        f"FINALIZE total={total_duration:.2f}s llm={llm_total_duration:.2f}s "
        f"non_llm~={summary['non_llm_estimated_seconds']:.2f}s "
        f"llm_share={100.0 * summary['llm_runtime_fraction']:.1f}%"
    )
    return {
        "schema_version": SCHEMA_VERSION,
        "implementation": {
            "revision": IMPLEMENTATION_REVISION,
            "pipeline_id": PIPELINE_ID,
            "stage_d_path": str(Path(__file__).resolve()),
        },
        "module_name": inputs.module_name,
        "run_status": StageDStatus.COMPLETED.value,
        "generation": generation,
        "semantic_projection": {
            "policy_version": SEMANTIC_PROJECTION_POLICY_VERSION,
            "transparent_macro_names": store.semantics.transparent_macro_names(),
            "num_transparent_macros": len(store.semantics.transparent_macro_names()),
            "features": [
                "TRANSPARENT_MACRO_NORMALIZATION",
                "COMPILE_TIME_NARROW_STRING_SIZEOF_FOLDING",
                "INTERFACE_CLOSED_LOCAL_STATE_PROJECTION",
                "PATH_IMPLIED_LOCAL_SSA_REUSE",
                "PURE_HELPER_PREDICATE_LOWERING",
                "BOUNDED_EXACT_PATH_FACET_DECOMPOSITION",
                "OBJECTIVE_COMPLETE_FIRST_SELECTION",
                "BOUNDED_BRANCH_PARTITION_LOCAL_JOIN",
                "PATH_CONDITIONED_WRITE_ADDRESS_STABILIZATION",
                "PURE_INTERNAL_SUMMARY_COMPOSITION",
                "AGGREGATE_COMPOUND_LITERAL_PROJECTION",
                "AGGREGATE_CONSTRUCTOR_SUMMARY_COMPOSITION",
                "CONTROL_EXCLUSION_SCAN_HISTORY",
                "LOOP_LOCAL_EFFECT_FRAME",
                "PRELOOP_INITIALIZER_RECOVERY",
                "C_DEFINEDNESS_PRECONDITION_ABDUCTION",
                "STATIC_ARRAY_ACCESS_BOUND_ABDUCTION",
                "VACUOUS_CANDIDATE_SUPPRESSION",
                "NORMALIZED_LLM_RESIDUAL_PACKET_V4",
                "LLM_TEMPORAL_SYNTAX_DISCIPLINE",
                "LLM_COMPLETION_ROLE_CREDIT_GATE",
                "SEMANTIC_TRANSITION_IDENTITY_DEDUP",
                "EQUALITY_DEFAULT_PATH_PARTITION",
                "GOTO_COMMON_EXIT_FAIL_CLOSED",
                "INTERFACE_ROLE_COMPATIBLE_DEMAND_CREDIT",
                "OPTIONAL_POINTER_VALIDITY_DEFERRED",
                "BOUNDED_POINTER_AND_ARRAY_REGION_VALIDITY",
                "TWO_SIDED_LOOP_ENVELOPE_RECOVERY",
                "COUPLED_POINTER_COUNTER_INVARIANTS",
                "REGION_AWARE_LOOP_FRAME",
                "TRANSITIVE_INTERNAL_CALL_LOOP_EFFECTS",
                "LOOP_CARRIED_RETURN_RANGE",
                "FINITE_LITERAL_RETURN_DOMAIN",
                "BOUNDED_POINTER_RETURN_RANGE",
                "BY_VALUE_PARAMETER_LOCALITY",
                "BY_VALUE_AGGREGATE_RESULT_PROJECTION",
                "STALE_LOOP_EXIT_SUMMARY_SUPPRESSION",
                "EXPLICIT_EXTERNAL_SEMANTICS_DEFERRED_INPUT",
            ],
            "fail_closed": True,
        },
        "inputs": inputs_desc,
        "input_validation": inputs.validation,
        "semantic_completion": finalized_completion,
        "target_packs": packs,
        "candidates": candidates,
        "candidate_groups": ranked_groups,
        "hard_constraints": hard_constraints,
        "fallback_requests": fallback_requests,
        "llm_execution": llm_execution,
        "diagnostics": store.diagnostics,
        "summary": summary,
        "duration_seconds": total_duration,
    }


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", metavar="MODULE", help="interactive preset: derive common paths and use project api.py:gpt_request_wrapper with hybrid/full synthesis")
    parser.add_argument("--source-dir", default="./testcases/ccan_verified/common", help="source directory used by --quick")
    parser.add_argument("--output-dir", default="./output", help="report directory used by --quick")
    parser.add_argument("--project-root", default=str(Path(__file__).resolve().parent), help="project root containing api.py for project_api backend")
    parser.add_argument("--file", help="original or Stage-B-trusted analysis-view C source file")
    parser.add_argument("--stage-b-report", help="Stage B.3 JSON report")
    parser.add_argument("--stage-c-report", help="frozen Stage C.3 JSON report")
    parser.add_argument("--module", default="", help="expected module name")
    parser.add_argument("--out", help="output Stage D JSON report")
    parser.add_argument("--generation-mode", choices=sorted(_GENERATION_MODES), default=DEFAULT_GENERATION_MODE)
    parser.add_argument("--semantic-completion", choices=sorted(_COMPLETION_MODES), default=DEFAULT_SEMANTIC_COMPLETION, help="full (default) or off for demand-only ablation")
    parser.add_argument("--llm-backend", choices=sorted(_LLM_BACKENDS), default=DEFAULT_LLM_BACKEND)
    parser.add_argument("--llm-api-function", default=DEFAULT_LLM_API_FUNCTION, help="module:function for project_api backend")
    parser.add_argument("--llm-command", default="", help="subprocess backend command; JSON is sent on stdin")
    parser.add_argument("--llm-model-label", default="", help="cache/provenance label only")
    parser.add_argument("--llm-timeout", type=int, default=DEFAULT_LLM_TIMEOUT_SECONDS)
    parser.add_argument("--llm-max-requests", type=int, default=DEFAULT_LLM_MAX_REQUESTS)
    parser.add_argument("--llm-cache-dir", default=DEFAULT_LLM_CACHE_DIR)
    parser.add_argument("--llm-show-dialogue", action="store_true", help="print the complete system/user prompt and model response for every executed LLM request")
    parser.add_argument("--llm-progress-interval", type=float, default=5.0, help="seconds between liveness messages while waiting for one LLM call")
    parser.add_argument("--llm-max-backend-failures", type=int, default=DEFAULT_LLM_MAX_CONSECUTIVE_BACKEND_FAILURES, help="open the project-api circuit after this many consecutive identical backend failures")
    parser.add_argument("--quiet-runtime", action="store_true", help="suppress Stage-D runtime/progress messages (final summary is still printed)")
    parser.add_argument("--compact", action="store_true", help="write compact JSON")
    parser.add_argument("--strict-exit", action="store_true", help="exit 2 unless Stage D completed under the hard provenance/continuation gate")
    parser.add_argument("--strict-certification-exit", action="store_true", help="exit 2 unless the strict stage_d_eligible readiness gate is true")
    parser.add_argument("--print", dest="print_report", action="store_true", help="print report JSON to stdout")
    parser.add_argument("--version", action="store_true")
    return parser




def _apply_quick_preset(args: argparse.Namespace) -> argparse.Namespace:
    """Resolve the common interactive Stage-D invocation from one module name.

    Explicit path/model tuning arguments still win where meaningful; the preset
    only supplies the project's conventional source/report locations and the
    recommended hybrid/full project-api configuration.
    """
    if not getattr(args, "quick", None):
        return args
    quick_module = str(args.quick).strip()
    if not quick_module:
        raise SystemExit("--quick requires a non-empty module name")
    project_root = Path(args.project_root).resolve()
    source_dir = Path(args.source_dir)
    output_dir = Path(args.output_dir)
    if not source_dir.is_absolute():
        source_dir = project_root / source_dir
    if not output_dir.is_absolute():
        output_dir = project_root / output_dir
    args.module = args.module or quick_module
    args.file = args.file or str(source_dir / f"{quick_module}.c")
    args.stage_b_report = args.stage_b_report or str(output_dir / f"{quick_module}.stageB.json")
    args.stage_c_report = args.stage_c_report or str(output_dir / f"{quick_module}.stageC.json")
    args.out = args.out or str(output_dir / f"{quick_module}.stageD.json")
    args.generation_mode = "hybrid"
    args.semantic_completion = "full"
    args.llm_backend = "project_api"
    args.llm_api_function = "api:gpt_request_wrapper"
    if args.llm_model_label == "":
        args.llm_model_label = "project-api-configured-model"
    if args.llm_max_requests == DEFAULT_LLM_MAX_REQUESTS:
        args.llm_max_requests = 32
    args.llm_show_dialogue = True
    args.compact = True
    return args

def main(argv: Sequence[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    if args.version:
        print(f"revision={IMPLEMENTATION_REVISION}")
        print(f"schema_version={SCHEMA_VERSION}")
        print(f"pipeline_id={PIPELINE_ID}")
        return 0

    args = _apply_quick_preset(args)

    missing = [name for name in ("file", "stage_b_report", "stage_c_report", "out") if not getattr(args, name)]
    if missing:
        raise SystemExit("missing required arguments: " + ", ".join("--" + x.replace("_", "-") for x in missing))
    with token_usage_session() as usage_log:
        report = run_stage_d(
            source_file=args.file,
            stage_b_report_path=args.stage_b_report,
            stage_c_report_path=args.stage_c_report,
            module_name=args.module,
            generation_mode=args.generation_mode,
            semantic_completion=args.semantic_completion,
            llm_backend=args.llm_backend,
            llm_api_function=args.llm_api_function,
            llm_command=args.llm_command,
            llm_model_label=args.llm_model_label,
            llm_timeout_seconds=args.llm_timeout,
            llm_max_requests=args.llm_max_requests,
            llm_cache_dir=args.llm_cache_dir,
            runtime_progress=not args.quiet_runtime,
            llm_show_dialogue=args.llm_show_dialogue,
            llm_progress_interval_seconds=args.llm_progress_interval,
            project_root=args.project_root,
            llm_max_consecutive_backend_failures=args.llm_max_backend_failures,
        )
        usage = summarize_token_usage(
            usage_log,
            reported_calls=max(0, int(report.get("summary", {}).get("num_llm_executed_requests", 0) or 0) - int(report.get("llm_execution", {}).get("cache_hits", 0) or 0)),
            cache_hits=int(report.get("llm_execution", {}).get("cache_hits", 0) or 0),
            backend=args.llm_backend,
        )
    report["llm_token_usage"] = usage
    report.setdefault("summary", {}).update(token_summary_fields(usage))
    dump_json(args.out, report, compact=args.compact)
    if args.print_report:
        json.dump(report, sys.stdout, indent=None if args.compact else 2, ensure_ascii=False)
        print()
    summary = report.get("summary", {})
    if report.get("run_status") == StageDStatus.INPUT_ERROR.value:
        failed_gates = [name for name, passed in report.get("input_validation", {}).get("checks", {}).items() if not passed]
        detail = ",".join(failed_gates) if failed_gates else str(report.get("input_validation", {}).get("error", "input gate failed"))
        print(f"Stage D INPUT_ERROR: work_outcome=INPUT_GATE_FAILED failed_gates={detail} eligible=False")
    else:
        print(
            f"Stage D {report.get('run_status')}: outcome={summary.get('work_outcome', '')} "
            f"packs={summary.get('num_target_packs', 0)} candidates={summary.get('num_candidates', 0)} "
            f"groups={summary.get('num_candidate_groups', 0)} "
            f"demand_coverage={summary.get('demand_candidate_coverage', 0.0):.3f} "
            f"completion_coverage={summary.get('semantic_completion_coverage', 0.0):.3f} "
            f"envelope_coverage={summary.get('objective_pack_coverage', 0.0):.3f} "
            f"llm_requests={summary.get('num_llm_executed_requests', 0)} "
            f"llm_failures={summary.get('num_llm_failures', 0)} "
            f"llm_circuit={summary.get('llm_backend_circuit_failure_code', '') or '-'} "
            f"llm_skip={summary.get('llm_skip_reason', '') or '-'} "
            f"duration={float(summary.get('runtime_total_seconds', report.get('duration_seconds', 0.0)) or 0.0):.2f}s "
            f"llm_time={float(summary.get('llm_total_duration_seconds', 0.0) or 0.0):.2f}s "
            f"llm_share={100.0 * float(summary.get('llm_runtime_fraction', 0.0) or 0.0):.1f}% "
            f"eligible={summary.get('stage_d_eligible', False)}"
        )
    usage_status = usage["status"]
    if usage_status == "EXACT_PROVIDER_REPORTED":
        print(f"Stage D LLM tokens: input={usage['input_tokens']} output={usage['output_tokens']} "
              f"total={usage['total_tokens']} cached_input={usage['known_cached_input_tokens']} "
              f"reasoning_output={usage['known_reasoning_output_tokens']} status={usage_status}")
    else:
        print(f"Stage D LLM tokens: status={usage_status} "
              f"known_input={usage['known_input_tokens']} known_output={usage['known_output_tokens']} "
              f"known_total={usage['known_total_tokens']} "
              f"provider_responses={usage['provider_responses_with_usage']} "
              f"reported_calls={usage['reported_llm_calls']}")
    if args.strict_certification_exit and not summary.get("stage_d_eligible", False):
        return 2
    if args.strict_exit and not summary.get("stage_d_continuation_eligible", False):
        return 2
    return 0 if report.get("run_status") == StageDStatus.COMPLETED.value else 1


if __name__ == "__main__":
    raise SystemExit(main())

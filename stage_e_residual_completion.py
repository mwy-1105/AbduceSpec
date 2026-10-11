"""Post-D certified repair and residual completion for AbduceSpec StageE.12.14.

Pipeline:
  exact selected-D replay -> exact-D WP audit -> proof-failure-conditioned E0
  repair -> guarded D -> residual/demand/canonical expansion -> focused/global
  WP certification -> guarded D + certified E.

A failed selected-D ENSURES is repaired in a parent-excluded proof context.
Targeted LLM rounds receive the failed goal plus source/B/C evidence and, when
needed, verifier feedback from the previous round.  No model output enters the
metric-facing artifacts without independent Stage-A/Frama-C WP certification.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path
import time
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

from stage_e_build import (
    AUGMENTATION_POLICY_VERSION,
    CANDIDATE_RECOVERY_POLICY_VERSION,
    IMPLEMENTATION_REVISION,
    RESIDUAL_MAP_POLICY_VERSION,
    SCAFFOLD_POLICY_VERSION,
    SPEC_SCHEMA_VERSION,
    STAGE_D_BASELINE_REPLAY_POLICY_VERSION,
    SUPPORTED_STAGE_A_SCHEMAS,
    SUPPORTED_STAGE_B_SCHEMAS,
    SUPPORTED_STAGE_B_PIPELINES,
    SUPPORTED_STAGE_C_SCHEMAS,
    SUPPORTED_STAGE_C_PIPELINES,
    SUPPORTED_STAGE_D_SCHEMAS,
    SUPPORTED_STAGE_D_PIPELINES,
    TRUST_POLICY_VERSION,
    OUTER_TIMEOUT_POLICY_VERSION,
    SEMANTIC_GAP_POLICY_VERSION, LOCAL_CONTEXT_POLICY_VERSION,
    PRECISION_GUARD_POLICY_VERSION,
    DEFAULT_MAX_RESIDUAL_UNITS, DEFAULT_MAX_UNITS_PER_FUNCTION,
    DEFAULT_MAX_ALTERNATIVES_PER_ATOM, DEFAULT_MAX_WP_TRIALS,
    DEFAULT_ABDUCTIVE_MAX_CALLS, DEFAULT_ABDUCTIVE_MAX_FUNCTIONS,
    DEFAULT_COALESCED_MAX_PROBES,
    DEFAULT_SEMANTIC_DEPTH_EXPANSION_ENABLED, DEFAULT_MAX_SEMANTIC_DEPTH_UNITS,
    DEFAULT_MAX_SEMANTIC_DEPTH_UNITS_PER_FUNCTION, DEFAULT_PROOF_DIVERSIFIED_ABDUCTION_ENABLED,
    DEFAULT_FAILURE_REPAIR_ROUNDS_PER_CLAUSE, DEFAULT_FAILURE_REPAIR_MAX_TARGET_CLAUSES,
    DEFAULT_PRECISION_GUARD_THEORY_PRUNING,
    DEFAULT_SEMANTIC_ROLE_DOMINANCE_PRUNING,
)
from stage_e_candidate_recovery import build_residual_candidate_units
from stage_e_abductive_synthesis import run_residual_abduction, merge_abduction_into_recovery, ABDUCTION_POLICY_VERSION
from stage_e_evidence_bridge import bridge_report
from stage_e_impact import classify_group_trial
from stage_e_proof_scaffold import synthesize_scaffolds, materialize_proof_witness
from stage_e_precision_guard import run_precision_guard
from stage_e_residual_map import build_residual_map
from stage_e_semantic_gap import build_semantic_gap_map
from stage_e_semantic_equivalence import semantic_key as normalized_semantic_key, baseline_theory_dominates_candidate
from stage_e_portfolio import refine_portfolio, metric_utility_profile, PORTFOLIO_POLICY_VERSION
from stage_e_schema import CertificationStatus
from stage_e_stage_d_replay import (
    replay_stage_d_baseline,
    materialize_stage_d_plus_e,
    materialize_refined_portfolio,
    materialize_stage_e_delta_only,
)
from stage_e_utils import (
    as_list, as_mapping, atomic_write_json, atomic_write_text, load_json,
    sha256_file, sha256_text, sorted_unique, stage_a_certification_eligible,
    stage_a_authoritative_empty, stage_a_report_usable, stage_a_soundness_clear,
    stage_a_scoped_report_usable,
)
from stage_e_wp import (
    BaselineSession, MaterializedBaselineSession, StageAVerifier, probe_stage_a,
    direct_target_postcondition_certificates,
)

COMPONENT_REVISION = "StageE.12.14"
_ACCEPTED = {CertificationStatus.CERTIFIED.value, CertificationStatus.CERTIFIED_WITH_BOUNDARY_ASSUMPTION.value}



def _candidate_is_proof_only_weakening(candidate: Mapping[str, Any]) -> bool:
    """Identify WP-useful consequences that must not masquerade as residual semantics."""
    reform = as_mapping(candidate.get("reformulation"))
    if str(reform.get("entailment_direction", "")).upper() == "PARENT_IMPLIES_CHILD":
        return True
    strategy = str(candidate.get("generation_strategy", "")).upper()
    return strategy.startswith("CERTIFIED_CONSEQUENCE_") or strategy in {
        "PROOF_SHAPE_ENTAILED_CONSEQUENCE",
        "PRECISION_GUARD_ENTAILED_CONSEQUENCE_FALLBACK",
    }


def _unit_is_proof_only_weakening(unit_candidates: Sequence[Mapping[str, Any]]) -> bool:
    return bool(unit_candidates) and all(_candidate_is_proof_only_weakening(c) for c in unit_candidates)

def _input_descriptor(path: str, report: Mapping[str, Any]) -> Dict[str, Any]:
    p = Path(path).resolve()
    return {
        "path": str(p),
        "sha256": sha256_file(str(p)) if p.is_file() else "",
        "schema_version": str(report.get("schema_version", "")),
        "run_status": str(report.get("run_status", "")),
        "module_name": str(report.get("module_name", "")),
        "implementation": dict(as_mapping(report.get("implementation"))),
    }


def validate_inputs(
    *,
    source_file: str,
    stage_a_path: str,
    stage_b_path: str,
    stage_c_path: str,
    stage_d_path: str,
    module_name: str,
    stage_a: Mapping[str, Any],
    stage_b: Mapping[str, Any],
    stage_c: Mapping[str, Any],
    stage_d: Mapping[str, Any],
) -> Dict[str, Any]:
    source = Path(source_file).resolve()
    raw_sha = sha256_file(str(source)) if source.is_file() else ""
    text_sha = sha256_text(source.read_text(encoding="utf-8", errors="replace")) if source.is_file() else ""
    expected_module = module_name or source.stem

    d_inputs = as_mapping(stage_d.get("inputs"))
    d_source = as_mapping(d_inputs.get("source_file"))
    expected_source_hashes = {
        str(d_source.get(k, ""))
        for k in ("sha256", "raw_sha256", "normalized_text_sha256", "text_sha256")
        if str(d_source.get(k, ""))
    }
    source_match = not expected_source_hashes or raw_sha in expected_source_hashes or text_sha in expected_source_hashes

    d_b = as_mapping(d_inputs.get("stage_b")); d_c = as_mapping(d_inputs.get("stage_c"))
    b_hash = sha256_file(stage_b_path) if Path(stage_b_path).is_file() else ""
    c_hash = sha256_file(stage_c_path) if Path(stage_c_path).is_file() else ""
    b_bound = not str(d_b.get("sha256", "")) or str(d_b.get("sha256")) == b_hash
    c_bound = not str(d_c.get("sha256", "")) or str(d_c.get("sha256")) == c_hash

    module_values = []
    for x in (stage_a, stage_b, stage_c, stage_d):
        value = str(x.get("module_name", "") or x.get("module", ""))
        if value:
            module_values.append(value)

    candidates = {
        str(x.get("candidate_id", "")): x
        for x in as_list(stage_d.get("candidates"))
        if isinstance(x, Mapping) and str(x.get("candidate_id", ""))
    }
    groups = [x for x in as_list(stage_d.get("candidate_groups")) if isinstance(x, Mapping)]
    missing_refs = sorted_unique(
        str(cid) for g in groups for cid in as_list(g.get("clause_ids"))
        if str(cid) and str(cid) not in candidates
    )

    a_impl = as_mapping(stage_a.get("implementation")); b_impl = as_mapping(stage_b.get("implementation"))
    c_impl = as_mapping(stage_c.get("implementation")); d_impl = as_mapping(stage_d.get("implementation"))
    a_status = str(stage_a.get("run_status", ""))
    b_status = str(stage_b.get("run_status", ""))
    c_status = str(stage_c.get("run_status", ""))
    d_status = str(stage_d.get("run_status", ""))
    checks = {
        "source_exists": source.is_file(),
        "module_identity_consistent": all(x == expected_module for x in module_values),
        "stage_a_schema_expected": str(stage_a.get("schema_version", "")) in SUPPORTED_STAGE_A_SCHEMAS,
        "stage_b_schema_expected": str(stage_b.get("schema_version", "")) in SUPPORTED_STAGE_B_SCHEMAS,
        "stage_c_schema_expected": str(stage_c.get("schema_version", "")) in SUPPORTED_STAGE_C_SCHEMAS,
        "stage_d_schema_supported": str(stage_d.get("schema_version", "")) in SUPPORTED_STAGE_D_SCHEMAS,
        "stage_b_pipeline_expected": str(b_impl.get("pipeline_id", "")) in SUPPORTED_STAGE_B_PIPELINES,
        "stage_c_pipeline_expected": str(c_impl.get("pipeline_id", "")) in SUPPORTED_STAGE_C_PIPELINES,
        "stage_d_pipeline_supported": str(d_impl.get("pipeline_id", "")) in SUPPORTED_STAGE_D_PIPELINES,
        "stage_a_completed": a_status in {"COMPLETED", "NO_GOALS"},
        "stage_a_authoritative_or_empty": a_status in {"COMPLETED", "NO_GOALS"},
        "stage_b_completed": b_status == "COMPLETED",
        "stage_c_completed": c_status == "COMPLETED",
        "stage_d_completed": d_status == "COMPLETED",
        "source_matches_stage_d_report": source_match,
        "stage_d_bound_to_stage_b_file": b_bound,
        "stage_d_bound_to_stage_c_file": c_bound,
        "candidate_group_references_complete": not missing_refs,
        "candidate_envelope_nonempty": bool(candidates) and bool(groups),
        "stage_d_preview_c_not_required": True,
    }
    # Upstream reports expose slightly different gate keys across frozen minor
    # revisions.  Fail only on an explicit false, not on absent optional fields.
    for label, report in (("stage_b", stage_b), ("stage_c", stage_c), ("stage_d", stage_d)):
        gate = as_mapping(report.get("input_validation"))
        if "passed" in gate:
            checks[f"{label}_input_gate_passed"] = bool(gate.get("passed"))

    return {
        "checks": checks,
        "passed": all(checks.values()),
        "module_name": expected_module,
        "source_raw_sha256": raw_sha,
        "source_text_sha256": text_sha,
        "stage_d_expected_source_hashes": sorted(expected_source_hashes),
        "missing_candidate_references": missing_refs,
        "inputs": {
            "source_file": {"path": str(source), "raw_sha256": raw_sha, "text_sha256": text_sha},
            "stage_a": _input_descriptor(stage_a_path, stage_a),
            "stage_b": _input_descriptor(stage_b_path, stage_b),
            "stage_c": _input_descriptor(stage_c_path, stage_c),
            "stage_d": _input_descriptor(stage_d_path, stage_d),
        },
        "dataflow_boundary": {
            "synthesis_inputs": ["ORIGINAL_C", "STAGE_A_JSON", "STAGE_B_JSON", "STAGE_C_JSON", "STAGE_D_JSON"],
            "stage_d_preview_c_is_input": False,
            "oracle_is_input": False,
        },
    }


@dataclass
class ProofBudget:
    max_trials: int
    max_verifier_seconds: float
    used: int = 0
    verifier_seconds_used: float = 0.0

    def remaining_seconds(self) -> float:
        return max(0.0, float(self.max_verifier_seconds) - float(self.verifier_seconds_used))

    def available(self) -> bool:
        return self.used < self.max_trials and self.remaining_seconds() >= 1.0

    def next(self) -> bool:
        if not self.available():
            return False
        self.used += 1
        return True

    def charge(self, seconds: float) -> None:
        try:
            value = float(seconds or 0.0)
        except (TypeError, ValueError):
            value = 0.0
        if value > 0:
            self.verifier_seconds_used += value


def _stage_a_reference_seconds(report: Mapping[str, Any]) -> float:
    summary = as_mapping(report.get("summary"))
    for value in (summary.get("runtime_total_seconds"), summary.get("total_runtime_seconds"), report.get("duration_seconds")):
        try:
            f = float(value or 0.0)
            if f > 0:
                return f
        except (TypeError, ValueError):
            pass
    return 15.0


def _resolve_budget(report: Mapping[str, Any], requested: float, multiplier: float, floor: float, ceiling: float) -> float:
    if requested < 0:
        return 24.0 * 3600.0
    if requested > 0:
        return float(requested)
    return min(max(_stage_a_reference_seconds(report) * float(multiplier), float(floor)), float(ceiling))


def _adaptive_residual_budget(
    base_seconds: float,
    *,
    requested_seconds: float,
    recovery_summary: Mapping[str, Any],
    ceiling_seconds: float,
) -> Tuple[float, float, str]:
    """Moderately enlarge AUTO proof time only when the residual frontier is large.

    Explicit user budgets are never rewritten.  This is deliberately based only
    on generic frontier size/recoverability, not benchmark names.  It targets
    cases like a large recoverable residual portfolio where E12.2 stopped with
    many scheduled units still untried, while leaving small/inconclusive programs
    unchanged.
    """
    base = max(1.0, float(base_seconds))
    if float(requested_seconds) != 0.0:
        return base, 1.0, "EXPLICIT_BUDGET_UNCHANGED"
    atoms = int(recovery_summary.get("num_recoverable_semantic_atoms", 0) or 0)
    true_novel = int(recovery_summary.get("num_true_novel_units", 0) or 0)
    semantic_frontier = int(recovery_summary.get("num_semantic_frontier_units", 0) or 0)
    all_units = int(recovery_summary.get("num_units", 0) or 0)
    units = max(true_novel, semantic_frontier, all_units)
    factor = 1.0
    reason = "AUTO_BASE_BUDGET"
    # E12.13 allocates extra proof time by *frontier density*: many independent
    # recoverable atoms plus many candidate units indicate breadth that can
    # profit from more WP attempts.  A single semantic family with many variants
    # is deliberately not expanded, preventing low-yield single-family cases
    # from consuming the same budget as broad residual portfolios.
    if atoms >= 10 and units >= 36:
        factor, reason = 2.40, "VERY_DENSE_MULTI_FAMILY_RESIDUAL_FRONTIER"
    elif atoms >= 10 and units >= 28:
        factor, reason = 2.10, "DENSE_MULTI_FAMILY_RESIDUAL_FRONTIER"
    elif atoms >= 10 and units >= 20:
        factor, reason = 1.80, "LARGE_MULTI_FAMILY_RESIDUAL_FRONTIER"
    elif atoms >= 8 and units >= 24:
        factor, reason = 1.60, "LARGE_RECOVERABLE_CANONICAL_FRONTIER"
    elif atoms >= 8 and true_novel >= 12:
        factor, reason = 1.50, "LARGE_RECOVERABLE_RESIDUAL_FRONTIER"
    elif atoms >= 6 and units >= 16:
        factor, reason = 1.55, "MEDIUM_MULTI_FAMILY_RESIDUAL_FRONTIER"
    elif atoms >= 6 and true_novel >= 10:
        factor, reason = 1.35, "MEDIUM_RECOVERABLE_RESIDUAL_FRONTIER"
    ceiling = max(base, float(ceiling_seconds))
    return min(base * factor, ceiling), factor, reason


def _a44_outer_timeout_floor(report: Mapping[str, Any]) -> float:
    """Return a conservative Stage-E outer cap floor for StageA.4.4.

    StageA.4.4 may spend one normal shard attempt and then a bounded proof-rescue
    budget inside the same process.  Stage E must not kill that process before
    Stage A's own fail-closed budget can decide the result.  The values are read
    from the report rather than duplicated as Stage-E constants.  Unknown or
    legacy reports return zero and keep the historical adaptive policy.
    """
    metadata = as_mapping(report.get("metadata"))
    proof_service = as_mapping(metadata.get("proof_service"))
    if str(proof_service.get("policy_version", "")) != "SCOPED_CERTIFICATION_ADAPTIVE_RETRY_V1":
        return 0.0
    retry = as_mapping(proof_service.get("retry_statistics"))
    try:
        base_shard = max(0.0, float(retry.get("base_shard_timeout", 0.0) or 0.0))
        rescue_budget = max(0.0, float(retry.get("run_budget_seconds", 0.0) or 0.0))
        max_shard = max(0.0, float(retry.get("max_shard_timeout", 0.0) or 0.0))
    except (TypeError, ValueError):
        return 0.0
    # One initial shard plus the bounded rescue allowance is the relevant outer
    # process envelope.  ``max_shard`` is a second guard for user-tuned A4.4
    # configurations.  Add only modest frontend/merge/process-cleanup margin.
    return min(480.0, max(base_shard + rescue_budget + 30.0, max_shard + 15.0))


def _per_trial_timeout(*, baseline_report: Mapping[str, Any], requested: float, remaining: float) -> float:
    """Adaptive per-candidate outer ceiling coordinated with Stage-A budgets.

    An explicit user value remains authoritative.  Otherwise the historical
    proof-baseline scaling is retained, but StageA.4.4 reports can raise only
    the *outer process ceiling* enough to let their own bounded retry policy
    finish.  Overall Stage-E ProofBudget and StageAVerifier.process_timeout still
    cap total cost, so this does not create an unbounded proof lane.
    """
    if requested and requested > 0:
        return max(1.0, min(float(requested), remaining))
    ref = _stage_a_reference_seconds(baseline_report)
    historical = max(40.0, 2.35 * ref + 10.0)
    coordinated_floor = _a44_outer_timeout_floor(baseline_report)
    if coordinated_floor > 0.0:
        auto = min(480.0, max(historical, coordinated_floor))
    else:
        # Preserve the established E12.x legacy ceiling for StageA.4.3/unknown
        # proof services.  Only the explicitly identified A4.4 retry service may
        # raise the outer cap.
        auto = min(135.0, historical)
    return max(1.0, min(auto, remaining))


def _genuinely_scoped_abort(trial: Mapping[str, Any]) -> bool:
    """True only when an ABORT came from a real function-scoped proof lane.

    ``LOCAL_D_CONTEXT`` may transparently fall back to a full-TU Stage-A run
    when Stage A lacks function-focus pass-through.  Treating that fallback as
    scoped caused E12.8 to suppress potentially useful intrinsic/D retries after
    a whole-module timeout.  Scope is therefore taken from verifier execution,
    never from the lane label alone.
    """
    if str(trial.get("status", "")) != "ABORTED":
        return False
    execution = as_mapping(trial.get("verifier_execution"))
    if bool(execution.get("focused_verification", False)):
        return True
    mode = str(execution.get("focus_mode", "")).upper()
    return mode not in {"", "UNSCOPED", "UNSCOPED_SAFE_FALLBACK"} and bool(execution.get("wp_function_scope"))


def _semantic_key(candidate: Mapping[str, Any]) -> str:
    return normalized_semantic_key(candidate)


def _candidate_semantic_keys(ids: Iterable[str], candidates: Mapping[str, Mapping[str, Any]]) -> Set[str]:
    return {_semantic_key(candidates[x]) for x in ids if x in candidates and str(candidates[x].get("rendered_acsl", "")).strip()}


def _comparison_grade_delta(impact: Mapping[str, Any]) -> Tuple[bool, str]:
    proof_evidence = int(impact.get("num_solved", 0) or 0) + int(impact.get("num_new_valid", 0) or 0)
    ok = bool(
        impact.get("reports_usable") and impact.get("reports_soundness_clear", False) and impact.get("config_comparable")
        and not impact.get("goal_identity_collisions") and not impact.get("smoke_identity_collisions")
        and not impact.get("explicit_invalid_new_goals") and not impact.get("regressed_baseline_valid_goal_ids")
        and not impact.get("smoke_regressions") and not impact.get("missing_previously_valid_smoke_goals")
        and not impact.get("new_open_non_call_obligations") and not impact.get("new_open_call_preconditions")
        and proof_evidence > 0
    )
    return ok, (
        "D->D+E comparison delta has attributable valid WP evidence and no new regression/open obligation"
        if ok else "D->D+E comparison-grade delta gate not satisfied"
    )


def _composition_regression_clear(impact: Mapping[str, Any]) -> Tuple[bool, str]:
    """Check only that a pre-certified E claim composes without regression.

    Intrinsic truth is supplied independently by StageA.4.4 focused direct
    certification.  This second gate therefore does not require the full-TU
    delta itself to solve a new baseline goal; it requires comparable, usable
    reports and forbids every new/regressed/open/smoke obligation.
    """
    ok = bool(
        impact.get("reports_usable")
        and impact.get("reports_soundness_clear", False)
        and impact.get("config_comparable")
        and not impact.get("goal_identity_collisions")
        and not impact.get("smoke_identity_collisions")
        and not impact.get("explicit_invalid_new_goals")
        and not impact.get("regressed_baseline_valid_goal_ids")
        and not impact.get("smoke_regressions")
        and not impact.get("missing_previously_valid_smoke_goals")
        and not impact.get("new_open_non_call_obligations")
        and not impact.get("new_open_call_preconditions")
    )
    return ok, (
        "Focused intrinsic certificate composes with guarded D without proof regression"
        if ok else "Guarded-D composition regression gate not satisfied"
    )


def _protected_residual_family_key(unit: Mapping[str, Any]) -> str:
    """Return the proof-protected semantic family for one recovery unit.

    E12.9 reserved budget per *candidate unit*.  A single uncovered semantic
    atom can yield many deterministic/LLM/reformulated variants, so counting
    those variants as independent frontier obligations delayed useful scaffold
    retries and starved genuinely different atoms.  The protected frontier is
    now keyed by the semantic obligation itself.  Refinement-only units remain
    opportunistic and do not reserve proof budget ahead of uncovered gaps or
    residual Stage-C demands.
    """
    gaps = sorted({str(x) for x in as_list(unit.get("semantic_gap_atom_ids")) if str(x)})
    if gaps:
        return "GAP:" + "|".join(gaps)
    demands = sorted({str(x) for x in as_list(unit.get("residual_demand_ids")) if str(x)})
    if demands:
        return "DEMAND:" + "|".join(demands)
    return ""


def _semantic_family_first_round(units: Sequence[Mapping[str, Any]]) -> Tuple[List[Mapping[str, Any]], List[str]]:
    """Move one representative of each protected semantic family to the front.

    Relative order is stable both within the first round and within the tail.
    This is deliberately weaker than global reranking: Stage-D/Stage-E candidate
    priorities are preserved, while each independent residual obligation gets
    one direct proof opportunity before variants of an earlier obligation enter
    deeper proof-shape search.
    """
    first: List[Mapping[str, Any]] = []
    tail: List[Mapping[str, Any]] = []
    seen: Set[str] = set()
    first_keys: List[str] = []
    for unit in units:
        key = _protected_residual_family_key(unit)
        if key and key not in seen:
            seen.add(key); first.append(unit); first_keys.append(key)
        else:
            tail.append(unit)
    return first + tail, first_keys


def _should_scaffold(trial: Mapping[str, Any], unit_candidates: Sequence[Mapping[str, Any]]) -> bool:
    if not unit_candidates or not any(str(c.get("clause_kind", "")).upper() == "ENSURES" for c in unit_candidates):
        return False
    status = str(trial.get("status", ""))
    if status in {CertificationStatus.INVALID.value, CertificationStatus.MALFORMED.value}:
        return False
    execution = as_mapping(trial.get("verifier_execution"))
    stdout = str(execution.get("stdout_tail", "")); stderr = str(execution.get("stderr_tail", ""))
    if "ANNOTATION_ERROR" in stdout or "User Error" in stderr:
        return False
    impact = as_mapping(trial.get("proof_impact"))
    return bool(
        execution.get("timed_out")
        or status in {CertificationStatus.INCONCLUSIVE.value, CertificationStatus.ABORTED.value}
        or impact.get("new_open_non_call_obligations")
    )


def _synthetic_group(unit: Mapping[str, Any], unit_candidates: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
    first = unit_candidates[0] if unit_candidates else {}
    return {
        "candidate_group_id": str(unit.get("source_group_id", "") or unit.get("unit_id", "")),
        "target_pack_id": str(unit.get("target_pack_id", "") or first.get("target_pack_id", "")),
        "target_function_id": str(unit.get("target_function_id", "") or first.get("target_function_id", "")),
        "target_function": str(unit.get("target_function", "") or first.get("target_function", "")),
        "target_entity_id": str(first.get("target_entity_id", "")),
        "interface_slot": str(unit.get("interface_slot", "") or first.get("clause_kind", "")),
        "clause_ids": [str(c.get("candidate_id", "")) for c in unit_candidates if str(c.get("candidate_id", ""))],
        "status": "STATICALLY_ADMISSIBLE",
        "certification_state": "UNCERTIFIED",
        "group_complete": True,
    }


def _verify_unit(
    *,
    source_text: str,
    baseline_candidates: Sequence[Mapping[str, Any]],
    accepted_candidates: Sequence[Mapping[str, Any]],
    unit: Mapping[str, Any],
    unit_candidates: Sequence[Mapping[str, Any]],
    loop_hints: Sequence[Mapping[str, Any]],
    assertions: Sequence[Mapping[str, Any]],
    baseline_session: Any,
    comparison_baseline_report: Mapping[str, Any],
    stage_b: Mapping[str, Any],
    budget: ProofBudget,
    label: str,
    phase: str,
    trial_timeout_seconds: float,
    progress: Callable[[str], None],
    proof_lane: str = "D_DELTA",
) -> Dict[str, Any]:
    ids = [str(c.get("candidate_id", "")) for c in unit_candidates if str(c.get("candidate_id", ""))]
    if not budget.next():
        return {
            "label": label, "phase": phase, "unit_id": str(unit.get("unit_id", "")), "candidate_ids": ids,
            "status": "SKIPPED_BUDGET", "accepted": False, "metric_admission_grade": "REJECTED",
            "proof_lane": proof_lane,
            "reason": "Stage-E candidate verifier budget exhausted.",
        }
    timeout = _per_trial_timeout(
        baseline_report=baseline_session.report,
        requested=trial_timeout_seconds,
        remaining=budget.remaining_seconds(),
    )
    proof_text, manifest = materialize_proof_witness(
        source_text,
        interface_candidates=list(baseline_candidates) + list(accepted_candidates) + list(unit_candidates),
        loop_invariants=loop_hints,
        assertions=assertions,
    )
    group = _synthetic_group(unit, unit_candidates)
    progress(
        f"{phase} WP trial={budget.used}/{budget.max_trials} function={unit.get('target_function','?')} "
        f"kind={unit.get('interface_slot','?')} timeout={timeout:.1f}s remaining={budget.remaining_seconds():.1f}s"
    )
    started = time.monotonic()
    try:
        artifact = baseline_session.verify_candidate(proof_text, label=label, timeout_override=timeout)
        duration = float(as_mapping(artifact.execution).get("duration_seconds", 0.0) or 0.0)
        if duration <= 0:
            duration = max(0.0, time.monotonic() - started)
        budget.charge(duration)
        candidate_map = {str(c.get("candidate_id", "")): c for c in unit_candidates if str(c.get("candidate_id", ""))}
        cert = classify_group_trial(
            baseline=comparison_baseline_report,
            candidate_report=artifact.report,
            group=group,
            candidates=candidate_map,
            stage_b=stage_b,
            materialization=manifest,
            verifier_execution=artifact.execution,
        )
        target_certs = direct_target_postcondition_certificates(artifact.report, unit_candidates)
        proof_bearing_ids = [
            str(c.get("candidate_id", "")) for c in unit_candidates
            if str(c.get("clause_kind", "")).upper() == "ENSURES" and str(c.get("candidate_id", ""))
        ]
        direct_group_certified = bool(
            proof_bearing_ids
            and len(proof_bearing_ids) == len(unit_candidates)
            and all(bool(as_mapping(target_certs.get(cid)).get("certified")) for cid in proof_bearing_ids)
        )
        return {
            "label": label,
            "phase": phase,
            "proof_lane": proof_lane,
            "unit_id": str(unit.get("unit_id", "")),
            "candidate_ids": ids,
            "status": str(cert.get("status", "")),
            "accepted": False,
            "metric_admission_grade": "REJECTED",
            "reason": str(cert.get("reason", "")),
            "verifier_report_path": artifact.report_path,
            "verifier_execution": dict(artifact.execution),
            "proof_impact": dict(as_mapping(cert.get("proof_impact"))),
            "direct_target_property_certificates": target_certs,
            "direct_target_group_certified": direct_group_certified,
            "num_direct_target_property_certificates": sum(1 for x in target_certs.values() if bool(as_mapping(x).get("certified"))),
            "materialization": manifest,
            "candidate_report": artifact.report,
        }
    except Exception as exc:
        budget.charge(max(0.0, time.monotonic() - started))
        return {
            "label": label,
            "phase": phase,
            "proof_lane": proof_lane,
            "unit_id": str(unit.get("unit_id", "")),
            "candidate_ids": ids,
            "status": "MATERIALIZATION_OR_VERIFIER_ERROR",
            "accepted": False,
            "metric_admission_grade": "REJECTED",
            "reason": f"{type(exc).__name__}: {exc}",
            "proof_impact": {},
            "materialization": manifest,
        }


def _spec_payload(
    *,
    module_name: str,
    source_file: str,
    baseline_out: str,
    guarded_out: str,
    final_out: str,
    delta_out: str,
    exact_baseline_ids: Sequence[str],
    guarded_baseline_ids: Sequence[str],
    accepted_global: Sequence[str],
    accepted_comparison: Sequence[str],
    candidates: Mapping[str, Mapping[str, Any]],
    residual_map: Mapping[str, Any],
) -> Dict[str, Any]:
    ids = sorted_unique(list(guarded_baseline_ids) + list(accepted_global) + list(accepted_comparison))
    return {
        "schema_version": SPEC_SCHEMA_VERSION,
        "implementation_revision": IMPLEMENTATION_REVISION,
        "module_name": module_name,
        "source_file": str(Path(source_file).resolve()),
        "stage_d_baseline_c": str(Path(baseline_out).resolve()),
        "stage_e_guarded_stage_d_c": str(Path(guarded_out).resolve()),
        "stage_e_delta_only_c": str(Path(delta_out).resolve()),
        "stage_e_refined_final_c": str(Path(final_out).resolve()),
        "stage_d_baseline_candidate_ids": sorted_unique(exact_baseline_ids),
        "stage_e_guarded_stage_d_candidate_ids": sorted_unique(guarded_baseline_ids),
        "stage_e_global_candidate_ids": sorted_unique(accepted_global),
        "stage_e_comparison_candidate_ids": sorted_unique(accepted_comparison),
        "effective_candidate_ids": ids,
        "effective_candidates": [dict(candidates[x]) for x in ids if x in candidates],
        "residual_summary": dict(as_mapping(residual_map.get("summary"))),
        "oracle_used": False,
        "stage_d_preview_c_used": False,
    }


def _ratio(num: int, den: int) -> float:
    return float(num) / float(den) if den else 1.0


def _merge_residual_frontiers(exact: Mapping[str, Any], guarded: Mapping[str, Any]) -> Dict[str, Any]:
    """Union exact-D residual work with holes reopened by Precision Guard.

    Precision calibration must not shrink the search space that ordinary post-D
    Stage E would have seen.  Hard certified D correction may, however, reopen
    demands/completion slots; those are added to the frontier.
    """
    exact_d = {str(x) for x in as_list(exact.get("residual_stage_c_demand_ids")) if str(x)}
    guard_d = {str(x) for x in as_list(guarded.get("residual_stage_c_demand_ids")) if str(x)}
    exact_c = {str(x) for x in as_list(exact.get("residual_completion_slot_ids")) if str(x)}
    guard_c = {str(x) for x in as_list(guarded.get("residual_completion_slot_ids")) if str(x)}
    union_d = exact_d | guard_d
    union_c = exact_c | guard_c

    demand_by_id: Dict[str, Dict[str, Any]] = {}
    for root in (exact, guarded):
        for rec in as_list(root.get("demand_records")):
            if isinstance(rec, Mapping) and str(rec.get("demand_id", "")):
                demand_by_id[str(rec.get("demand_id"))] = dict(rec)
    for did, rec in demand_by_id.items():
        rec["covered_by_stage_d"] = did not in union_d
        rec["residual_frontier_origin"] = (
            "EXACT_D_AND_GUARDED_D" if did in exact_d and did in guard_d
            else "EXACT_D" if did in exact_d else "PRECISION_GUARD_REOPENED"
        ) if did in union_d else "COVERED"

    completion_by_id: Dict[str, Dict[str, Any]] = {}
    for root in (exact, guarded):
        for rec in as_list(root.get("completion_records")):
            if isinstance(rec, Mapping) and str(rec.get("completion_slot_id", "")):
                completion_by_id[str(rec.get("completion_slot_id"))] = dict(rec)
    for sid, rec in completion_by_id.items():
        rec["covered_by_stage_d"] = sid not in union_c
        rec["residual_frontier_origin"] = (
            "EXACT_D_AND_GUARDED_D" if sid in exact_c and sid in guard_c
            else "EXACT_D" if sid in exact_c else "PRECISION_GUARD_REOPENED"
        ) if sid in union_c else "COVERED"

    by_fn: Dict[str, Dict[str, Any]] = {}
    for root in (exact, guarded):
        for raw in as_list(root.get("functions")):
            if not isinstance(raw, Mapping) or not str(raw.get("function", "")):
                continue
            fn = str(raw.get("function"))
            cur = by_fn.setdefault(fn, {
                "function": fn,
                "target_pack_ids": [], "selected_clause_kinds": [],
                "expected_features": [], "selected_features": [],
                "residual_features": [], "residual_demand_ids": [],
                "residual_completion_slot_ids": [],
            })
            for key in ("target_pack_ids", "selected_clause_kinds", "expected_features", "selected_features", "residual_features", "residual_demand_ids", "residual_completion_slot_ids"):
                cur[key] = sorted_unique(list(as_list(cur.get(key))) + list(as_list(raw.get(key))))
    for cur in by_fn.values():
        cur["residual_demand_ids"] = sorted_unique(x for x in as_list(cur.get("residual_demand_ids")) if str(x) in union_d)
        cur["residual_completion_slot_ids"] = sorted_unique(x for x in as_list(cur.get("residual_completion_slot_ids")) if str(x) in union_c)
        cur["has_residual_work"] = bool(cur["residual_features"] or cur["residual_demand_ids"] or cur["residual_completion_slot_ids"])
        cur["residual_weight"] = 4 * len(cur["residual_demand_ids"]) + 3 * len(cur["residual_completion_slot_ids"]) + len(cur["residual_features"])

    num_demands = len(demand_by_id)
    num_completion = len(completion_by_id)
    return {
        "policy_version": RESIDUAL_MAP_POLICY_VERSION,
        "frontier_policy": "NON_SHRINKING_EXACT_D_UNION_PRECISION_GUARD_REOPENED",
        "selected_stage_d_group_ids": sorted_unique(as_list(guarded.get("selected_stage_d_group_ids"))),
        "selected_stage_d_candidate_ids": sorted_unique(as_list(guarded.get("selected_stage_d_candidate_ids"))),
        "covered_stage_c_demand_ids": sorted(set(demand_by_id) - union_d),
        "covered_completion_slot_ids": sorted(set(completion_by_id) - union_c),
        "residual_stage_c_demand_ids": sorted(union_d),
        "residual_completion_slot_ids": sorted(union_c),
        "exact_d_residual_stage_c_demand_ids": sorted(exact_d),
        "guarded_d_residual_stage_c_demand_ids": sorted(guard_d),
        "precision_guard_reopened_stage_c_demand_ids": sorted(guard_d - exact_d),
        "exact_d_residual_completion_slot_ids": sorted(exact_c),
        "guarded_d_residual_completion_slot_ids": sorted(guard_c),
        "precision_guard_reopened_completion_slot_ids": sorted(guard_c - exact_c),
        "selected_objective_incomplete_group_ids": sorted_unique(list(as_list(exact.get("selected_objective_incomplete_group_ids"))) + list(as_list(guarded.get("selected_objective_incomplete_group_ids")))),
        "demand_records": [demand_by_id[x] for x in sorted(demand_by_id)],
        "completion_records": [completion_by_id[x] for x in sorted(completion_by_id)],
        "functions": [by_fn[x] for x in sorted(by_fn)],
        "summary": {
            "num_stage_c_demands": num_demands,
            "num_residual_stage_c_demands": len(union_d),
            "num_completion_slots": num_completion,
            "num_residual_completion_slots": len(union_c),
            "num_functions_with_residual_work": sum(1 for x in by_fn.values() if x.get("has_residual_work")),
            "num_residual_semantic_features": sum(len(as_list(x.get("residual_features"))) for x in by_fn.values()),
            "stage_c_demand_residual_ratio": len(union_d) / num_demands if num_demands else 0.0,
            "completion_residual_ratio": len(union_c) / num_completion if num_completion else 0.0,
            "num_exact_d_residual_stage_c_demands": len(exact_d),
            "num_precision_guard_reopened_stage_c_demands": len(guard_d - exact_d),
            "num_exact_d_residual_completion_slots": len(exact_c),
            "num_precision_guard_reopened_completion_slots": len(guard_c - exact_c),
            "residual_frontier_non_shrinking": exact_d <= union_d and exact_c <= union_c,
        },
        "oracle_used": False,
        "external_stage_d_preview_used": False,
    }


def _merge_semantic_gap_frontiers(exact: Mapping[str, Any], guarded: Mapping[str, Any]) -> Dict[str, Any]:
    """Keep every exact-D gap and additionally reopen gaps created by certified guard changes."""
    exact_gap = {str(x) for x in as_list(exact.get("gap_atom_ids")) if str(x)}
    guard_gap = {str(x) for x in as_list(guarded.get("gap_atom_ids")) if str(x)}
    union_gap = exact_gap | guard_gap
    exact_atoms = {str(x.get("atom_id", "")): dict(x) for x in as_list(exact.get("atoms")) if isinstance(x, Mapping) and str(x.get("atom_id", ""))}
    guard_atoms = {str(x.get("atom_id", "")): dict(x) for x in as_list(guarded.get("atoms")) if isinstance(x, Mapping) and str(x.get("atom_id", ""))}
    all_ids = sorted(set(exact_atoms) | set(guard_atoms))
    records: List[Dict[str, Any]] = []
    for aid in all_ids:
        rec = dict(guard_atoms.get(aid) or exact_atoms.get(aid) or {})
        rec["covered_by_stage_d"] = aid not in union_gap
        rec["residual_frontier_origin"] = (
            "EXACT_D_AND_GUARDED_D" if aid in exact_gap and aid in guard_gap
            else "EXACT_D" if aid in exact_gap else "PRECISION_GUARD_REOPENED"
        ) if aid in union_gap else "COVERED"
        rec["precision_guard_reopened"] = aid in guard_gap and aid not in exact_gap
        rec["exact_d_coverage_basis"] = list(as_list(exact_atoms.get(aid, {}).get("coverage_basis")))
        rec["guarded_d_coverage_basis"] = list(as_list(guard_atoms.get(aid, {}).get("coverage_basis")))
        if aid in union_gap:
            rec["covered_by_candidate_ids"] = []
            rec["coverage_basis"] = []
        records.append(rec)

    analysis: Dict[str, Dict[str, Any]] = {}
    for root in (exact, guarded):
        for raw in as_list(root.get("analysis_only_atoms")):
            if isinstance(raw, Mapping):
                key = str(raw.get("atom_id", "")) or sha256_text(str(raw))[:20]
                analysis[key] = dict(raw)
    covered = sorted(set(all_ids) - union_gap)
    exact_summary = as_mapping(exact.get("summary"))
    guard_summary = as_mapping(guarded.get("summary"))
    return {
        "policy_version": SEMANTIC_GAP_POLICY_VERSION,
        "frontier_policy": "NON_SHRINKING_EXACT_D_GAPS_UNION_PRECISION_GUARD_REOPENED",
        "atoms": records,
        "analysis_only_atoms": list(analysis.values()),
        "atom_ids": all_ids,
        "interface_projectable_atom_ids": all_ids,
        "analysis_only_atom_ids": sorted(analysis),
        "covered_atom_ids": covered,
        "gap_atom_ids": sorted(union_gap),
        "exact_d_gap_atom_ids": sorted(exact_gap),
        "guarded_d_gap_atom_ids": sorted(guard_gap),
        "precision_guard_reopened_gap_atom_ids": sorted(guard_gap - exact_gap),
        "summary": {
            "num_semantic_atoms": len(all_ids),
            "num_interface_projectable_atoms": len(all_ids),
            "num_analysis_only_local_state_atoms": max(int(exact_summary.get("num_analysis_only_local_state_atoms", 0) or 0), int(guard_summary.get("num_analysis_only_local_state_atoms", 0) or 0)),
            "num_analysis_only_stage_d_structural_atoms": max(int(exact_summary.get("num_analysis_only_stage_d_structural_atoms", 0) or 0), int(guard_summary.get("num_analysis_only_stage_d_structural_atoms", 0) or 0)),
            "num_analysis_only_proof_demand_atoms": max(int(exact_summary.get("num_analysis_only_proof_demand_atoms", 0) or 0), int(guard_summary.get("num_analysis_only_proof_demand_atoms", 0) or 0)),
            "num_stage_d_covered_atoms": len(covered),
            "num_semantic_gap_atoms": len(union_gap),
            "num_exact_d_semantic_gap_atoms": len(exact_gap),
            "num_guarded_d_semantic_gap_atoms": len(guard_gap),
            "num_precision_guard_reopened_semantic_gap_atoms": len(guard_gap - exact_gap),
            "residual_frontier_non_shrinking": exact_gap <= union_gap,
        },
        "oracle_used": False,
        "stage_d_preview_c_used": False,
    }


def _classify_zero_addition(
    *,
    accepted_count: int,
    semantic_gap_count: int,
    residual_demand_facet_count: int,
    semantic_depth_unit_count: int = 0,
    unit_count: int,
    pre_wp_rejections: int,
    trials: Sequence[Mapping[str, Any]],
    rejected_units: Sequence[Mapping[str, Any]],
    budget: ProofBudget,
) -> Dict[str, Any]:
    if accepted_count > 0:
        return {"classification":"ADDITIONS_PRESENT","zero_addition_expected":False,"budget_increase_likely_useful":False,"reason":"Stage E certified at least one novel clause."}
    actionable=(max(0,int(semantic_gap_count))+max(0,int(residual_demand_facet_count))+max(0,int(semantic_depth_unit_count)))
    if actionable==0:
        return {"classification":"NO_ACTIONABLE_STAGE_E_RESIDUAL","zero_addition_expected":True,"budget_increase_likely_useful":False,"reason":"No boundary semantic gap, residual Stage-C observation facet, or mechanically exposable Stage-D semantic-depth facet remains for Stage E."}
    if unit_count<=0:
        return {"classification":"RESIDUAL_DISCOVERY_GAP","zero_addition_expected":False,"budget_increase_likely_useful":False,"reason":"Actionable residual semantics exist but no admissible candidate unit reached the proof frontier."}
    proof_trials=[t for t in trials if str(t.get("phase",""))!="ADMISSION"]
    budget_skips=any(str(r.get("status",""))=="SKIPPED_BUDGET" or str(r.get("reason",""))=="BUDGET_EXHAUSTED" for r in rejected_units)
    if budget_skips or (proof_trials and budget.remaining_seconds()<=0.25):
        return {"classification":"PROOF_BUDGET_LIMITED","zero_addition_expected":False,"budget_increase_likely_useful":True,"reason":"Admissible residual candidates remained when the bounded proof budget was exhausted."}
    no_lane = [r for r in rejected_units if str(r.get("status", "")) == "NO_PROOF_LANE"]
    if not proof_trials and no_lane:
        return {"classification":"PROOF_AUTHORITY_UNAVAILABLE","zero_addition_expected":False,"budget_increase_likely_useful":False,"reason":"Scheduled candidates exist, but no trustworthy focused/global proof lane was usable; verifier budget is not the primary bottleneck."}
    if not proof_trials and pre_wp_rejections>0:
        return {"classification":"PRE_WP_ADMISSIBILITY_BOTTLENECK","zero_addition_expected":False,"budget_increase_likely_useful":False,"reason":"Residual candidates were filtered before WP; more verifier budget would not address this bottleneck."}
    if proof_trials:
        return {"classification":"PROOF_INCONCLUSIVE_OR_UNPROVABLE","zero_addition_expected":False,"budget_increase_likely_useful":False,"reason":"Candidates reached WP but none obtained a sound admission grade before the normal frontier completed."}
    return {"classification":"UNRESOLVED_RESIDUAL","zero_addition_expected":False,"budget_increase_likely_useful":False,"reason":"Residual work exists but did not reach a certifiable addition."}


def run_residual_completion(
    *,
    source_file: str,
    stage_a_report_path: str,
    stage_b_report_path: str,
    stage_c_report_path: str,
    stage_d_report_path: str,
    module_name: str,
    baseline_out: str,
    guarded_out: str,
    final_out: str,
    delta_out: str,
    trusted_out: str,
    proof_out: str,
    spec_out: str,
    stage_a_entrypoint: str,
    baseline_mode: str = "auto",
    process_timeout: int = 600,
    cache_dir: str = "",
    use_cache: bool = True,
    max_residual_units: int = DEFAULT_MAX_RESIDUAL_UNITS,
    max_units_per_function: int = DEFAULT_MAX_UNITS_PER_FUNCTION,
    max_alternatives_per_atom: int = DEFAULT_MAX_ALTERNATIVES_PER_ATOM,
    max_scaffold_hints_per_unit: int = 12,
    max_wp_trials: int = DEFAULT_MAX_WP_TRIALS,
    wall_budget_seconds: float = 0.0,
    wp_trial_timeout_seconds: float = 0.0,
    auto_budget_multiplier: float = 10.0,
    auto_budget_floor_seconds: float = 240.0,
    auto_budget_ceiling_seconds: float = 1080.0,
    precision_guard_enabled: bool = True,
    precision_guard_llm_enabled: bool = True,
    precision_guard_max_llm_calls: int = 12,
    precision_guard_max_llm_candidates_per_call: int = 4,
    precision_guard_max_audited_clauses: int = 18,
    precision_guard_max_wp_trials: int = 64,
    precision_guard_risk_threshold: float = 32.0,
    precision_guard_budget_share: float = 0.76,
    precision_guard_budget_ceiling_seconds: float = 480.0,
    precision_guard_failure_repair_rounds_per_clause: int = DEFAULT_FAILURE_REPAIR_ROUNDS_PER_CLAUSE,
    precision_guard_failure_repair_max_target_clauses: int = DEFAULT_FAILURE_REPAIR_MAX_TARGET_CLAUSES,
    precision_guard_theory_pruning: bool = DEFAULT_PRECISION_GUARD_THEORY_PRUNING,
    semantic_role_dominance_pruning: bool = DEFAULT_SEMANTIC_ROLE_DOMINANCE_PRUNING,
    protect_residual_proof_budget: bool = True,
    max_certified_variants_per_atom: int = 3,
    allow_new_requires: bool = False,
    include_stage_d_llm_alternatives: bool = True,
    abductive_llm_enabled: bool = True,
    abductive_api_function: str = "api:gpt_request_wrapper",
    abductive_timeout_seconds: int = 300,
    abductive_max_calls: int = DEFAULT_ABDUCTIVE_MAX_CALLS,
    abductive_rounds_per_function: int = 2,
    abductive_max_candidates_per_call: int = 5,
    abductive_max_functions: int = DEFAULT_ABDUCTIVE_MAX_FUNCTIONS,
    demand_facet_abduction_enabled: bool = True,
    coalesced_certification_enabled: bool = True,
    coalesced_max_batch_size: int = 2,
    coalesced_max_probes: int = DEFAULT_COALESCED_MAX_PROBES,
    semantic_depth_expansion_enabled: bool = DEFAULT_SEMANTIC_DEPTH_EXPANSION_ENABLED,
    max_semantic_depth_units: int = DEFAULT_MAX_SEMANTIC_DEPTH_UNITS,
    max_semantic_depth_units_per_function: int = DEFAULT_MAX_SEMANTIC_DEPTH_UNITS_PER_FUNCTION,
    proof_diversified_abduction_enabled: bool = DEFAULT_PROOF_DIVERSIFIED_ABDUCTION_ENABLED,
    runtime_progress: bool = True,
) -> Dict[str, Any]:
    """Run baseline-tolerant residual completion.

    The reconstructed Stage-D baseline remains the immutable metric/ablation
    lower bound.  Its Stage-A run is an *audit*, not a hard synthesis gate.
    Candidate truth can be certified either relative to a usable D baseline or
    intrinsically against the original implementation.
    """
    started = time.monotonic()
    progress = (lambda msg: print(f"[StageE.12.14] {msg}", flush=True)) if runtime_progress else (lambda msg: None)

    source = Path(source_file).resolve()
    module = module_name or source.stem
    source_text = source.read_bytes().decode("utf-8", errors="replace")
    stage_a = load_json(stage_a_report_path); stage_b = load_json(stage_b_report_path)
    stage_c = load_json(stage_c_report_path); stage_d = load_json(stage_d_report_path)

    validation = validate_inputs(
        source_file=str(source), stage_a_path=stage_a_report_path,
        stage_b_path=stage_b_report_path, stage_c_path=stage_c_report_path,
        stage_d_path=stage_d_report_path, module_name=module,
        stage_a=stage_a, stage_b=stage_b, stage_c=stage_c, stage_d=stage_d,
    )
    if not validation["passed"]:
        return {
            "run_status": "INPUT_ERROR", "input_validation": validation,
            "summary": {"num_stage_e_added_clauses": 0, "num_wp_trials": 0, "stage_d_preview_c_used": False},
            "duration_seconds": time.monotonic() - started,
        }

    try:
        d_baseline = replay_stage_d_baseline(source_text, stage_d)
    except Exception as exc:
        return {
            "run_status": "BASELINE_REPLAY_ERROR", "input_validation": validation,
            "stage_d_baseline": {"error": f"{type(exc).__name__}: {exc}"},
            "summary": {"num_stage_e_added_clauses": 0, "num_wp_trials": 0, "stage_d_preview_c_used": False},
            "duration_seconds": time.monotonic() - started,
        }
    atomic_write_text(baseline_out, d_baseline.source_text)

    stage_a_probe = probe_stage_a(stage_a_entrypoint)
    runtime_identity = as_mapping(stage_a_probe.get("identity"))
    cache_root = cache_dir or str(Path(final_out).resolve().parent / ".abducespec_cache" / "stageE90" / module)
    verifier = StageAVerifier(
        stage_a_path=stage_a_entrypoint, original_source_path=str(source), module_name=module,
        cache_dir=cache_root, process_timeout=process_timeout, use_cache=use_cache,
        runtime_identity=runtime_identity,
    )

    # Intrinsic implementation lane: synchronize the original Stage-A baseline
    # with the current verifier configuration.  This lane remains independent of
    # Stage-D annotations and is the fallback proof authority when D is hard to
    # verify as a whole.
    intrinsic_session: Optional[BaselineSession] = None
    intrinsic_error = ""
    intrinsic_seconds = 0.0
    try:
        intrinsic_session = BaselineSession(
            verifier=verifier, source_text=source_text, provided_report=stage_a,
            baseline_mode=baseline_mode,
        )
        intrinsic_session.synchronize_current_configuration()
        intrinsic_seconds = float(as_mapping(intrinsic_session.execution).get("duration_seconds", 0.0) or 0.0)
    except Exception as exc:
        intrinsic_error = f"{type(exc).__name__}: {exc}"
        intrinsic_session = None

    intrinsic_usable = bool(intrinsic_session and stage_a_report_usable(intrinsic_session.report))
    intrinsic_sound = bool(intrinsic_session and stage_a_soundness_clear(intrinsic_session.report))
    intrinsic_cert = bool(intrinsic_session and (stage_a_certification_eligible(intrinsic_session.report) or stage_a_authoritative_empty(intrinsic_session.report)))

    # Stage-E0 attribution-guided D repair. Audit exact selected D first so
    # open/TIMEOUT/INVALID proof obligations can prioritize the owning clauses.
    exact_d_baseline = d_baseline
    exact_stage_d = stage_d
    exact_d_report: Dict[str, Any] = {}
    exact_d_execution: Dict[str, Any] = {}
    exact_d_audit_error = ""
    progress("auditing exact selected-D baseline before precision repair")
    try:
        exact_artifact = verifier.verify_text(
            exact_d_baseline.source_text, label="stage_e_exact_d_baseline_audit",
            expected_config_fingerprint=(intrinsic_session.config_fingerprint if intrinsic_session else ""),
            force=(str(baseline_mode).lower() == "refresh"),
        )
        exact_d_report = dict(exact_artifact.report)
        exact_d_execution = dict(exact_artifact.execution)
    except Exception as exc:
        exact_d_audit_error = f"{type(exc).__name__}: {exc}"
        exact_d_execution = {"error": exact_d_audit_error, "timed_out": False, "duration_seconds": 0.0}

    total_verifier_budget = _resolve_budget(
        intrinsic_session.report if intrinsic_session else stage_a,
        wall_budget_seconds, auto_budget_multiplier, auto_budget_floor_seconds, auto_budget_ceiling_seconds,
    )
    guard_budget = min(
        max(1.0, float(precision_guard_budget_ceiling_seconds)),
        max(1.0, float(total_verifier_budget) * max(0.0, min(0.8, float(precision_guard_budget_share)))),
    )
    progress("running selected-D precision guard")
    try:
        precision_guard = run_precision_guard(
            source_path=str(source), source_text=source_text, stage_b=stage_b, stage_c=stage_c, stage_d=stage_d,
            exact_baseline=exact_d_baseline, verifier=verifier, baseline_mode=baseline_mode,
            enabled=precision_guard_enabled, llm_enabled=precision_guard_llm_enabled,
            api_function=abductive_api_function, llm_timeout_seconds=abductive_timeout_seconds,
            max_llm_calls=precision_guard_max_llm_calls,
            max_llm_candidates_per_call=precision_guard_max_llm_candidates_per_call,
            max_audited_clauses=precision_guard_max_audited_clauses,
            max_wp_trials=precision_guard_max_wp_trials, verifier_budget_seconds=guard_budget,
            risk_threshold=precision_guard_risk_threshold, theory_pruning_enabled=precision_guard_theory_pruning,
            exact_d_report=exact_d_report, max_certified_repairs_per_parent=3,
            failure_repair_rounds_per_clause=precision_guard_failure_repair_rounds_per_clause,
            failure_repair_max_target_clauses=precision_guard_failure_repair_max_target_clauses,
            runtime_progress=runtime_progress,
        )
        guarded_obj = precision_guard.get("guarded_baseline")
        if guarded_obj is not None and hasattr(guarded_obj, "source_text") and hasattr(guarded_obj, "manifest"):
            d_baseline = guarded_obj
        stage_d_effective = precision_guard.get("effective_stage_d")
        if isinstance(stage_d_effective, Mapping):
            stage_d = dict(stage_d_effective)
    except Exception as exc:
        precision_guard = {
            "policy_version": PRECISION_GUARD_POLICY_VERSION, "enabled": bool(precision_guard_enabled),
            "status": "FAILED_OPEN_TO_EXACT_D", "error": f"{type(exc).__name__}: {exc}",
            "summary": {"num_llm_calls": 0, "num_wp_trials": 0, "verifier_seconds": 0.0, "duration_seconds": 0.0},
        }
        d_baseline = exact_d_baseline
        stage_d = exact_stage_d
    atomic_write_text(guarded_out, d_baseline.source_text)
    precision_guard_summary = as_mapping(precision_guard.get("summary"))
    precision_guard_verifier_seconds = float(precision_guard_summary.get("verifier_seconds", 0.0) or 0.0)
    precision_guard_llm_calls = int(precision_guard_summary.get("num_llm_calls", 0) or 0)

    # Guarded-D baseline audit. Reuse exact-D audit if calibration made no
    # textual change; otherwise verify the repaired portfolio independently.
    progress("auditing precision-guarded Stage-D baseline")
    d_report: Dict[str, Any] = {}
    d_execution: Dict[str, Any] = {}
    d_audit_error = ""
    if d_baseline.source_text == exact_d_baseline.source_text and exact_d_report:
        d_report = dict(exact_d_report)
        d_execution = dict(exact_d_execution)
        d_execution["reused_exact_d_audit"] = True
        d_execution["duration_seconds"] = 0.0
    else:
        try:
            d_artifact = verifier.verify_text(
                d_baseline.source_text, label="stage_e_guarded_d_baseline_audit",
                expected_config_fingerprint=(intrinsic_session.config_fingerprint if intrinsic_session else ""),
                force=(str(baseline_mode).lower() == "refresh"),
            )
            d_report = dict(d_artifact.report)
            d_execution = dict(d_artifact.execution)
        except Exception as exc:
            d_audit_error = f"{type(exc).__name__}: {exc}"
            d_execution = {"error": d_audit_error, "timed_out": False, "duration_seconds": 0.0}
    d_baseline_seconds = float(d_execution.get("duration_seconds", 0.0) or 0.0)
    d_usable = bool(d_report and stage_a_report_usable(d_report))
    d_sound = bool(d_report and stage_a_soundness_clear(d_report))
    d_cert = bool(d_report and (stage_a_certification_eligible(d_report) or stage_a_authoritative_empty(d_report)))

    d_session: Optional[MaterializedBaselineSession] = None
    if d_usable and d_sound:
        try:
            # Cache hit after the audit; this object only supplies a stable
            # comparison baseline/config fingerprint for D-delta trials.
            d_session = MaterializedBaselineSession(
                verifier=verifier, source_text=d_baseline.source_text,
                baseline_mode="auto", label="stage_e_guarded_d_baseline_audit",
            )
        except Exception:
            d_session = None
            d_usable = False
            d_sound = False
            d_cert = False

    global_proof_authority_unavailable = not bool(
        (d_session and d_usable and d_sound)
        or (intrinsic_session and intrinsic_usable and intrinsic_sound)
    )
    # E11.1 does not equate a module-wide proof-authority failure with the absence
    # of all usable proof authority.  The complete translation unit can still be
    # parsed and a target function can be observed under an exact -wp-fct scope.
    # Such scoped authority is created lazily below and remains fail-closed: only
    # focused intrinsic certificates can be globally trusted when both module-wide
    # baselines are unavailable.

    if d_cert:
        gate_mode = "GLOBAL_D_DELTA_WITH_INTRINSIC_FALLBACK"
    elif d_usable and d_sound:
        gate_mode = "COMPARISON_D_DELTA_WITH_INTRINSIC_FALLBACK"
    else:
        gate_mode = "FOCUSED_FIRST_GLOBAL_PROOF_AUTHORITY_UNUSABLE" if global_proof_authority_unavailable else "INTRINSIC_E_CERTIFICATION_D_AUDIT_UNUSABLE"

    # Decouple precision calibration from residual expansion.  Exact-D residuals
    # are a lower bound on Stage-E work; certified guard corrections may only
    # reopen additional holes, never erase work that RPCA would otherwise see.
    exact_residual = build_residual_map(
        stage_c=stage_c, stage_d=exact_stage_d, baseline_manifest=exact_d_baseline.manifest
    )
    guarded_residual = build_residual_map(
        stage_c=stage_c, stage_d=stage_d, baseline_manifest=d_baseline.manifest
    )
    residual = _merge_residual_frontiers(exact_residual, guarded_residual)
    exact_semantic_gap = build_semantic_gap_map(
        stage_b=stage_b, stage_c=stage_c, stage_d=exact_stage_d,
        baseline_manifest=exact_d_baseline.manifest, residual_map=exact_residual, source_text=source_text,
    )
    guarded_semantic_gap = build_semantic_gap_map(
        stage_b=stage_b, stage_c=stage_c, stage_d=stage_d,
        baseline_manifest=d_baseline.manifest, residual_map=guarded_residual, source_text=source_text,
    )
    semantic_gap = _merge_semantic_gap_frontiers(exact_semantic_gap, guarded_semantic_gap)
    recovery = build_residual_candidate_units(
        source_path=str(source), stage_b=stage_b, stage_c=stage_c, stage_d=stage_d,
        baseline_manifest=d_baseline.manifest, residual_map=residual, semantic_gap=semantic_gap,
        max_units=max_residual_units, max_units_per_function=max_units_per_function,
        max_alternatives_per_atom=max_alternatives_per_atom,
        allow_requires=allow_new_requires, include_stage_d_llm=include_stage_d_llm_alternatives,
        semantic_depth_enabled=semantic_depth_expansion_enabled,
        max_semantic_depth_units=max_semantic_depth_units,
        max_semantic_depth_units_per_function=max_semantic_depth_units_per_function,
    )

    # StageE.11: expand only residual boundary semantics that deterministic E and
    # the selected-D frontier did not recover.  The model contributes hypotheses,
    # never trust; all returned clauses enter the ordinary WP lanes below.
    baseline_ids_for_abduction = [str(x) for x in as_list(d_baseline.manifest.get("effective_stage_d_candidate_ids")) if str(x)]
    progress("running proof-demand-conditioned residual abduction")
    abduction = run_residual_abduction(
        source_path=str(source), source_text=source_text, stage_b=stage_b, stage_c=stage_c, stage_d=stage_d,
        baseline_candidate_ids=baseline_ids_for_abduction, semantic_gap=semantic_gap,
        deterministic_recovery=recovery, residual_map=residual, demand_facet_enabled=demand_facet_abduction_enabled,
        proof_diversified_abduction_enabled=proof_diversified_abduction_enabled,
        enabled=abductive_llm_enabled, api_function=abductive_api_function,
        timeout_seconds=abductive_timeout_seconds, max_calls=abductive_max_calls,
        rounds_per_function=abductive_rounds_per_function, max_candidates_per_call=abductive_max_candidates_per_call,
        max_functions=abductive_max_functions,
        runtime_progress=runtime_progress,
    )
    recovery = merge_abduction_into_recovery(
        recovery, abduction, semantic_gap=semantic_gap,
        max_units=max_residual_units, max_units_per_function=max_units_per_function,
        coalesced_certification_enabled=coalesced_certification_enabled,
        coalesced_max_batch_size=coalesced_max_batch_size, coalesced_max_probes=coalesced_max_probes,
    )

    stage_d_candidates: Dict[str, Mapping[str, Any]] = {
        str(x.get("candidate_id", "")): x for x in as_list(stage_d.get("candidates"))
        if isinstance(x, Mapping) and str(x.get("candidate_id", ""))
    }
    candidates: Dict[str, Mapping[str, Any]] = dict(stage_d_candidates)
    for c in as_list(recovery.get("candidates")):
        if isinstance(c, Mapping) and str(c.get("candidate_id", "")):
            candidates[str(c.get("candidate_id"))] = c

    baseline_ids = [str(x) for x in as_list(d_baseline.manifest.get("effective_stage_d_candidate_ids")) if str(x)]
    baseline_candidates = [stage_d_candidates[x] for x in baseline_ids if x in stage_d_candidates]
    baseline_keys = _candidate_semantic_keys(baseline_ids, candidates)

    reference_report = d_report if d_usable and d_sound else (intrinsic_session.report if intrinsic_session else stage_a)
    residual_budget_base = max(1.0, float(total_verifier_budget) if protect_residual_proof_budget
                               else float(total_verifier_budget) - precision_guard_verifier_seconds)
    verifier_budget, adaptive_budget_factor, adaptive_budget_reason = _adaptive_residual_budget(
        residual_budget_base, requested_seconds=wall_budget_seconds,
        recovery_summary=as_mapping(recovery.get("summary")),
        ceiling_seconds=max(float(auto_budget_ceiling_seconds), 1200.0 if wall_budget_seconds == 0 else float(auto_budget_ceiling_seconds)),
    )
    budget = ProofBudget(max_trials=max(0, int(max_wp_trials)), max_verifier_seconds=verifier_budget)

    accepted_ids: List[str] = []
    accepted_global: List[str] = []
    accepted_global_d: List[str] = []
    accepted_global_intrinsic: List[str] = []
    accepted_comparison: List[str] = []
    accepted_candidates: List[Mapping[str, Any]] = []
    accepted_loop_hints: List[Mapping[str, Any]] = []
    accepted_assertions: List[Mapping[str, Any]] = []
    accepted_scaffold_records: List[Dict[str, Any]] = []
    accepted_units: List[Dict[str, Any]] = []
    rejected_units: List[Dict[str, Any]] = []
    certified_proof_only_units: List[Dict[str, Any]] = []
    certified_proof_only_ids: List[str] = []
    certified_proof_only_global_ids: List[str] = []
    # Authenticated in-process post-WP metric-utility decisions.  This side map
    # carries unit-level provenance into final portfolio construction without
    # trusting model/candidate fields as admission authority.
    metric_utility_admissions: Dict[str, Dict[str, Any]] = {}
    trials: List[Dict[str, Any]] = []
    direct_success = 0; scaffold_retries = 0; scaffold_success = 0
    coalesced_probe_successes = 0
    residual_direct_target_certificates = 0
    local_context_sessions: Dict[str, Any] = {}
    local_context_candidates: Dict[str, List[Mapping[str, Any]]] = {}
    local_context_reports: Dict[str, Dict[str, Any]] = {}
    local_context_executions: Dict[str, Dict[str, Any]] = {}
    local_context_errors: Dict[str, str] = {}
    accepted_local_context: List[str] = []
    focused_intrinsic_sessions: Dict[str, Any] = {}
    focused_intrinsic_reports: Dict[str, Dict[str, Any]] = {}
    focused_intrinsic_executions: Dict[str, Dict[str, Any]] = {}
    focused_intrinsic_errors: Dict[str, str] = {}
    accepted_focused_intrinsic: List[str] = []

    try:
        _focus_capability = verifier._detect_focus_capability()  # capability probe only; no proof run
    except Exception:
        _focus_capability = {}
    focus_supported = bool(as_mapping(_focus_capability).get("supports_function_focus"))

    selected_by_function: Dict[str, List[Mapping[str, Any]]] = {}
    for c in baseline_candidates:
        selected_by_function.setdefault(str(c.get("target_function", "")), []).append(c)
    packs_by_function: Dict[str, List[Mapping[str, Any]]] = {}
    for p in as_list(stage_d.get("target_packs")):
        if isinstance(p, Mapping) and str(p.get("target_function", "")):
            packs_by_function.setdefault(str(p.get("target_function")), []).append(p)

    def focused_intrinsic_for(function: str) -> Tuple[Optional[Any], Mapping[str, Any]]:
        """Return an original-source baseline scoped to one target function.

        No generated Stage-D contract is materialized in this lane.  The whole
        translation unit is still parsed, but Stage E uses StageA.4.4's native
        ``--focus-function`` interface (with explicit legacy fallback) so
        baseline and candidate generate obligations only for the target.  A
        successful candidate is therefore an intrinsic proof of that residual
        interface claim, not a proof under generated D assumptions.
        """
        function = str(function or "").strip()
        if not function:
            return None, {}
        if function in focused_intrinsic_sessions:
            return focused_intrinsic_sessions[function], focused_intrinsic_reports.get(function, {})
        if not focus_supported:
            focused_intrinsic_errors[function] = "Stage A does not advertise function-focus pass-through; reuse the single intrinsic full-TU lane instead of paying for a duplicate unscoped baseline."
            focused_intrinsic_sessions[function] = None
            focused_intrinsic_reports[function] = {}
            return None, {}
        try:
            focused_verifier = verifier.with_wp_function_scope([function])
            session = MaterializedBaselineSession(
                verifier=focused_verifier, source_text=source_text,
                baseline_mode=baseline_mode, label=f"focused_intrinsic_{function}",
                timeout_override=budget.remaining_seconds(),
            )
            budget.charge(float(as_mapping(session.execution).get("duration_seconds", 0.0) or 0.0))
            usable = stage_a_scoped_report_usable(session.report) and stage_a_soundness_clear(session.report)
            if not usable:
                focused_intrinsic_errors[function] = "Focused intrinsic Stage-A baseline is not usable/soundness-clear."
                session = None
            focused_intrinsic_sessions[function] = session
            focused_intrinsic_reports[function] = dict(session.report) if session else {}
            focused_intrinsic_executions[function] = dict(session.execution) if session else {}
            if session:
                focused_intrinsic_executions[function]["target_function"] = function
                focused_intrinsic_executions[function]["proof_context_functions"] = [function]
            return session, focused_intrinsic_reports[function]
        except Exception as exc:
            focused_intrinsic_errors[function] = f"{type(exc).__name__}: {exc}"
            focused_intrinsic_sessions[function] = None
            focused_intrinsic_reports[function] = {}
            return None, {}

    def local_context_for(function: str) -> Tuple[Optional[Any], List[Mapping[str, Any]], Mapping[str, Any]]:
        """Build a proof-checked target-local D context, never an assumed sidecar.

        The target contributes only selected preconditions/loop facts; direct
        callees contribute their selected contracts.  Stage A must successfully
        audit the complete local materialization before it can be used.  This
        avoids unrelated module-wide D failures while retaining a sound proof
        witness for the context actually used by the E candidate.
        """
        if function in local_context_sessions:
            return local_context_sessions[function], local_context_candidates.get(function, []), local_context_reports.get(function, {})
        target_context: List[Mapping[str, Any]] = []
        for c in selected_by_function.get(function, []):
            kind = str(c.get("clause_kind", "")).upper()
            if kind in {"REQUIRES", "LOOP_INVARIANT", "LOOP_VARIANT", "LOOP_ASSIGNS"}:
                target_context.append(c)
        callees: Set[str] = set()
        for p in packs_by_function.get(function, []):
            summary = as_mapping(p.get("function_summary"))
            callees.update(str(x) for x in as_list(summary.get("direct_internal_callees")) if str(x))
        for callee in sorted(callees):
            for c in selected_by_function.get(callee, []):
                if str(c.get("clause_kind", "")).upper() in {"REQUIRES", "ENSURES", "ASSIGNS", "LOOP_INVARIANT", "LOOP_VARIANT", "LOOP_ASSIGNS"}:
                    target_context.append(c)
        # Stable semantic dedup.
        uniq: Dict[str, Mapping[str, Any]] = {}
        for c in target_context:
            key = str(c.get("candidate_id", "")) or (str(c.get("target_function", ""))+"\x1f"+str(c.get("rendered_acsl", "")))
            uniq[key] = c
        target_context = list(uniq.values())
        if not target_context:
            local_context_sessions[function] = None
            local_context_candidates[function] = []
            local_context_reports[function] = {}
            return None, [], {}
        local_text, _ = materialize_proof_witness(source_text, interface_candidates=target_context, loop_invariants=[], assertions=[])
        try:
            # Every selected direct-callee contract materialized into the local
            # proof context must itself remain inside the focused WP scope.
            # Otherwise a target-only focused proof would let an unproved generated callee
            # summary act as an assumption.  Target + direct callees preserves
            # local proof-cost reduction without weakening proof authority.
            focused_scope = sorted_unique([function] + list(callees))
            focused_verifier = verifier.with_wp_function_scope(focused_scope)
            session = MaterializedBaselineSession(
                verifier=focused_verifier, source_text=local_text, baseline_mode=baseline_mode,
                label=f"local_context_{function}", timeout_override=budget.remaining_seconds(),
            )
            budget.charge(float(as_mapping(session.execution).get("duration_seconds", 0.0) or 0.0))
            actually_focused = bool(getattr(focused_verifier, "wp_function_scope", []))
            usable = bool(
                (stage_a_scoped_report_usable(session.report) if actually_focused else stage_a_report_usable(session.report))
                and stage_a_soundness_clear(session.report)
            )
            if not usable:
                local_context_errors[function] = "Target-local Stage-A context report is not usable/soundness-clear."
                session = None
            local_context_sessions[function] = session
            local_context_candidates[function] = target_context
            local_context_reports[function] = dict(session.report) if session else {}
            local_context_executions[function] = dict(session.execution) if session else {}
            if session:
                local_context_executions[function]["target_function"] = function
                local_context_executions[function]["proof_context_functions"] = focused_scope
            return session, target_context, local_context_reports[function]
        except Exception as exc:
            local_context_errors[function] = f"{type(exc).__name__}: {exc}"
            local_context_sessions[function] = None
            local_context_candidates[function] = target_context
            local_context_reports[function] = {}
            return None, target_context, {}

    def grade_trial(trial: Mapping[str, Any], lane: str) -> Tuple[bool, bool, str, str]:
        status = str(trial.get("status", "")); impact = as_mapping(trial.get("proof_impact"))
        if lane == "D_DELTA":
            baseline_cert = d_cert
        elif lane == "INTRINSIC_E":
            baseline_cert = intrinsic_cert
        elif lane == "FOCUSED_INTRINSIC_E":
            fn = str(trial.get("target_function", "") or trial.get("function", ""))
            baseline_cert = (stage_a_certification_eligible(focused_intrinsic_reports.get(fn, {})) or stage_a_authoritative_empty(focused_intrinsic_reports.get(fn, {}))) if fn else False
        else:
            fn = str(trial.get("target_function", "") or trial.get("function", ""))
            baseline_cert = (stage_a_certification_eligible(local_context_reports.get(fn, {})) or stage_a_authoritative_empty(local_context_reports.get(fn, {}))) if fn else False
        # E12.8: exact target-postcondition evidence is a first-class proof
        # certificate for ENSURES.  In unscoped fallback mode, unrelated goals
        # can drift VALID<->TIMEOUT even though every inserted target property is
        # itself WP-VALID.  This is the same sound E0 certificate, generalized
        # to residual E1 groups.  It never applies to non-ENSURES and still
        # requires a certification-eligible candidate report (enforced by the
        # certificate producer).  D/local lanes retain their contextual grade.
        if bool(trial.get("direct_target_group_certified")):
            if lane == "D_DELTA":
                if baseline_cert:
                    return True, True, "GLOBAL_D_DELTA_DIRECT_TARGET_WP_CERTIFIED", "Every target ENSURES is directly WP-VALID; unrelated report drift ignored."
            elif lane == "INTRINSIC_E":
                return True, True, "GLOBAL_INTRINSIC_DIRECT_TARGET_WP_CERTIFIED", "Every target ENSURES is directly WP-VALID on original C."
            elif lane == "FOCUSED_INTRINSIC_E":
                return True, False, "FOCUSED_INTRINSIC_DIRECT_TARGET_WP_PRECERTIFIED", "Every target ENSURES is directly WP-VALID in StageA.4.4 focused intrinsic proof; guarded-D composition remains a separate admission gate."
            elif baseline_cert:
                return True, False, "FOCUSED_LOCAL_D_CONTEXT_DIRECT_TARGET_WP_CERTIFIED", "Every target ENSURES is directly WP-VALID in audited local D context."
        if status in _ACCEPTED and baseline_cert:
            if lane == "D_DELTA": grade = "GLOBAL_D_DELTA_WP_CERTIFIED"
            elif lane == "INTRINSIC_E": grade = "GLOBAL_INTRINSIC_WP_CERTIFIED"
            elif lane == "FOCUSED_INTRINSIC_E": grade = "FOCUSED_INTRINSIC_WP_PRECERTIFIED"
            else: grade = "FOCUSED_LOCAL_D_CONTEXT_WP_CERTIFIED"
            return True, lane not in {"LOCAL_D_CONTEXT", "FOCUSED_INTRINSIC_E"}, grade, str(trial.get("reason", ""))
        comp_ok, comp_reason = _comparison_grade_delta(impact)
        if comp_ok:
            grade = "COMPARISON_GRADE_D_DELTA" if lane == "D_DELTA" else "COMPARISON_GRADE_INTRINSIC_DELTA"
            return True, False, grade, comp_reason
        return False, False, "REJECTED", str(trial.get("reason", ""))

    def record_trial(trial: Dict[str, Any], *, defer_comparison: bool = False) -> Tuple[bool, bool, str]:
        ok, global_ok, grade, reason = grade_trial(trial, str(trial.get("proof_lane", "")))
        if defer_comparison and ok and not global_ok:
            ok = False
            trial["comparison_grade_available"] = grade
        trial["accepted"] = ok
        trial["metric_admission_grade"] = grade if ok else "REJECTED"
        if reason:
            trial["reason"] = reason
        trials.append({k: v for k, v in trial.items() if k != "candidate_report"})
        return ok, global_ok, grade

    units = [x for x in as_list(recovery.get("units")) if isinstance(x, Mapping)]
    # A path-fragment candidate refines only part of a source semantic atom.
    # E9.4 incorrectly closed the whole atom after one switch branch proved.
    # Track the complete fragment family and close the atom only after every
    # complementary fragment retained in the recovery portfolio is certified.
    fragment_requirements: Dict[str, Set[str]] = {}
    for u in units:
        frags = set(str(x) for x in as_list(u.get("semantic_fragment_ids")) if str(x))
        required = set(str(x) for x in as_list(u.get("required_semantic_fragment_ids")) if str(x)) or frags
        if not frags and not required:
            continue
        for aid in as_list(u.get("partial_semantic_atom_ids")):
            aid = str(aid or "")
            if aid:
                fragment_requirements.setdefault(aid, set()).update(required)
    certified_fragments: Set[str] = set()
    certified_gap_atoms: Set[str] = set()
    certified_variant_counts: Dict[str, int] = {}
    certified_demand_variant_counts: Dict[str, int] = {}
    certified_refinement_variant_counts: Dict[str, int] = {}
    accepted_semantic_by_function: Dict[str, List[Mapping[str, Any]]] = {}
    variant_cap = max(1, int(max_certified_variants_per_atom))
    # A coalesced probe has value only when Stage A can truly focus WP on the
    # target function.  Under UNSCOPED_SAFE_FALLBACK it merely adds bookkeeping
    # before the same singleton trials, so remove it from the proof frontier.
    disabled_unscoped_coalesced_probes = 0
    if not focus_supported:
        disabled_unscoped_coalesced_probes = sum(1 for u in units if bool(u.get("coalesced_probe", False)))
        units = [u for u in units if not bool(u.get("coalesced_probe", False))]
    # Protect independent semantic obligations, not raw candidate variants.
    # One semantic gap may have many equivalent/alternative recovery units.
    # E12.9 treated each variant as a separate frontier item, which could defer
    # scaffolds forever for a single hard atom.  E12.10 moves one representative
    # of every gap/demand family into a stable first round and reserves budget
    # only for families that have not yet received that direct WP opportunity.
    units, semantic_family_first_round_keys = _semantic_family_first_round(units)
    protected_semantic_families: Set[str] = set(semantic_family_first_round_keys)
    attempted_semantic_families: Set[str] = set()
    semantic_family_first_round_count = len(semantic_family_first_round_keys)
    breadth_first_unscoped = bool((not focus_supported) and len(protected_semantic_families) > 1)
    breadth_reference_seconds = max(8.0, _stage_a_reference_seconds(reference_report))
    for index, unit in enumerate(units, 1):
        unit_gap_atoms = set(str(x) for x in as_list(unit.get("semantic_gap_atom_ids")) if str(x))
        unit_demand_ids = set(str(x) for x in as_list(unit.get("residual_demand_ids")) if str(x))
        unit_refinement_atoms = set(str(x) for x in as_list(unit.get("semantic_refinement_atom_ids")) if str(x))
        semantic_family_key = _protected_residual_family_key(unit)
        unit_ids = [str(x) for x in as_list(unit.get("candidate_ids")) if str(x) in candidates and str(x) not in accepted_ids]
        unit_candidates = [candidates[x] for x in unit_ids]
        if not unit_candidates:
            continue
        if unit_gap_atoms and unit_gap_atoms.issubset(certified_gap_atoms):
            if all(certified_variant_counts.get(aid, 0) >= variant_cap for aid in unit_gap_atoms):
                rejected_units.append({"unit_id": unit.get("unit_id"), "candidate_ids": unit_ids, "reason": "CERTIFIED_VARIANT_CAP_REACHED", "status": "SKIPPED_CLOSED_ATOM_VARIANT_CAP"})
                continue
            # A second certified consequence is useful only if it contributes
            # information not already implied by accepted E semantics for the
            # same function.  This bounded expansion improves recall without
            # retaining trivial weakenings/duplicates.
            fn = str(unit.get("target_function", ""))
            previous = accepted_semantic_by_function.get(fn, [])
            if previous and all(baseline_theory_dominates_candidate(previous, c)[0] for c in unit_candidates):
                rejected_units.append({"unit_id": unit.get("unit_id"), "candidate_ids": unit_ids, "reason": "CERTIFIED_E_THEORY_ALREADY_DOMINATES_VARIANT", "status": "SKIPPED_SEMANTICALLY_REDUNDANT_VARIANT"})
                continue
        if unit_refinement_atoms and all(certified_refinement_variant_counts.get(aid, 0) >= variant_cap for aid in unit_refinement_atoms):
            rejected_units.append({"unit_id": unit.get("unit_id"), "candidate_ids": unit_ids, "reason": "CERTIFIED_SEMANTIC_DEPTH_CAP_REACHED", "status": "SKIPPED_SEMANTIC_DEPTH_VARIANT_CAP"})
            continue
        if unit_refinement_atoms and any(certified_refinement_variant_counts.get(aid, 0) > 0 for aid in unit_refinement_atoms):
            fn = str(unit.get("target_function", ""))
            previous = accepted_semantic_by_function.get(fn, [])
            if previous and all(baseline_theory_dominates_candidate(previous, c)[0] for c in unit_candidates):
                rejected_units.append({"unit_id": unit.get("unit_id"), "candidate_ids": unit_ids, "reason": "CERTIFIED_E_THEORY_ALREADY_DOMINATES_SEMANTIC_DEPTH_FACET", "status": "SKIPPED_SEMANTICALLY_REDUNDANT_DEPTH_VARIANT"})
                continue
        if unit_demand_ids and all(certified_demand_variant_counts.get(did, 0) >= variant_cap for did in unit_demand_ids):
            rejected_units.append({"unit_id": unit.get("unit_id"), "candidate_ids": unit_ids, "reason": "CERTIFIED_DEMAND_FACET_CAP_REACHED", "status": "SKIPPED_CLOSED_DEMAND_VARIANT_CAP"})
            continue
        if unit_demand_ids and any(certified_demand_variant_counts.get(did, 0) > 0 for did in unit_demand_ids):
            fn = str(unit.get("target_function", ""))
            previous = accepted_semantic_by_function.get(fn, [])
            if previous and all(baseline_theory_dominates_candidate(previous, c)[0] for c in unit_candidates):
                rejected_units.append({"unit_id": unit.get("unit_id"), "candidate_ids": unit_ids, "reason": "CERTIFIED_E_THEORY_ALREADY_DOMINATES_DEMAND_FACET", "status": "SKIPPED_SEMANTICALLY_REDUNDANT_DEMAND_VARIANT"})
                continue

        if not budget.available():
            rejected_units.append({"unit_id": unit.get("unit_id"), "candidate_ids": unit_ids, "reason": "BUDGET_EXHAUSTED", "status": "SKIPPED_BUDGET"})
            continue

        accepted = False; accepted_global_flag = False; accepted_grade = ""; accepted_lane = ""; accepted_phase = ""
        comparison_fallback: Optional[Tuple[Dict[str, Any], str]] = None
        failure_trials: List[Mapping[str, Any]] = []
        breadth_primary_attempted = False
        defer_deep_fallback_for_frontier = False

        # E12.9 frontier pass for environments without Stage-A function focus.
        # Intrinsic truth reuses the already synchronized original-C baseline and
        # therefore avoids paying for an extra unscoped local-context baseline.
        # Hard claims may receive D/local/scaffold fallbacks later in the same
        # traversal only when doing so will not starve the remaining frontier.
        family_first_pass_pending = bool(semantic_family_key and semantic_family_key not in attempted_semantic_families)
        if breadth_first_unscoped and family_first_pass_pending and intrinsic_session and intrinsic_usable and intrinsic_sound and budget.available():
            ti0 = _verify_unit(
                source_text=source_text, baseline_candidates=[], accepted_candidates=[],
                unit=unit, unit_candidates=unit_candidates, loop_hints=[], assertions=[],
                baseline_session=intrinsic_session, comparison_baseline_report=intrinsic_session.report,
                stage_b=stage_b, budget=budget, label=f"RES_{index:03d}_I_FRONTIER",
                phase="DIRECT", trial_timeout_seconds=wp_trial_timeout_seconds,
                progress=progress, proof_lane="INTRINSIC_E",
            )
            breadth_primary_attempted = True
            if semantic_family_key:
                attempted_semantic_families.add(semantic_family_key)
            oki0, globi0, gradei0, _ = grade_trial(ti0, "INTRINSIC_E")
            if oki0 and globi0:
                ti0["accepted"] = True; ti0["metric_admission_grade"] = gradei0
                trials.append({k:v for k,v in ti0.items() if k != "candidate_report"})
                accepted, accepted_global_flag, accepted_grade, accepted_lane, accepted_phase = True, True, gradei0, "INTRINSIC_E", "DIRECT"
            else:
                if oki0:
                    comparison_fallback = (ti0, gradei0)
                    ti0["comparison_grade_available"] = gradei0
                ti0["accepted"] = False; ti0["metric_admission_grade"] = "REJECTED"
                trials.append({k:v for k,v in ti0.items() if k != "candidate_report"})
                failure_trials.append(ti0)
                untried_families = protected_semantic_families - attempted_semantic_families
                untried = len(untried_families)
                # Reserve approximately one normal Stage-A attempt per *semantic
                # obligation*, not per candidate variant.  Once every protected
                # family has had a direct chance, proof-shape/scaffold fallbacks
                # are immediately eligible for the hard family at hand.
                reserve = min(
                    0.90 * float(budget.max_verifier_seconds),
                    float(untried) * max(12.0, 1.15 * breadth_reference_seconds),
                )
                defer_deep_fallback_for_frontier = bool(untried > 0 and budget.remaining_seconds() <= reserve)

        # Lane 0: StageA.4.4-native focused intrinsic truth, followed by a
        # separate full-TU composition-regression gate on precision-guarded D.
        # A focused proof is a pre-certificate for the E clause itself; it does
        # not become metric/global admission authority until composition is
        # regression-clear.
        if not accepted and budget.available():
            fi_session, fi_report = focused_intrinsic_for(str(unit.get("target_function", "")))
            if fi_session is not None and fi_report:
                tf = _verify_unit(
                    source_text=source_text, baseline_candidates=[], accepted_candidates=[],
                    unit=unit, unit_candidates=unit_candidates, loop_hints=[], assertions=[],
                    baseline_session=fi_session, comparison_baseline_report=fi_report,
                    stage_b=stage_b, budget=budget, label=f"RES_{index:03d}_FI_DIRECT",
                    phase="DIRECT", trial_timeout_seconds=wp_trial_timeout_seconds,
                    progress=progress, proof_lane="FOCUSED_INTRINSIC_E",
                )
                tf["target_function"] = str(unit.get("target_function", ""))
                tf["focused_verification"] = True
                tf["wp_function_scope"] = [str(unit.get("target_function", ""))]
                okf, _globf, gradef, _ = grade_trial(tf, "FOCUSED_INTRINSIC_E")
                if okf:
                    tf["accepted"] = False
                    tf["metric_admission_grade"] = "INTRINSIC_PRECERTIFICATE_ONLY"
                    tf["composition_regression_required"] = True
                    trials.append({k:v for k,v in tf.items() if k != "candidate_report"})
                    # Composition runs on the complete guarded-D translation unit
                    # and includes earlier accepted E additions, so the check is
                    # about the actual monotone final portfolio prefix rather
                    # than the isolated function proof.
                    if d_session is not None and d_usable and d_sound and budget.available():
                        tc = _verify_unit(
                            source_text=source_text, baseline_candidates=baseline_candidates,
                            accepted_candidates=accepted_candidates, unit=unit,
                            unit_candidates=unit_candidates, loop_hints=[], assertions=[],
                            baseline_session=d_session, comparison_baseline_report=d_report,
                            stage_b=stage_b, budget=budget,
                            label=f"RES_{index:03d}_FI_COMPOSE", phase="COMPOSITION",
                            trial_timeout_seconds=wp_trial_timeout_seconds, progress=progress,
                            proof_lane="FOCUSED_COMPOSITION_D",
                        )
                        tc["target_function"] = str(unit.get("target_function", ""))
                        comp_ok, comp_reason = _composition_regression_clear(as_mapping(tc.get("proof_impact")))
                        tc["accepted"] = bool(comp_ok)
                        tc["metric_admission_grade"] = (
                            "FOCUSED_INTRINSIC_PLUS_D_COMPOSITION_CERTIFIED" if comp_ok else "REJECTED"
                        )
                        tc["reason"] = comp_reason
                        tc["intrinsic_precertificate_grade"] = gradef
                        trials.append({k:v for k,v in tc.items() if k != "candidate_report"})
                        if comp_ok:
                            accepted, accepted_global_flag = True, True
                            accepted_grade = "FOCUSED_INTRINSIC_PLUS_D_COMPOSITION_CERTIFIED"
                            accepted_lane, accepted_phase = "FOCUSED_INTRINSIC_E", "COMPOSITION"
                            direct_success += 1
                        else:
                            failure_trials.append(tc)
                    else:
                        failure_trials.append({
                            **tf,
                            "status": "COMPOSITION_AUTHORITY_UNAVAILABLE",
                            "reason": "Focused intrinsic proof succeeded, but no usable guarded-D full-TU baseline was available for composition regression.",
                        })
                else:
                    tf["accepted"] = False; tf["metric_admission_grade"] = "REJECTED"
                    trials.append({k:v for k,v in tf.items() if k != "candidate_report"})
                    failure_trials.append(tf)

        # A coalesced probe is deliberately a one-shot focused-intrinsic optimization.
        # If the batch does not prove as a group, its singleton fallback units remain
        # scheduled later.  Do not spend additional local/global/scaffold budget on
        # the batch itself.
        if bool(unit.get("coalesced_probe", False)) and not accepted:
            rejected_units.append({
                "unit_id": unit.get("unit_id"), "candidate_ids": unit_ids,
                "reason": "COALESCED_FOCUSED_PROBE_FAILED_SINGLETON_FALLBACKS_RETAINED",
                "status": "COALESCED_PROBE_FALLBACK",
                "fallback_unit_ids": list(as_list(unit.get("coalesced_fallback_unit_ids"))),
            })
            continue

        # Focused selected-D context lane after intrinsic-first proof.  Earlier
        # whole-module lanes spent proof budget on unrelated functions before
        # reaching this context.  The complete source is still parsed; Stage A
        # forwards -wp-fct for the target plus any materialized direct callees,
        # and baseline/candidate use the same scoped configuration.
        local_attempted = False
        if not accepted and not defer_deep_fallback_for_frontier and budget.available():
            lsession, lcandidates, lreport = local_context_for(str(unit.get("target_function", "")))
            local_attempted = True
            if lsession is not None and lreport:
                tl = _verify_unit(
                    source_text=source_text, baseline_candidates=lcandidates, accepted_candidates=[],
                    unit=unit, unit_candidates=unit_candidates, loop_hints=[], assertions=[],
                    baseline_session=lsession, comparison_baseline_report=lreport, stage_b=stage_b, budget=budget,
                    label=f"RES_{index:03d}_L_DIRECT", phase="DIRECT",
                    trial_timeout_seconds=wp_trial_timeout_seconds, progress=progress, proof_lane="LOCAL_D_CONTEXT",
                )
                tl["target_function"] = str(unit.get("target_function", ""))
                tl["focused_verification"] = True
                tl["wp_function_scope"] = [str(unit.get("target_function", ""))]
                okl, globl, gradel, _ = grade_trial(tl, "LOCAL_D_CONTEXT")
                if okl:
                    tl["accepted"] = True; tl["metric_admission_grade"] = gradel
                    trials.append({k:v for k,v in tl.items() if k != "candidate_report"})
                    accepted, accepted_global_flag, accepted_grade, accepted_lane, accepted_phase = True, False, gradel, "LOCAL_D_CONTEXT", "DIRECT"
                else:
                    tl["accepted"] = False; tl["metric_admission_grade"] = "REJECTED"
                    trials.append({k:v for k,v in tl.items() if k != "candidate_report"}); failure_trials.append(tl)

        # If a target-scoped verifier already ABORTED (normally timeout/tool
        # failure), a whole-module replay cannot make the same claim cheaper.
        # Preserve the remaining budget for other residual claims/reformulations.
        scoped_hard_abort = any(_genuinely_scoped_abort(t) for t in failure_trials)

        # Lane A: D delta, when the D audit is usable.  Test each residual unit
        # independently against D so previously accepted E clauses cannot distort
        # proof attribution for later units.
        if not accepted and not defer_deep_fallback_for_frontier and not scoped_hard_abort and d_session and d_usable and d_sound and budget.available():
            td = _verify_unit(
                source_text=source_text, baseline_candidates=baseline_candidates,
                accepted_candidates=[], unit=unit, unit_candidates=unit_candidates,
                loop_hints=[], assertions=[], baseline_session=d_session,
                comparison_baseline_report=d_report, stage_b=stage_b, budget=budget,
                label=f"RES_{index:03d}_D_DIRECT", phase="DIRECT",
                trial_timeout_seconds=wp_trial_timeout_seconds, progress=progress,
                proof_lane="D_DELTA",
            )
            okd, globd, graded, _ = grade_trial(td, "D_DELTA")
            # Prefer a global result immediately; keep comparison-grade D evidence
            # as fallback while the intrinsic lane gets a chance to prove truth
            # independent of D.
            if okd and globd:
                td["accepted"] = True; td["metric_admission_grade"] = graded
                trials.append({k:v for k,v in td.items() if k != "candidate_report"})
                accepted, accepted_global_flag, accepted_grade, accepted_lane, accepted_phase = True, True, graded, "D_DELTA", "DIRECT"
            else:
                if okd:
                    comparison_fallback = (td, graded)
                    td["comparison_grade_available"] = graded
                td["accepted"] = False; td["metric_admission_grade"] = "REJECTED"
                trials.append({k:v for k,v in td.items() if k != "candidate_report"})
                failure_trials.append(td)

        # Lane B: target-local selected-D context.  This is useful when the full
        # D baseline is unavailable/proof-hard but the candidate legitimately
        # depends on D preconditions or direct-callee summaries.  The local
        # context is itself Stage-A audited before use; no unproved sidecar is
        # injected as a trusted assumption.
        if not accepted and not defer_deep_fallback_for_frontier and not local_attempted and budget.available():
            lsession, lcandidates, lreport = local_context_for(str(unit.get("target_function", "")))
            if lsession is not None and lreport:
                tl = _verify_unit(
                    source_text=source_text, baseline_candidates=lcandidates, accepted_candidates=[],
                    unit=unit, unit_candidates=unit_candidates, loop_hints=[], assertions=[],
                    baseline_session=lsession, comparison_baseline_report=lreport, stage_b=stage_b, budget=budget,
                    label=f"RES_{index:03d}_L_DIRECT", phase="DIRECT",
                    trial_timeout_seconds=wp_trial_timeout_seconds, progress=progress, proof_lane="LOCAL_D_CONTEXT",
                )
                tl["target_function"] = str(unit.get("target_function", ""))
                okl, globl, gradel, _ = grade_trial(tl, "LOCAL_D_CONTEXT")
                if okl:
                    tl["accepted"] = True; tl["metric_admission_grade"] = gradel
                    trials.append({k:v for k,v in tl.items() if k != "candidate_report"})
                    accepted, accepted_global_flag, accepted_grade, accepted_lane, accepted_phase = True, False, gradel, "LOCAL_D_CONTEXT", "DIRECT"
                else:
                    tl["accepted"] = False; tl["metric_admission_grade"] = "REJECTED"
                    trials.append({k:v for k,v in tl.items() if k != "candidate_report"}); failure_trials.append(tl)

        # Lane C: intrinsic E truth.  This runs even when D audit failed, and it
        # also acts as a stronger fallback when D/local context is proof-hard.
        if not accepted and not breadth_primary_attempted and not defer_deep_fallback_for_frontier and not scoped_hard_abort and intrinsic_session and intrinsic_usable and intrinsic_sound and budget.available():
            ti = _verify_unit(
                source_text=source_text, baseline_candidates=[], accepted_candidates=[],
                unit=unit, unit_candidates=unit_candidates, loop_hints=[], assertions=[],
                baseline_session=intrinsic_session, comparison_baseline_report=intrinsic_session.report,
                stage_b=stage_b, budget=budget, label=f"RES_{index:03d}_I_DIRECT",
                phase="DIRECT", trial_timeout_seconds=wp_trial_timeout_seconds,
                progress=progress, proof_lane="INTRINSIC_E",
            )
            oki, globi, gradei, _ = grade_trial(ti, "INTRINSIC_E")
            if oki and globi:
                ti["accepted"] = True; ti["metric_admission_grade"] = gradei
                trials.append({k:v for k,v in ti.items() if k != "candidate_report"})
                accepted, accepted_global_flag, accepted_grade, accepted_lane, accepted_phase = True, True, gradei, "INTRINSIC_E", "DIRECT"
            else:
                if oki and comparison_fallback is None:
                    comparison_fallback = (ti, gradei)
                    ti["comparison_grade_available"] = gradei
                ti["accepted"] = False; ti["metric_admission_grade"] = "REJECTED"
                trials.append({k:v for k,v in ti.items() if k != "candidate_report"})
                failure_trials.append(ti)

        # Proof-carrying scaffold retry: prefer the intrinsic lane because it
        # proves the E clause without depending on D's generated assumptions.
        family_frontier_covered = not bool(protected_semantic_families - attempted_semantic_families)
        allow_scaffold = bool(
            focus_supported
            or len(protected_semantic_families) <= 1
            or family_frontier_covered
        )
        if not accepted and not defer_deep_fallback_for_frontier and allow_scaffold:
            scaffold_basis = next((t for t in reversed(failure_trials) if _should_scaffold(t, unit_candidates)), None)
            if scaffold_basis is not None:
                representative = unit_candidates[0]
                scaffold = synthesize_scaffolds(stage_d=stage_d, candidate=representative, max_hints=max_scaffold_hints_per_unit)
                loop_hints = [x for x in as_list(scaffold.get("loop_invariants")) if isinstance(x, Mapping)]
                assertions = [x for x in as_list(scaffold.get("assertions")) if isinstance(x, Mapping)]
                if loop_hints or assertions:
                    scaffold_retries += 1
                    lane_order: List[Tuple[str, Any, Sequence[Mapping[str, Any]], Mapping[str, Any]]] = []
                    fi_session, fi_report = focused_intrinsic_for(str(unit.get("target_function", "")))
                    if fi_session is not None and fi_report:
                        lane_order.append(("FOCUSED_INTRINSIC_E", fi_session, [], fi_report))
                    if intrinsic_session and intrinsic_usable and intrinsic_sound:
                        lane_order.append(("INTRINSIC_E", intrinsic_session, [], intrinsic_session.report))
                    if d_session and d_usable and d_sound:
                        lane_order.append(("D_DELTA", d_session, baseline_candidates, d_report))
                    for lane, session, prefix, base_report in lane_order:
                        if accepted or not budget.available():
                            break
                        ts = _verify_unit(
                            source_text=source_text, baseline_candidates=prefix, accepted_candidates=[],
                            unit=unit, unit_candidates=unit_candidates, loop_hints=loop_hints,
                            assertions=assertions, baseline_session=session,
                            comparison_baseline_report=base_report, stage_b=stage_b, budget=budget,
                            label=f"RES_{index:03d}_{'FI' if lane=='FOCUSED_INTRINSIC_E' else ('I' if lane=='INTRINSIC_E' else 'D')}_SCAFFOLD",
                            phase="SCAFFOLDED", trial_timeout_seconds=wp_trial_timeout_seconds,
                            progress=progress, proof_lane=lane,
                        )
                        oks, globs, grades, _ = grade_trial(ts, lane)
                        if oks and globs:
                            ts["accepted"] = True; ts["metric_admission_grade"] = grades; ts["scaffold"] = scaffold
                            trials.append({k:v for k,v in ts.items() if k != "candidate_report"})
                            accepted, accepted_global_flag, accepted_grade, accepted_lane, accepted_phase = True, True, grades, lane, "SCAFFOLDED"
                            scaffold_success += 1
                            accepted_loop_hints.extend(loop_hints); accepted_assertions.extend(assertions)
                            accepted_scaffold_records.append({
                                "unit_id": str(unit.get("unit_id", "")), "candidate_ids": unit_ids,
                                "grade": grades, "proof_lane": lane,
                                "loop_invariants": loop_hints, "assertions": assertions,
                            })
                        else:
                            if oks and lane != "FOCUSED_INTRINSIC_E" and comparison_fallback is None:
                                comparison_fallback = (ts, grades)
                                ts["comparison_grade_available"] = grades
                            ts["accepted"] = False; ts["metric_admission_grade"] = "REJECTED"; ts["scaffold"] = scaffold
                            trials.append({k:v for k,v in ts.items() if k != "candidate_report"})

        # Only after all global routes have failed may a clean comparison-grade
        # delta be admitted.  This preserves the E6 comparison mode without
        # sacrificing the stronger intrinsic proof opportunity.
        if not accepted and not defer_deep_fallback_for_frontier and comparison_fallback is not None:
            tf, gradef = comparison_fallback
            accepted, accepted_global_flag, accepted_grade = True, False, gradef
            accepted_lane = str(tf.get("proof_lane", "D_DELTA")); accepted_phase = str(tf.get("phase", "DIRECT"))
            # Record an explicit admission event instead of mutating an earlier
            # already-recorded trial, keeping audit history append-only.
            trials.append({
                "label": f"RES_{index:03d}_COMPARISON_ADMISSION", "phase": "ADMISSION",
                "proof_lane": accepted_lane, "unit_id": str(unit.get("unit_id", "")),
                "candidate_ids": unit_ids, "status": str(tf.get("status", "")),
                "accepted": True, "metric_admission_grade": gradef,
                "reason": "No global proof lane succeeded; admitted clean comparison-grade delta already witnessed above.",
                "proof_impact": dict(as_mapping(tf.get("proof_impact"))),
            })

        # A logically entailed child can be easier for WP than its intended
        # residual parent, but proving the child does not establish that the
        # source semantic gap has been closed.  E12.10 admitted such children as
        # full Stage-E clauses (e.g. a remainder inequality entailed by a richer
        # Euclidean relation), which can increase Precision/Recall noise.  Keep
        # the certificate as proof guidance, but do not close the gap or emit the
        # weakening into metric-facing final.c.
        if accepted and _unit_is_proof_only_weakening(unit_candidates):
            certified_proof_only_ids.extend(unit_ids)
            if accepted_global_flag:
                certified_proof_only_global_ids.extend(unit_ids)
            utility_profiles = [
                metric_utility_profile(c, candidates=candidates, proof_only=True, entailed_by_d=False, entailed_reason="", unit=unit)
                for c in unit_candidates
            ]
            metric_promotable = bool(utility_profiles) and all(bool(x.get("promotable", False)) for x in utility_profiles)
            certified_proof_only_units.append({
                **dict(unit),
                "grade": accepted_grade,
                "proof_lane": accepted_lane,
                "phase": accepted_phase,
                "classification": "CERTIFIED_HIGH_UTILITY_WEAKENING" if metric_promotable else "CERTIFIED_PROOF_ONLY_WEAKENING",
                "metric_facing": bool(metric_promotable),
                "metric_utility_profiles": utility_profiles,
            })
            if metric_promotable:
                for _profile in utility_profiles:
                    _cid = str(_profile.get("candidate_id", ""))
                    _u = as_mapping(_profile.get("utility"))
                    if _cid and bool(_u.get("promotable")):
                        metric_utility_admissions[_cid] = {
                            **dict(_u),
                            "source": "RESIDUAL_CERTIFICATION_POST_WP",
                            "wp_certified": True,
                            "unit_id": str(unit.get("unit_id", "")),
                            "proof_lane": accepted_lane,
                            "phase": accepted_phase,
                        }
            if not metric_promotable:
                trials.append({
                    "label": f"RES_{index:03d}_PROOF_ONLY_ADMISSION",
                    "phase": "UTILITY_GUARD",
                    "proof_lane": accepted_lane,
                    "unit_id": str(unit.get("unit_id", "")),
                    "candidate_ids": unit_ids,
                    "status": "CERTIFIED_PROOF_ONLY_WEAKENING",
                    "accepted": False,
                    "metric_admission_grade": "PROOF_ONLY_NONMETRIC",
                    "reason": "Certified consequence lacks enough residual/source utility for metric-facing admission; proof evidence is retained without claiming semantic-gap closure.",
                    "metric_utility_profiles": utility_profiles,
                })
                continue
            # High-evidence consequences can contribute to external metric recall,
            # but they still do not fully close the stronger parent semantic gap.
            trials.append({
                "label": f"RES_{index:03d}_HIGH_UTILITY_CONSEQUENCE_ADMISSION",
                "phase": "UTILITY_GUARD",
                "proof_lane": accepted_lane,
                "unit_id": str(unit.get("unit_id", "")),
                "candidate_ids": unit_ids,
                "status": "CERTIFIED_HIGH_UTILITY_WEAKENING",
                "accepted": True,
                "metric_admission_grade": "HIGH_EVIDENCE_PARTIAL_SEMANTIC_COVERAGE",
                "reason": "WP-certified proof consequence retains strong proof-demand/source evidence and is admitted as metric-facing partial coverage; original gap remains open.",
                "metric_utility_profiles": utility_profiles,
            })
            accepted_ids.extend(unit_ids); accepted_candidates.extend(unit_candidates)
            if accepted_lane == "LOCAL_D_CONTEXT":
                accepted_local_context.extend(unit_ids)
            if accepted_global_flag:
                accepted_global.extend(unit_ids)
                if accepted_lane == "D_DELTA":
                    accepted_global_d.extend(unit_ids)
                else:
                    accepted_global_intrinsic.extend(unit_ids)
                    if accepted_lane == "FOCUSED_INTRINSIC_E":
                        accepted_focused_intrinsic.extend(unit_ids)
            else:
                accepted_comparison.extend(unit_ids)
            if accepted_phase == "DIRECT":
                direct_success += 1
            accepted_units.append({**dict(unit), "grade": accepted_grade, "proof_lane": accepted_lane, "phase": accepted_phase, "partial_semantic_coverage": True})
            fn = str(unit.get("target_function", ""))
            accepted_semantic_by_function.setdefault(fn, []).extend(unit_candidates)
            # Intentionally do NOT update certified_gap_atoms / demand closure: a
            # strict consequence is useful output but not a proof that the stronger
            # residual obligation has been completely recovered.
            continue

        if accepted:
            if bool(unit.get("coalesced_probe", False)):
                coalesced_probe_successes += 1
            accepted_ids.extend(unit_ids); accepted_candidates.extend(unit_candidates)
            if accepted_lane == "LOCAL_D_CONTEXT":
                accepted_local_context.extend(unit_ids)
            if accepted_global_flag:
                accepted_global.extend(unit_ids)
                if accepted_lane == "D_DELTA":
                    accepted_global_d.extend(unit_ids)
                else:
                    accepted_global_intrinsic.extend(unit_ids)
                    if accepted_lane == "FOCUSED_INTRINSIC_E":
                        accepted_focused_intrinsic.extend(unit_ids)
            else:
                accepted_comparison.extend(unit_ids)
            if accepted_phase == "DIRECT": direct_success += 1
            accepted_units.append({**dict(unit), "grade": accepted_grade, "proof_lane": accepted_lane, "phase": accepted_phase})
            fn = str(unit.get("target_function", ""))
            accepted_semantic_by_function.setdefault(fn, []).extend(unit_candidates)
            unit_fragments = set(str(x) for x in as_list(unit.get("semantic_fragment_ids")) if str(x))
            partial_atoms = set(str(x) for x in as_list(unit.get("partial_semantic_atom_ids")) if str(x))
            certified_fragments.update(unit_fragments)
            for aid in unit_gap_atoms - partial_atoms:
                certified_gap_atoms.add(aid)
                certified_variant_counts[aid] = certified_variant_counts.get(aid, 0) + 1
            for did in unit_demand_ids:
                certified_demand_variant_counts[did] = certified_demand_variant_counts.get(did, 0) + 1
            for aid in unit_refinement_atoms:
                certified_refinement_variant_counts[aid] = certified_refinement_variant_counts.get(aid, 0) + 1
            for aid in partial_atoms:
                required = fragment_requirements.get(aid, set())
                if required and required.issubset(certified_fragments) and aid not in certified_gap_atoms:
                    certified_gap_atoms.add(aid)
                    certified_variant_counts[aid] = certified_variant_counts.get(aid, 0) + 1
        else:
            rejected_units.append({
                "unit_id": unit.get("unit_id"), "candidate_ids": unit_ids,
                "status": "FRONTIER_FALLBACK_DEFERRED" if defer_deep_fallback_for_frontier else (str(failure_trials[-1].get("status", "")) if failure_trials else "NO_PROOF_LANE"),
                "reason": "Deeper full-TU fallbacks deferred to preserve first-pass proof coverage for remaining residual units." if defer_deep_fallback_for_frontier else (str(failure_trials[-1].get("reason", "")) if failure_trials else "No usable proof lane/budget."),
                "scaffold_retry": "ATTEMPTED" if any(str(t.get("phase", "")) == "SCAFFOLDED" for t in trials[-4:]) else "NOT_APPLICABLE",
                "frontier_budget_reservation": bool(defer_deep_fallback_for_frontier),
            })

    accepted_ids = sorted_unique(accepted_ids)
    accepted_global = sorted_unique(accepted_global)
    accepted_global_d = sorted_unique(accepted_global_d)
    accepted_global_intrinsic = sorted_unique(accepted_global_intrinsic)
    accepted_focused_intrinsic = sorted_unique(accepted_focused_intrinsic)
    accepted_comparison = sorted_unique(accepted_comparison)
    certified_global_before_metric = list(accepted_global)
    certified_global_intrinsic_before_metric = list(accepted_global_intrinsic)
    certified_proof_only_ids = sorted_unique(certified_proof_only_ids)
    certified_proof_only_global_ids = sorted_unique(certified_proof_only_global_ids)

    # After E0, residual Stage E is still not a second Stage-D generator.  It is
    # strictly non-contracting relative to the precision-guarded D baseline and
    # admits only novelty-gated, certified residual additions.  The exact D
    # emission remains separately preserved in baselineD.c for D-only ablation.
    portfolio = refine_portfolio(
        baseline_ids=baseline_ids, accepted_e_ids=accepted_ids, candidates=candidates,
        metric_utility_admissions=metric_utility_admissions,
        semantic_role_dominance_pruning=semantic_role_dominance_pruning,
    )
    final_replay = materialize_refined_portfolio(
        source_text=source_text, baseline=d_baseline,
        retained_baseline_ids=as_list(portfolio.get("final_retained_d_ids")),
        accepted_addition_ids=as_list(portfolio.get("accepted_novel_e_ids")), candidates=candidates,
    )
    accepted_ids = sorted_unique(as_list(portfolio.get("accepted_novel_e_ids")))
    accepted_set = set(accepted_ids)
    accepted_global = sorted_unique(x for x in accepted_global if x in accepted_set)
    accepted_global_d = sorted_unique(x for x in accepted_global_d if x in accepted_set)
    accepted_global_intrinsic = sorted_unique(x for x in accepted_global_intrinsic if x in accepted_set)
    accepted_focused_intrinsic = sorted_unique(x for x in accepted_focused_intrinsic if x in accepted_set)
    accepted_local_context = sorted_unique(x for x in accepted_local_context if x in accepted_set)
    accepted_comparison = sorted_unique(x for x in accepted_comparison if x in accepted_set)
    accepted_units = [u for u in accepted_units if set(str(x) for x in as_list(u.get("candidate_ids")) if str(x)) & accepted_set]
    delta_replay = materialize_stage_e_delta_only(
        source_text=source_text, accepted_addition_ids=accepted_ids, candidates=candidates,
    )
    certified_nonmetric_ids = sorted_unique(as_list(portfolio.get("certified_nonmetric_e_ids")))
    if d_cert:
        trusted_portfolio = refine_portfolio(
            baseline_ids=baseline_ids, accepted_e_ids=certified_global_before_metric, candidates=candidates,
            include_nonmetric_certified=True, metric_utility_admissions=metric_utility_admissions,
            semantic_role_dominance_pruning=semantic_role_dominance_pruning,
        )
        trusted_replay = materialize_refined_portfolio(
            source_text=source_text, baseline=d_baseline,
            retained_baseline_ids=as_list(trusted_portfolio.get("final_retained_d_ids")),
            accepted_addition_ids=as_list(trusted_portfolio.get("accepted_novel_e_ids")), candidates=candidates,
        )
        trusted_text = trusted_replay.source_text
        trusted_scope = "CERTIFICATION_ELIGIBLE_REFINED_D_PORTFOLIO_PLUS_GLOBAL_E"
    else:
        # When D itself is not globally certification-eligible, do not label D as
        # trusted.  Emit only E clauses proven intrinsically from the implementation.
        trusted_replay = materialize_stage_e_delta_only(
            source_text=source_text, accepted_addition_ids=certified_global_intrinsic_before_metric, candidates=candidates,
        )
        trusted_text = trusted_replay.source_text
        trusted_scope = "ORIGINAL_C_PLUS_GLOBALLY_INTRINSIC_E_ONLY"
    atomic_write_text(final_out, final_replay.source_text)
    atomic_write_text(delta_out, delta_replay.source_text)
    atomic_write_text(trusted_out, trusted_text)

    proof_base = [candidates[x] for x in as_list(portfolio.get("final_retained_d_ids")) if x in candidates] if d_cert else []
    proof_candidate_ids = sorted_unique(
        (certified_global_before_metric if d_cert else certified_global_intrinsic_before_metric)
        + certified_proof_only_global_ids
    )
    proof_text, proof_manifest = materialize_proof_witness(
        source_text,
        interface_candidates=list(proof_base) + [candidates[x] for x in proof_candidate_ids if x in candidates],
        loop_invariants=accepted_loop_hints, assertions=accepted_assertions,
    )
    atomic_write_text(proof_out, proof_text)

    final_ids = sorted_unique(as_list(portfolio.get("final_candidate_ids")))
    final_keys = _candidate_semantic_keys(final_ids, candidates)
    # StageE.12.14 is non-contracting relative to the precision-guarded D baseline.
    # The exact Stage-D baseline remains separately emitted for D-only ablation.
    baseline_theory_preserved = bool(portfolio.get("baseline_semantic_theory_preserved", False))
    guarded_d_preserved = bool(final_replay.manifest.get("stage_d_baseline_inclusion_preserved", False))
    baseline_artifact_preserved = True

    residual_d_ids = set(str(x) for x in as_list(residual.get("residual_stage_c_demand_ids")) if str(x))
    residual_c_ids = set(str(x) for x in as_list(residual.get("residual_completion_slot_ids")) if str(x))
    accepted_d_ids = set(str(x) for u in accepted_units for x in as_list(u.get("residual_demand_ids")) if str(x)) & residual_d_ids
    accepted_c_ids = set(str(x) for u in accepted_units for x in as_list(u.get("residual_completion_slot_ids")) if str(x)) & residual_c_ids
    residual_features = set((str(u.get("target_function", "")), str(f)) for u in units for f in as_list(u.get("residual_features")) if str(f))
    accepted_features = set((str(u.get("target_function", "")), str(f)) for u in accepted_units for f in as_list(u.get("residual_features")) if str(f))
    recoverable_c_ids = set(str(x) for x in as_list(recovery.get("recoverable_completion_slot_ids")) if str(x)) & residual_c_ids
    recoverable_d_ids = set(str(x) for x in as_list(recovery.get("recoverable_stage_c_demand_ids")) if str(x)) & residual_d_ids
    semantic_gap_ids = set(str(x) for x in as_list(semantic_gap.get("gap_atom_ids")) if str(x))
    recoverable_semantic_ids = set(str(x) for x in as_list(recovery.get("recoverable_semantic_atom_ids")) if str(x)) & semantic_gap_ids
    accepted_fragment_ids = set(str(x) for u in accepted_units for x in as_list(u.get("semantic_fragment_ids")) if str(x))
    accepted_semantic_ids: Set[str] = set()
    for u in accepted_units:
        aids = set(str(x) for x in as_list(u.get("semantic_gap_atom_ids")) if str(x))
        partial = set(str(x) for x in as_list(u.get("partial_semantic_atom_ids")) if str(x))
        accepted_semantic_ids.update(aids - partial)
    for aid, required in fragment_requirements.items():
        if required and required.issubset(accepted_fragment_ids):
            accepted_semantic_ids.add(aid)
    accepted_semantic_ids &= semantic_gap_ids

    spec = _spec_payload(
        module_name=module, source_file=str(source), baseline_out=baseline_out, guarded_out=guarded_out,
        final_out=final_out, delta_out=delta_out,
        exact_baseline_ids=as_list(exact_d_baseline.manifest.get("effective_stage_d_candidate_ids")),
        guarded_baseline_ids=baseline_ids,
        accepted_global=accepted_global, accepted_comparison=accepted_comparison,
        candidates=candidates, residual_map=residual,
    )
    spec["precision_guard"] = {
        k: v for k, v in precision_guard.items() if k not in {"guarded_baseline", "effective_stage_d", "replacement_candidates"}
    }
    spec["precision_guard_replacement_candidate_ids"] = sorted_unique(as_list(precision_guard.get("replacement_candidate_ids")))
    spec["precision_guard_removed_stage_d_candidate_ids"] = sorted_unique(as_list(precision_guard.get("removed_stage_d_candidate_ids")))
    spec["stage_e_global_d_delta_candidate_ids"] = accepted_global_d
    spec["stage_e_global_intrinsic_candidate_ids"] = accepted_global_intrinsic
    spec["stage_e_certified_nonmetric_candidate_ids"] = certified_nonmetric_ids
    spec["stage_e_certified_proof_only_candidate_ids"] = certified_proof_only_ids
    spec["stage_e_certified_proof_only_units"] = certified_proof_only_units
    spec["stage_e_focused_intrinsic_candidate_ids"] = accepted_focused_intrinsic
    spec["stage_e_local_context_candidate_ids"] = sorted_unique(accepted_local_context)
    spec["stage_e_refined_final_candidate_ids"] = final_ids
    spec["effective_candidate_ids"] = final_ids
    spec["effective_candidates"] = [dict(candidates[x]) for x in final_ids if x in candidates]
    spec["portfolio_refinement"] = portfolio
    spec["trusted_scope"] = trusted_scope
    atomic_write_json(spec_out, spec, compact=False)

    total = time.monotonic() - started
    certified_target_ids: Set[str] = set()
    for _trial in trials:
        for _cid, _cert in as_mapping(_trial.get("direct_target_property_certificates")).items():
            if bool(as_mapping(_cert).get("certified")):
                certified_target_ids.add(str(_cid))
    residual_direct_target_certificates = len(certified_target_ids)
    accepted_clause_count = len(accepted_ids)
    attempted_units = len([u for u in units if any(set(as_list(u.get("candidate_ids"))) & set(as_list(t.get("candidate_ids"))) for t in trials if str(t.get("phase")) == "DIRECT")])
    annotation_error_trials = sum(1 for t in trials if "ANNOTATION_ERROR" in str(as_mapping(t.get("verifier_execution")).get("stdout_tail", "")))
    candidate_type_rejections = int(as_mapping(recovery.get("summary")).get("num_annotation_type_rejections", 0) or 0)
    bridge = bridge_report(stage_b)
    d_audit_state = "GLOBAL_CERTIFICATION_ELIGIBLE" if d_cert else "COMPARISON_USABLE" if d_usable and d_sound else "UNUSABLE_NON_BLOCKING"
    precision_guard_report = {
        k: v for k, v in precision_guard.items()
        if k not in {"guarded_baseline", "effective_stage_d"}
    }
    residual_llm_summary = as_mapping(as_mapping(recovery.get("abductive_synthesis")).get("summary"))
    residual_llm_calls = int(residual_llm_summary.get("num_calls", 0) or 0)
    total_llm_calls = precision_guard_llm_calls + residual_llm_calls
    llm_transport_failures = int(precision_guard_summary.get("num_llm_transport_failures", 0) or 0) + int(residual_llm_summary.get("num_llm_transport_failures", 0) or 0)
    llm_nonempty_responses = int(precision_guard_summary.get("num_llm_nonempty_responses", 0) or 0) + int(residual_llm_summary.get("num_llm_nonempty_responses", 0) or 0)
    llm_empty_responses = int(precision_guard_summary.get("num_llm_empty_responses", 0) or 0) + int(residual_llm_summary.get("num_llm_empty_responses", 0) or 0)
    llm_parse_failures = int(precision_guard_summary.get("num_llm_parse_failures", 0) or 0) + int(residual_llm_summary.get("num_llm_parse_failures", 0) or 0)
    llm_parse_recoveries = int(precision_guard_summary.get("num_llm_parse_recoveries", 0) or 0) + int(residual_llm_summary.get("num_llm_parse_recoveries", 0) or 0)
    llm_normal_data_responses = int(precision_guard_summary.get("num_llm_normal_data_responses", 0) or 0) + int(residual_llm_summary.get("num_llm_normal_data_responses", 0) or 0)
    precision_removed_ids = sorted_unique(as_list(precision_guard.get("removed_stage_d_candidate_ids")))
    precision_replacement_ids = sorted_unique(as_list(precision_guard.get("replacement_candidate_ids")))
    exact_d_ids = sorted_unique(as_list(exact_d_baseline.manifest.get("effective_stage_d_candidate_ids")))
    precision_hard_changed_ids = sorted_unique(as_list(precision_guard.get("hard_changed_stage_d_candidate_ids")))
    exact_d_semantic_theory_preserved = not bool(precision_hard_changed_ids)
    if accepted_ids:
        work_outcome = "PRECISION_GUARDED_D_PLUS_RESIDUAL_E" if (precision_removed_ids or precision_replacement_ids) else "RESIDUAL_E_REFINED"
    elif precision_removed_ids or precision_replacement_ids:
        work_outcome = "PRECISION_GUARDED_D_ONLY"
    else:
        work_outcome = "NO_SEMANTIC_PORTFOLIO_CHANGE"

    zero_addition_analysis = _classify_zero_addition(
        accepted_count=len(accepted_ids), semantic_gap_count=len(semantic_gap_ids),
        residual_demand_facet_count=int(as_mapping(recovery.get("summary")).get("num_residual_demand_opportunities",0) or 0),
        semantic_depth_unit_count=int(as_mapping(recovery.get("summary")).get("num_semantic_depth_refinement_units",0) or 0),
        unit_count=len(units), pre_wp_rejections=int(as_mapping(recovery.get("summary")).get("num_pre_wp_admissibility_rejections",0) or 0),
        trials=trials, rejected_units=rejected_units, budget=budget,
    )

    return {
        "run_status": "COMPLETED" if baseline_artifact_preserved and baseline_theory_preserved else "FINALIZATION_ERROR",
        "input_validation": validation,
        "stage_a_runtime_probe": stage_a_probe,
        "augmentation_gate": {
            "policy_version": TRUST_POLICY_VERSION, "mode": gate_mode,
            "passed": True, "d_baseline_audit_is_hard_gate": False,
            "d_baseline_report_usable": d_usable, "d_baseline_soundness_clear": d_sound,
            "d_baseline_certification_eligible": d_cert,
            "intrinsic_report_usable": intrinsic_usable,
            "intrinsic_soundness_clear": intrinsic_sound,
            "intrinsic_certification_eligible": intrinsic_cert,
        },
        "precision_guard": precision_guard_report,
        "stage_d_baseline": {
            "policy_version": STAGE_D_BASELINE_REPLAY_POLICY_VERSION,
            "exact_replay": dict(exact_d_baseline.manifest),
            "effective_guarded_replay": dict(d_baseline.manifest),
            "replay": dict(exact_d_baseline.manifest),
            "stage_a_execution": d_execution,
            "stage_a_audit_error": d_audit_error,
            "stage_a_report_summary": dict(as_mapping(d_report.get("summary"))),
            "exact_d_pre_guard_stage_a_execution": exact_d_execution,
            "exact_d_pre_guard_stage_a_audit_error": exact_d_audit_error,
            "exact_d_pre_guard_stage_a_report_summary": dict(as_mapping(exact_d_report.get("summary"))),
            "report_usable": d_usable, "soundness_clear": d_sound,
            "certification_eligible": d_cert, "audit_state": d_audit_state,
            "audit_is_hard_gate": False,
            "baseline_c_path": str(Path(baseline_out).resolve()),
            "baseline_c_sha256": sha256_file(baseline_out),
            "guarded_baseline_c_path": str(Path(guarded_out).resolve()),
            "guarded_baseline_c_sha256": sha256_file(guarded_out),
            "stage_d_preview_c_consumed": False,
        },
        "intrinsic_baseline": {
            "origin": str(intrinsic_session.origin) if intrinsic_session else "UNAVAILABLE",
            "error": intrinsic_error,
            "report_usable": intrinsic_usable, "soundness_clear": intrinsic_sound,
            "certification_eligible": intrinsic_cert,
            "execution": dict(intrinsic_session.execution) if intrinsic_session else {},
        },
        "evidence_bridge": bridge,
        "residual_frontier": {
            "policy": "NON_SHRINKING_EXACT_D_UNION_PRECISION_GUARD_REOPENED",
            "exact_d_gap_atom_ids": list(as_list(semantic_gap.get("exact_d_gap_atom_ids"))),
            "guarded_d_gap_atom_ids": list(as_list(semantic_gap.get("guarded_d_gap_atom_ids"))),
            "precision_guard_reopened_gap_atom_ids": list(as_list(semantic_gap.get("precision_guard_reopened_gap_atom_ids"))),
            "residual_frontier_non_shrinking": bool(as_mapping(semantic_gap.get("summary")).get("residual_frontier_non_shrinking", False)),
            "residual_proof_budget_protected": bool(protect_residual_proof_budget),
        },
        "zero_addition_analysis": zero_addition_analysis,
        "residual_coverage": residual,
        "semantic_gap": semantic_gap,
        "candidate_recovery": {
            "policy_version": CANDIDATE_RECOVERY_POLICY_VERSION,
            "summary": dict(as_mapping(recovery.get("summary"))), "units": units,
            "candidate_ids": list(recovery.get("candidate_ids", [])),
            "recoverable_semantic_atom_ids": list(recovery.get("recoverable_semantic_atom_ids", [])),
            "recoverable_completion_slot_ids": list(recovery.get("recoverable_completion_slot_ids", [])),
            "recoverable_stage_c_demand_ids": list(recovery.get("recoverable_stage_c_demand_ids", [])),
            "diagnostics": list(recovery.get("diagnostics", [])),
            "source_recovery_diagnostics": list(recovery.get("source_recovery_diagnostics", [])),
            "abductive_synthesis": dict(as_mapping(recovery.get("abductive_synthesis"))),
            "coalesced_certification_probes": list(as_list(recovery.get("coalesced_certification_probes"))),
            "llm_used": bool(recovery.get("llm_used", False)), "oracle_used": False,
        },
        "delta_certification": {
            "policy_version": AUGMENTATION_POLICY_VERSION, "trials": trials,
            "accepted_units": accepted_units, "rejected_units": rejected_units,
            "accepted_candidate_ids": accepted_ids,
            "accepted_global_candidate_ids": accepted_global,
            "accepted_global_d_delta_candidate_ids": accepted_global_d,
            "accepted_global_intrinsic_candidate_ids": accepted_global_intrinsic,
            "accepted_focused_intrinsic_candidate_ids": accepted_focused_intrinsic,
            "accepted_local_context_candidate_ids": sorted_unique(accepted_local_context),
            "accepted_comparison_candidate_ids": accepted_comparison,
            "comparison_baseline": "FOCUSED_FIRST_D_LOCAL_OR_INTRINSIC_IMPLEMENTATION",
            "candidate_units_are_independently_certified": True,
            "max_certified_variants_per_atom": variant_cap,
            "certified_variant_counts": {k: certified_variant_counts[k] for k in sorted(certified_variant_counts)},
            "certified_refinement_variant_counts": {k: certified_refinement_variant_counts[k] for k in sorted(certified_refinement_variant_counts)},
            "certified_demand_variant_counts": {k: certified_demand_variant_counts[k] for k in sorted(certified_demand_variant_counts)},
            "num_additional_certified_semantic_variants": sum(max(0, int(v)-1) for v in certified_variant_counts.values()),
            "num_additional_certified_demand_variants": sum(max(0, int(v)-1) for v in certified_demand_variant_counts.values()),
            "coalesced_certification_enabled": bool(coalesced_certification_enabled),
            "stage_a_function_focus_supported": focus_supported,
            "stage_a_focus_capability": dict(as_mapping(_focus_capability)),
            "focused_intrinsic_requires_composition_regression": True,
            "num_focused_intrinsic_precertificates": sum(1 for t in trials if str(t.get("metric_admission_grade", "")) == "INTRINSIC_PRECERTIFICATE_ONLY"),
            "num_focused_composition_certificates": sum(1 for t in trials if str(t.get("metric_admission_grade", "")) == "FOCUSED_INTRINSIC_PLUS_D_COMPOSITION_CERTIFIED"),
            "num_focused_composition_failures": sum(1 for t in trials if str(t.get("proof_lane", "")) == "FOCUSED_COMPOSITION_D" and not bool(t.get("accepted", False))),
            "unscoped_frontier_first_scaffold_policy": "DEFER_SCAFFOLDS_UNTIL_SEMANTIC_FAMILY_FIRST_PASS" if not focus_supported else "FOCUSED_SCAFFOLDS_ENABLED",
            "unscoped_residual_lane_policy": "SEMANTIC_FAMILY_RESERVED_INTRINSIC_FIRST" if breadth_first_unscoped else "FULL_LANE_CASCADE",
            "num_unscoped_coalesced_probes_disabled": disabled_unscoped_coalesced_probes,
            "num_residual_semantic_families": len(protected_semantic_families),
            "num_semantic_family_first_round_units": semantic_family_first_round_count,
            "num_semantic_families_directly_attempted": len(attempted_semantic_families),
            "num_frontier_fallback_deferrals": sum(1 for r in rejected_units if bool(r.get("frontier_budget_reservation", False))),
            "num_coalesced_probe_successes": coalesced_probe_successes,
        },
        "focused_intrinsic_context": {
            "policy_version": LOCAL_CONTEXT_POLICY_VERSION,
            "focus_capability": dict(as_mapping(_focus_capability)),
            "admission_policy": "INTRINSIC_PRECERTIFICATE_THEN_D_COMPOSITION_REGRESSION_V1",
            "focused_verification_enabled": True,
            "contexts": {fn: {
                "report_usable": stage_a_report_usable(focused_intrinsic_reports.get(fn, {})) if focused_intrinsic_reports.get(fn) else False,
                "certification_eligible": stage_a_certification_eligible(focused_intrinsic_reports.get(fn, {})) if focused_intrinsic_reports.get(fn) else False,
                "authoritative_empty_baseline": stage_a_authoritative_empty(focused_intrinsic_reports.get(fn, {})) if focused_intrinsic_reports.get(fn) else False,
                "focused_verification": bool(as_mapping(focused_intrinsic_executions.get(fn, {})).get("focused_verification", False)),
                "wp_function_scope": list(as_list(as_mapping(focused_intrinsic_executions.get(fn, {})).get("wp_function_scope"))),
                "execution": focused_intrinsic_executions.get(fn, {}),
                "error": focused_intrinsic_errors.get(fn, ""),
            } for fn in sorted(set(focused_intrinsic_reports) | set(focused_intrinsic_errors))},
            "accepted_candidate_ids": accepted_focused_intrinsic,
        },
        "target_local_context": {
            "policy_version": LOCAL_CONTEXT_POLICY_VERSION,
            "focused_verification_enabled": True,
            "contexts": {fn: {
                "candidate_ids": [str(c.get("candidate_id", "")) for c in local_context_candidates.get(fn, [])],
                "report_usable": stage_a_report_usable(local_context_reports.get(fn, {})) if local_context_reports.get(fn) else False,
                "certification_eligible": stage_a_certification_eligible(local_context_reports.get(fn, {})) if local_context_reports.get(fn) else False,
                "authoritative_empty_baseline": stage_a_authoritative_empty(local_context_reports.get(fn, {})) if local_context_reports.get(fn) else False,
                "focused_verification": bool(as_mapping(local_context_executions.get(fn, {})).get("focused_verification", False)),
                "wp_function_scope": list(as_list(as_mapping(local_context_executions.get(fn, {})).get("wp_function_scope"))),
                "proof_context_functions": list(as_list(as_mapping(local_context_executions.get(fn, {})).get("proof_context_functions"))),
                "execution": local_context_executions.get(fn, {}),
                "error": local_context_errors.get(fn, ""),
            } for fn in sorted(set(local_context_candidates) | set(local_context_errors))},
            "accepted_candidate_ids": sorted_unique(accepted_local_context),
        },
        "proof_scaffolding": {
            "policy_version": SCAFFOLD_POLICY_VERSION,
            "accepted_scaffold_records": accepted_scaffold_records,
            "num_scaffold_retries": scaffold_retries,
            "num_accepted_assertions": len(accepted_assertions),
            "num_accepted_loop_invariants": len(accepted_loop_hints),
            "proof_only_scaffolds_excluded_from_metric_output": True,
            "proof_witness_materialization": proof_manifest,
        },
        "intrinsic_metrics": {
            "definition": "oracle-free Stage-E coverage/recoverability/proof metrics; external semantic quality is evaluated post hoc",
            "semantic_gap_recoverability": {
                "recoverable": len(recoverable_semantic_ids), "total": len(semantic_gap_ids), "value": _ratio(len(recoverable_semantic_ids), len(semantic_gap_ids)),
            },
            "semantic_gap_closure": {
                "closed": len(accepted_semantic_ids), "total": len(semantic_gap_ids), "value": _ratio(len(accepted_semantic_ids), len(semantic_gap_ids)),
            },
            "unique_semantic_atoms_per_accepted_clause": (len(accepted_semantic_ids) / accepted_clause_count) if accepted_clause_count else 0.0,
            "residual_stage_c_demand_recoverability": {
                "recoverable": len(recoverable_d_ids), "total": len(residual_d_ids), "value": _ratio(len(recoverable_d_ids), len(residual_d_ids)),
            },
            "residual_completion_recoverability": {
                "recoverable": len(recoverable_c_ids), "total": len(residual_c_ids), "value": _ratio(len(recoverable_c_ids), len(residual_c_ids)),
            },
            "residual_stage_c_demand_closure": {
                "closed": len(accepted_d_ids), "total": len(residual_d_ids), "value": _ratio(len(accepted_d_ids), len(residual_d_ids)),
            },
            "residual_completion_closure": {
                "closed": len(accepted_c_ids), "total": len(residual_c_ids), "value": _ratio(len(accepted_c_ids), len(residual_c_ids)),
            },
            "residual_feature_closure": {
                "closed": len(accepted_features & residual_features), "total": len(residual_features), "value": _ratio(len(accepted_features & residual_features), len(residual_features)),
            },
            "certified_unit_yield": {
                "accepted": len(accepted_units), "attempted": attempted_units, "value": _ratio(len(accepted_units), attempted_units),
            },
            "global_intrinsic_certification_share": {
                "intrinsic": len(accepted_global_intrinsic), "global_total": len(accepted_global), "value": _ratio(len(accepted_global_intrinsic), len(accepted_global)),
            },
            "proof_cost_seconds_per_accepted_clause": ((precision_guard_verifier_seconds + d_baseline_seconds + intrinsic_seconds + budget.verifier_seconds_used) / accepted_clause_count if accepted_clause_count else None),
            "candidate_verifier_seconds_per_accepted_clause": (budget.verifier_seconds_used / accepted_clause_count if accepted_clause_count else None),
            "precision_guard_verifier_seconds": precision_guard_verifier_seconds,
            "guarded_stage_d_baseline_audit_seconds": d_baseline_seconds,
            "stage_d_baseline_audit_seconds": d_baseline_seconds,
            "intrinsic_baseline_seconds": intrinsic_seconds,
            "stage_e_candidate_verifier_seconds": budget.verifier_seconds_used,
        },
        "portfolio_refinement": portfolio,
        "finalization": {
            "stage_d_baseline_artifact_preserved": baseline_artifact_preserved,
            "exact_stage_d_baseline_inclusion_preserved": not bool(precision_removed_ids),
            "guarded_stage_d_baseline_inclusion_preserved": guarded_d_preserved,
            "stage_d_baseline_inclusion_preserved": not bool(precision_removed_ids),
            "baseline_semantic_theory_preserved": baseline_theory_preserved,
            "guarded_baseline_semantic_theory_preserved": baseline_theory_preserved,
            "exact_stage_d_semantic_theory_preserved": exact_d_semantic_theory_preserved,
            "final_materialization": dict(final_replay.manifest),
            "delta_only_materialization": dict(delta_replay.manifest),
            "trusted_materialization": dict(trusted_replay.manifest),
            "trusted_scope": trusted_scope,
        },
        "outputs": {
            "stage_d_reconstructed_baseline_c": {"path": str(Path(baseline_out).resolve()), "sha256": sha256_file(baseline_out), "purpose": "D_ABLATION_BASELINE_RECONSTRUCTED_FROM_ORIGINAL_C_PLUS_STAGE_D_JSON"},
            "stage_e_precision_guarded_d_c": {"path": str(Path(guarded_out).resolve()), "sha256": sha256_file(guarded_out), "purpose": "D_PLUS_STAGE_E0_PRECISION_GUARD_ABLATION_BASELINE"},
            "stage_e_delta_only_c": {"path": str(Path(delta_out).resolve()), "sha256": sha256_file(delta_out), "purpose": "E_ONLY_DIAGNOSTIC_ABLATION_ARTIFACT", "used_as_synthesis_input": False},
            "stage_e_refined_final_c": {"path": str(Path(final_out).resolve()), "sha256": sha256_file(final_out), "purpose": "FINAL_STAGE_D_TO_E_REFINED_METRIC_INPUT"},
            "trusted_refined_stage_e_c": {"path": str(Path(trusted_out).resolve()), "sha256": sha256_file(trusted_out), "purpose": trusted_scope},
            "proof_carrying_witness_c": {"path": str(Path(proof_out).resolve()), "sha256": sha256_file(proof_out), "purpose": "GLOBAL_PROOF_WITNESS_WITH_PROOF_ONLY_SCAFFOLDS"},
            "specification_ir": {"path": str(Path(spec_out).resolve()), "sha256": sha256_file(spec_out), "schema_version": SPEC_SCHEMA_VERSION},
        },
        "summary": {
            "work_outcome": work_outcome,
            "stage_d_baseline_artifact_preserved": baseline_artifact_preserved,
            "exact_stage_d_baseline_inclusion_preserved": not bool(precision_removed_ids),
            "guarded_stage_d_baseline_inclusion_preserved": guarded_d_preserved,
            "stage_d_baseline_inclusion_preserved": not bool(precision_removed_ids),
            "baseline_semantic_theory_preserved": baseline_theory_preserved,
            "guarded_baseline_semantic_theory_preserved": baseline_theory_preserved,
            "exact_stage_d_semantic_theory_preserved": exact_d_semantic_theory_preserved,
            "final_is_refined_portfolio": True,
            "stage_d_preview_c_used": False, "oracle_used": False,
            "d_baseline_audit_is_hard_gate": False,
            "d_baseline_audit_state": d_audit_state,
            "augmentation_gate_mode": gate_mode,
            "global_proof_authority_unavailable": global_proof_authority_unavailable,
            "zero_addition_classification": str(zero_addition_analysis.get("classification","")),
            "zero_addition_expected": bool(zero_addition_analysis.get("zero_addition_expected",False)),
            "budget_increase_likely_useful": bool(zero_addition_analysis.get("budget_increase_likely_useful",False)),
            "precision_guard_enabled": bool(precision_guard_enabled),
            "precision_guard_status": str(precision_guard.get("status", "")),
            "precision_guard_theory_pruning_enabled": bool(precision_guard_theory_pruning),
            "semantic_role_dominance_pruning_enabled": bool(semantic_role_dominance_pruning),
            "residual_proof_budget_protected": bool(protect_residual_proof_budget),
            "residual_frontier_non_shrinking": bool(as_mapping(semantic_gap.get("summary")).get("residual_frontier_non_shrinking", False)),
            "num_exact_d_semantic_gap_atoms": int(as_mapping(semantic_gap.get("summary")).get("num_exact_d_semantic_gap_atoms", 0) or 0),
            "num_precision_guard_reopened_semantic_gap_atoms": int(as_mapping(semantic_gap.get("summary")).get("num_precision_guard_reopened_semantic_gap_atoms", 0) or 0),
            "demand_facet_abduction_enabled": bool(demand_facet_abduction_enabled),
            "proof_diversified_abduction_enabled": bool(proof_diversified_abduction_enabled),
            "semantic_depth_expansion_enabled": bool(semantic_depth_expansion_enabled),
            "num_semantic_depth_refinement_units": int(as_mapping(recovery.get("summary")).get("num_semantic_depth_refinement_units", 0) or 0),
            "num_certified_semantic_depth_refinements": sum(certified_refinement_variant_counts.values()),
            "num_residual_demand_facet_opportunities": int(as_mapping(recovery.get("summary")).get("num_residual_demand_opportunities", 0) or 0),
            "num_demand_facet_candidates": int(as_mapping(recovery.get("summary")).get("num_demand_facet_candidates", 0) or 0),
            "coalesced_certification_enabled": bool(coalesced_certification_enabled),
            "stage_a_function_focus_supported": focus_supported,
            "unscoped_frontier_first_scaffold_policy": "DEFER_SCAFFOLDS_UNTIL_SEMANTIC_FAMILY_FIRST_PASS" if not focus_supported else "FOCUSED_SCAFFOLDS_ENABLED",
            "unscoped_residual_lane_policy": "SEMANTIC_FAMILY_RESERVED_INTRINSIC_FIRST" if breadth_first_unscoped else "FULL_LANE_CASCADE",
            "num_unscoped_coalesced_probes_disabled": disabled_unscoped_coalesced_probes,
            "num_residual_semantic_families": len(protected_semantic_families),
            "num_semantic_family_first_round_units": semantic_family_first_round_count,
            "num_semantic_families_directly_attempted": len(attempted_semantic_families),
            "num_frontier_fallback_deferrals": sum(1 for r in rejected_units if bool(r.get("frontier_budget_reservation", False))),
            "num_coalesced_certification_probes": int(as_mapping(recovery.get("summary")).get("num_coalesced_certification_probes", 0) or 0),
            "num_coalesced_probe_successes": coalesced_probe_successes,
            "max_certified_variants_per_atom": variant_cap,
            "num_additional_certified_semantic_variants": sum(max(0, int(v)-1) for v in certified_variant_counts.values()),
            "num_additional_certified_demand_variants": sum(max(0, int(v)-1) for v in certified_demand_variant_counts.values()),
            "num_exact_stage_d_clauses": len(exact_d_ids),
            "num_stage_d_precision_removed_clauses": len(precision_removed_ids),
            "num_stage_d_precision_theory_pruned_clauses": len(as_list(precision_guard.get("theory_pruned_stage_d_candidate_ids"))),
            "num_stage_d_precision_hard_changed_clauses": len(as_list(precision_guard.get("hard_changed_stage_d_candidate_ids"))),
            "num_stage_d_precision_replacement_clauses": len(precision_replacement_ids),
            "num_stage_d_effective_clauses": len(baseline_ids),
            "num_stage_d_semantic_classes": len(baseline_keys), "num_residual_units": len(units),
            "num_semantic_gap_atoms": len(semantic_gap_ids),
            "num_interface_projectable_semantic_atoms": int(as_mapping(semantic_gap.get("summary")).get("num_interface_projectable_atoms", len(semantic_gap_ids)) or 0),
            "num_analysis_only_local_state_atoms": int(as_mapping(semantic_gap.get("summary")).get("num_analysis_only_local_state_atoms", 0) or 0),
            "num_analysis_only_stage_d_structural_atoms": int(as_mapping(semantic_gap.get("summary")).get("num_analysis_only_stage_d_structural_atoms", 0) or 0),
            "num_analysis_only_proof_demand_atoms": int(as_mapping(semantic_gap.get("summary")).get("num_analysis_only_proof_demand_atoms", 0) or 0),
            "num_recoverable_semantic_gap_atoms": len(recoverable_semantic_ids),
            "num_closed_semantic_gap_atoms": len(accepted_semantic_ids),
            "num_semantic_fragment_claims": len(set(str(x) for u in units for x in as_list(u.get("semantic_fragment_ids")) if str(x))),
            "num_certified_semantic_fragment_claims": len(accepted_fragment_ids),
            "num_incomplete_fragment_families": sum(1 for d in as_list(recovery.get("diagnostics")) if str(as_mapping(d).get("status", "")) == "PARTIAL_CLAIM_FAMILY_INCOMPLETE"),
            "num_stage_e_added_clauses": len(accepted_ids),
            "num_true_novel_stage_e_additions": sum(1 for cid in accepted_ids if str(as_mapping(candidates.get(cid, {})).get("generation_strategy", "")) != "CERTIFIED_INTERFACE_FACET_REFINEMENT"),
            "num_certified_nonmetric_stage_e_clauses": len(certified_nonmetric_ids),
            "num_metric_utility_promoted_stage_e_clauses": len(
                set(as_list(portfolio.get("metric_utility_promoted_e_ids"))) & set(accepted_ids)
            ),
            "num_stage_e_pruned_semantic_duplicates": len(as_list(portfolio.get("rejected_duplicate_e_ids"))),
            "num_stage_e_pruned_role_dominated_clauses": len(as_list(portfolio.get("rejected_role_dominated_e_ids"))),
            "num_post_wp_metric_utility_admissions_reused": int(portfolio.get("num_post_wp_metric_utility_admissions_reused", 0) or 0),
            "metric_utility_promotion_threshold": float(portfolio.get("metric_utility_promotion_threshold", 0.0) or 0.0),
            "num_certified_proof_only_reformulations": len(certified_proof_only_ids),
            "num_proof_only_gap_closure_suppressions": sum(1 for x in certified_proof_only_units if not bool(x.get("metric_facing"))),
            "num_high_utility_proof_consequence_promotions": sum(1 for x in certified_proof_only_units if bool(x.get("metric_facing"))),
            "metric_utility_guard_policy": "SEMANTIC_ADDITIVITY_OVER_PROOF_VALIDITY_V1",
            "num_proof_shape_reformulation_units": int(as_mapping(recovery.get("summary")).get("num_proof_shape_reformulation_units", 0) or 0),
            "intrinsic_baseline_authoritative_empty": bool(stage_a_authoritative_empty(intrinsic_session.report)) if intrinsic_session else False,
            "num_focused_intrinsic_authoritative_empty_baselines": sum(1 for r in focused_intrinsic_reports.values() if stage_a_authoritative_empty(r)),
            "num_stage_d_pruned_equivalent_clauses": len(as_list(portfolio.get("pruned_equivalent_d_ids"))),
            "num_stage_d_pruned_entailed_clauses": len(as_list(portfolio.get("pruned_entailed_d_ids"))),
            "num_stage_d_pruned_dominated_clauses": len(as_list(portfolio.get("pruned_dominated_d_ids"))),
            "num_semantic_noop_candidates_rejected": int(as_mapping(recovery.get("summary")).get("num_semantic_noop_candidates_rejected",0) or 0),
            "num_global_wp_certified_additions": len(accepted_global),
            "num_global_d_delta_certified_additions": len(accepted_global_d),
            "num_global_intrinsic_certified_additions": len(accepted_global_intrinsic),
            "num_focused_intrinsic_certified_additions": len(accepted_focused_intrinsic),
            "num_focused_intrinsic_precertificates": sum(1 for t in trials if str(t.get("metric_admission_grade", "")) == "INTRINSIC_PRECERTIFICATE_ONLY"),
            "num_focused_composition_certificates": sum(1 for t in trials if str(t.get("metric_admission_grade", "")) == "FOCUSED_INTRINSIC_PLUS_D_COMPOSITION_CERTIFIED"),
            "num_focused_composition_failures": sum(1 for t in trials if str(t.get("proof_lane", "")) == "FOCUSED_COMPOSITION_D" and not bool(t.get("accepted", False))),
            "num_local_context_certified_additions": len(accepted_local_context),
            "num_comparison_grade_additions": len(accepted_comparison),
            "num_candidate_type_rejections": candidate_type_rejections,
            "num_pre_wp_admissibility_rejections": int(as_mapping(recovery.get("summary")).get("num_pre_wp_admissibility_rejections", 0) or 0),
            "num_malformed_acsl_rejections": int(as_mapping(recovery.get("summary")).get("num_malformed_acsl_rejections", 0) or 0),
            "num_exit_state_candidate_rejections": int(as_mapping(recovery.get("summary")).get("num_exit_state_rejections", 0) or 0),
            "num_stage_d_diagnostic_equivalent_clauses": len(as_list(portfolio.get("diagnostic_equivalent_d_ids"))),
            "num_stage_d_diagnostic_entailed_clauses": len(as_list(portfolio.get("diagnostic_entailed_d_ids"))),
            "num_annotation_error_candidates": annotation_error_trials,
            "num_final_effective_candidate_clauses": len(final_ids),
            "num_final_semantic_classes": len(final_keys),
            "num_direct_wp_success": direct_success,
            "num_scaffold_retries": scaffold_retries, "num_scaffolded_wp_success": scaffold_success,
            "num_wp_trials": sum(1 for t in trials if str(t.get("phase", "")) != "ADMISSION"),
            "num_trial_records": len(trials), "wp_trial_budget": budget.max_trials,
            "wp_verifier_budget_seconds": verifier_budget,
            "wp_verifier_base_budget_seconds": residual_budget_base,
            "wp_adaptive_budget_factor": adaptive_budget_factor,
            "wp_adaptive_budget_reason": adaptive_budget_reason,
            "wp_outer_timeout_policy_version": OUTER_TIMEOUT_POLICY_VERSION,
            "wp_verifier_seconds_used": budget.verifier_seconds_used,
            "wp_budget_remaining_seconds": budget.remaining_seconds(),
            "stage_d_baseline_stage_a_seconds": d_baseline_seconds,
            "intrinsic_baseline_stage_a_seconds": intrinsic_seconds,
            "precision_guard_wp_trials": int(precision_guard_summary.get("num_wp_trials", 0) or 0),
            "precision_guard_verifier_seconds": precision_guard_verifier_seconds,
            "precision_guard_llm_calls": precision_guard_llm_calls,
            "num_attributed_unproved_stage_d_clauses": int(precision_guard_summary.get("num_attributed_unproved_stage_d_clauses", 0) or 0),
            "num_unattributed_exact_d_open_goals": int(precision_guard_summary.get("num_unattributed_exact_d_open_goals", 0) or 0),
            "num_certified_stage_d_component_repairs": int(precision_guard_summary.get("num_certified_component_repairs", 0) or 0),
            "num_failure_repair_target_clauses": int(precision_guard_summary.get("num_failure_repair_target_clauses", 0) or 0),
            "num_failure_conditioned_llm_calls": int(precision_guard_summary.get("num_failure_conditioned_llm_calls", 0) or 0),
            "num_failure_conditioned_llm_candidates": int(precision_guard_summary.get("num_failure_conditioned_llm_candidates", 0) or 0),
            "num_targeted_failure_repairs_succeeded": int(precision_guard_summary.get("num_targeted_failure_repairs_succeeded", 0) or 0),
            "num_targeted_failure_repairs_unresolved": int(precision_guard_summary.get("num_targeted_failure_repairs_unresolved", 0) or 0),
            "num_repair_candidate_annotation_errors": int(precision_guard_summary.get("num_repair_candidate_annotation_errors", 0) or 0),
            "num_direct_target_property_certificates": int(precision_guard_summary.get("num_direct_target_property_certificates", 0) or 0),
            "num_residual_direct_target_property_certificates": residual_direct_target_certificates,
            "num_coordinate_stable_repair_trials": int(precision_guard_summary.get("num_coordinate_stable_repair_trials", 0) or 0),
            "num_evidence_backed_parent_reruns_skipped": int(precision_guard_summary.get("num_evidence_backed_parent_reruns_skipped", 0) or 0),
            "num_structurally_invalid_stage_d_clauses_removed": int(precision_guard_summary.get("num_structurally_invalid_stage_d_clauses_removed", 0) or 0),
            "num_timeout_only_repair_targets": int(precision_guard_summary.get("num_timeout_only_repair_targets", 0) or 0),
            "num_timeout_only_shadowed_repairs": int(precision_guard_summary.get("num_timeout_only_shadowed_repairs", 0) or 0),
            "num_timeout_only_metric_replacements": int(precision_guard_summary.get("num_timeout_only_metric_replacements", 0) or 0),
            "num_timeout_equivalent_replacements": int(precision_guard_summary.get("num_timeout_equivalent_replacements", 0) or 0),
            "num_timeout_complete_partition_replacements": int(precision_guard_summary.get("num_timeout_complete_partition_replacements", 0) or 0),
            "timeout_replacement_policy": str(precision_guard_summary.get("timeout_replacement_policy", "")),
            "num_timeout_high_retention_replacements": int(precision_guard_summary.get("num_timeout_high_retention_replacements", 0) or 0),
            "num_timeout_low_retention_shadowed": int(precision_guard_summary.get("num_timeout_low_retention_shadowed", 0) or 0),
            "avg_timeout_replacement_retention_score": float(precision_guard_summary.get("avg_timeout_replacement_retention_score", 0.0) or 0.0),
            "precision_guard_repair_trial_scheduling": str(precision_guard_summary.get("repair_trial_scheduling", "")),
            "num_exit_path_guard_abduction_atoms": int(as_mapping(as_mapping(recovery.get("abductive_synthesis")).get("summary")).get("num_exit_path_guard_abduction_atoms", 0) or 0),
            "residual_abduction_llm_calls": residual_llm_calls,
            "total_stage_a_seconds": precision_guard_verifier_seconds + d_baseline_seconds + intrinsic_seconds + budget.verifier_seconds_used,
            "num_llm_calls": total_llm_calls,
            "num_llm_transport_failures": llm_transport_failures,
            "num_llm_nonempty_responses": llm_nonempty_responses,
            "num_llm_empty_responses": llm_empty_responses,
            "num_llm_parse_failures": llm_parse_failures,
            "num_llm_parse_recoveries": llm_parse_recoveries,
            "num_llm_normal_data_responses": llm_normal_data_responses,
            "llm_console_observability_enabled": bool(runtime_progress),
            "num_abductive_candidates": int(as_mapping(as_mapping(recovery.get("abductive_synthesis")).get("summary")).get("num_candidates", 0) or 0),
            "llm_used": bool(total_llm_calls > 0),
            "baseline_c_path": str(Path(baseline_out).resolve()),
            "guarded_baseline_c_path": str(Path(guarded_out).resolve()),
            "delta_only_c_path": str(Path(delta_out).resolve()),
            "final_metric_c_path": str(Path(final_out).resolve()),
            "proof_out_path": str(Path(proof_out).resolve()),
            "stage_e_total_duration_seconds": total,
        },
        "duration_seconds": total,
    }


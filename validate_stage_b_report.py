"""Validate structural, semantic-slice and provenance invariants of a Stage B.3.1 report."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Tuple

from stage_b_schema import SCHEMA_VERSION
from stage_b_build import IMPLEMENTATION_REVISION, PIPELINE_ID, CHAIN_ASSIGNMENT_EVIDENCE_VERSION
from identity_gate import definition_id_inventory


_IDENTITY_REQUIRED_FIELDS: Tuple[str, ...] = (
    "policy",
    "definition_ids_total",
    "definition_ids_unique",
    "stable_ids_nonempty",
    "stable_ids_unique",
    "gate_passed",
    "duplicate_definition_id_count",
)

_IDENTITY_WITNESS_FIELDS: Tuple[str, ...] = (
    "missing_definition_ids",
    "duplicate_definition_ids",
)

_SUMMARY_IDENTITY_FIELDS: Tuple[Tuple[str, str], ...] = (
    ("definition_identity_gate_passed", "gate_passed"),
    ("stable_ids_nonempty", "stable_ids_nonempty"),
    ("stable_ids_unique", "stable_ids_unique"),
    ("definition_ids_total", "definition_ids_total"),
    ("definition_ids_unique", "definition_ids_unique"),
    ("duplicate_definition_id_count", "duplicate_definition_id_count"),
)


def _identity_report_mismatches(
    reported: Any,
    recomputed: Mapping[str, Any],
) -> List[str]:
    """Compare identity gates independently of expanded/compact JSON encoding.

    ``stage_b.py --compact`` intentionally removes empty lists and dictionaries.
    The two witness collections are therefore optional only when the independently
    recomputed collection is empty.  Scalar gate fields are mandatory in both
    encodings and are always compared exactly.
    """
    if not isinstance(reported, Mapping):
        return ["definition_identity:not-a-mapping"]

    mismatches: List[str] = []
    for field in _IDENTITY_REQUIRED_FIELDS:
        if field not in reported:
            mismatches.append(f"definition_identity.{field}:missing")
            continue
        if reported.get(field) != recomputed.get(field):
            mismatches.append(
                f"definition_identity.{field}:"
                f"reported={reported.get(field)!r},recomputed={recomputed.get(field)!r}"
            )

    for field in _IDENTITY_WITNESS_FIELDS:
        expected = recomputed.get(field, [])
        if field not in reported:
            if expected:
                mismatches.append(
                    f"definition_identity.{field}:missing-nonempty-witness"
                )
            continue
        if reported.get(field) != expected:
            mismatches.append(
                f"definition_identity.{field}:"
                f"reported={reported.get(field)!r},recomputed={expected!r}"
            )
    return mismatches


def _identity_summary_mismatches(
    summary: Any,
    recomputed: Mapping[str, Any],
) -> List[str]:
    if not isinstance(summary, Mapping):
        return ["summary:not-a-mapping"]
    mismatches: List[str] = []
    for summary_field, identity_field in _SUMMARY_IDENTITY_FIELDS:
        if summary_field not in summary:
            mismatches.append(f"summary.{summary_field}:missing")
            continue
        if summary.get(summary_field) != recomputed.get(identity_field):
            mismatches.append(
                f"summary.{summary_field}:"
                f"reported={summary.get(summary_field)!r},"
                f"recomputed={recomputed.get(identity_field)!r}"
            )
    return mismatches


def validate_report(report: Mapping[str, Any]) -> Dict[str, Any]:
    checks: List[Dict[str, Any]] = []

    def check(name: str, passed: bool, detail: str, *, blocking: bool = True) -> None:
        checks.append({
            "name": name,
            "passed": bool(passed),
            "detail": detail,
            "blocking": bool(blocking),
        })

    summary = report.get("summary", {})
    frontend = report.get("frontend", {})
    index = report.get("program_index", {})
    evidence = report.get("forward_evidence", {})
    goal_links = report.get("goal_links", {})
    goal_bundles = report.get("goal_evidence_bundles", {})
    functions = list(index.get("functions", []))
    loops = list(index.get("loops", []))
    calls = list(index.get("calls", []))
    statements = list(index.get("statements", []))
    globals_ = list(index.get("globals", []))
    function_declarations = list(index.get("function_declarations", []))
    type_declarations = list(index.get("type_declarations", []))
    facts = list(evidence.get("facts", []))
    annotations = list(evidence.get("annotations", []))
    observable_exit_summaries = list(evidence.get("observable_exit_summaries", []))

    check(
        "schema_version",
        report.get("schema_version") == SCHEMA_VERSION,
        f"expected={SCHEMA_VERSION} actual={report.get('schema_version')}",
    )
    check(
        "implementation_revision",
        report.get("implementation", {}).get("revision") == IMPLEMENTATION_REVISION,
        f"expected={IMPLEMENTATION_REVISION} actual={report.get('implementation', {}).get('revision')}",
    )
    check(
        "pipeline_id",
        report.get("implementation", {}).get("pipeline_id") == PIPELINE_ID,
        f"expected={PIPELINE_ID} actual={report.get('implementation', {}).get('pipeline_id')}",
    )
    check(
        "chain_assignment_evidence_version",
        report.get("implementation", {}).get("chain_assignment_evidence_version") == CHAIN_ASSIGNMENT_EVIDENCE_VERSION,
        f"expected={CHAIN_ASSIGNMENT_EVIDENCE_VERSION} actual={report.get('implementation', {}).get('chain_assignment_evidence_version')}",
    )
    check(
        "run_status_materialized",
        report.get("run_status") in {"COMPLETED", "PARTIAL"},
        f"run_status={report.get('run_status')}",
    )
    check(
        "frontend_status_accounted",
        bool(str(frontend.get("status", ""))),
        f"frontend.status={frontend.get('status')}",
    )
    source_preservation = report.get("source_preservation", {})
    # Validation checks truthful accounting, not certification readiness.
    # A report may legitimately record preserved=False and still be structurally
    # usable for comparison/degraded downstream analysis.
    preservation_recorded = isinstance(source_preservation.get("preserved"), bool)
    check(
        "source_preservation_accounted",
        source_preservation.get("checked") is True
        and preservation_recorded
        and bool(summary.get("source_semantics_preserved", False))
            == bool(source_preservation.get("preserved", False))
        and bool(source_preservation.get("analysis_token_sha256"))
        and bool(source_preservation.get("original_token_sha256")),
        f"preserved={source_preservation.get('preserved')} mismatch={source_preservation.get('first_mismatch')}",
    )
    check(
        "functions_present",
        len(functions) > 0,
        f"functions={len(functions)}",
    )
    check(
        "function_count_accounting",
        index.get("counts", {}).get("functions") == len(functions),
        f"declared={index.get('counts', {}).get('functions')} parsed={len(functions)}",
    )
    check(
        "loop_count_accounting",
        index.get("counts", {}).get("loops") == len(loops),
        f"declared={index.get('counts', {}).get('loops')} parsed={len(loops)}",
    )
    check(
        "call_count_accounting",
        index.get("counts", {}).get("calls") == len(calls),
        f"declared={index.get('counts', {}).get('calls')} parsed={len(calls)}",
    )
    return_fact_ids = {
        str(fact.get("entity_id", ""))
        for fact in facts
        if str(fact.get("fact_type", "")) == "RETURN" and str(fact.get("entity_id", ""))
    }
    exit_summary_ids = [
        str(item.get("exit_summary_id", ""))
        for item in observable_exit_summaries if isinstance(item, Mapping)
    ]
    check(
        "observable_exit_summary_ids_unique",
        all(exit_summary_ids) and len(exit_summary_ids) == len(set(exit_summary_ids))
            if observable_exit_summaries else True,
        f"summaries={len(observable_exit_summaries)} unique={len(set(exit_summary_ids))}",
    )
    check(
        "observable_exit_summaries_bind_returns",
        all(
            str(item.get("return_fact_id", "")) in return_fact_ids
            for item in observable_exit_summaries if isinstance(item, Mapping)
        ),
        f"summaries={len(observable_exit_summaries)} return_facts={len(return_fact_ids)}",
    )
    allowed_effect_scopes = {"PARAMETER_MEMORY", "GLOBAL_MEMORY"}
    exit_write_scope_ok = True
    exit_write_exact_ok = True
    for item in observable_exit_summaries:
        if not isinstance(item, Mapping):
            exit_write_scope_ok = False
            exit_write_exact_ok = False
            continue
        for write in item.get("observable_writes", []):
            if not isinstance(write, Mapping):
                exit_write_scope_ok = False
                exit_write_exact_ok = False
                continue
            if str(write.get("effect_scope", "")) not in allowed_effect_scopes:
                exit_write_scope_ok = False
            if str(write.get("operator", "")) != "=" or str(write.get("relation_kind", "")) != "EXACT_FINAL_WRITE":
                exit_write_exact_ok = False
    check(
        "observable_exit_writes_caller_visible",
        exit_write_scope_ok,
        f"allowed_effect_scopes={sorted(allowed_effect_scopes)}",
    )
    check(
        "observable_exit_writes_exact_assignments",
        exit_write_exact_ok,
        "all emitted final writes must be exact '=' assignments",
    )
    check(
        "observable_exit_summary_count_accounting",
        int(summary.get("observable_exit_summaries", len(observable_exit_summaries)) or 0)
            == len(observable_exit_summaries),
        f"summary={summary.get('observable_exit_summaries')} actual={len(observable_exit_summaries)}",
    )
    check(
        "complete_observable_exit_summary_count_accounting",
        int(summary.get(
            "complete_observable_exit_summaries",
            sum(bool(item.get("complete")) for item in observable_exit_summaries if isinstance(item, Mapping)),
        ) or 0)
            == sum(bool(item.get("complete")) for item in observable_exit_summaries if isinstance(item, Mapping)),
        f"summary={summary.get('complete_observable_exit_summaries')}",
    )
    check(
        "no_index_errors",
        not any(
            diagnostic.get("severity") in {"error", "fatal"}
            for diagnostic in index.get("diagnostics", [])
        ),
        f"diagnostics={len(index.get('diagnostics', []))}",
    )

    identity = definition_id_inventory(report)
    reported_identity = report.get("definition_identity", {})
    fact_ids = {str(item.get("entity_id", "")) for item in facts if item.get("entity_id")}
    annotation_id_set = {
        str(item.get("annotation_id", "")) for item in annotations if item.get("annotation_id")
    }
    call_effect_ids = {
        str(item.get("call_effect_id", ""))
        for item in evidence.get("call_effects", []) if item.get("call_effect_id")
    }
    summary_ids = {
        str(item.get("summary_id", ""))
        for item in evidence.get("function_summaries", []) if item.get("summary_id")
    }
    check(
        "definition_identity_gate_recomputed",
        identity.get("gate_passed") is True,
        f"total={identity.get('definition_ids_total')} unique={identity.get('definition_ids_unique')} duplicates={identity.get('duplicate_definition_id_count')}",
    )
    identity_report_mismatches = _identity_report_mismatches(
        reported_identity, identity
    )
    identity_summary_mismatches = _identity_summary_mismatches(summary, identity)
    identity_mismatches = identity_report_mismatches + identity_summary_mismatches
    check(
        "definition_identity_gate_reported",
        not identity_mismatches,
        (
            f"reported_gate={reported_identity.get('gate_passed')} "
            f"summary_gate={summary.get('definition_identity_gate_passed')} "
            f"mismatches={identity_mismatches}"
        ),
    )
    check(
        "stable_ids_nonempty",
        identity.get("stable_ids_nonempty") is True,
        f"missing={len(identity.get('missing_definition_ids', []))}",
    )
    check(
        "stable_ids_unique",
        identity.get("stable_ids_unique") is True,
        f"duplicates={identity.get('duplicate_definition_ids', [])}",
    )
    check(
        "function_local_significant_token_ordinals",
        all(
            isinstance(item.get("raw", {}).get("function_local_significant_token_ordinal"), int)
            for item in loops + calls + statements
        ),
        "all loop/call/statement definitions expose a function-local significant-token ordinal",
    )
    check(
        "translation_unit_significant_token_ordinals",
        all(
            isinstance(item.get("raw", {}).get("translation_unit_significant_token_ordinal"), int)
            and item.get("raw", {}).get("translation_unit_significant_token_ordinal") >= 0
            for item in globals_ + function_declarations + type_declarations
        ),
        "all top-level declaration definitions expose a translation-unit significant-token ordinal",
    )
    check(
        "loop_boolean_ast_complete",
        all(
            isinstance(loop.get("condition_ast"), Mapping)
            and loop.get("condition_ast_complete") is True
            for loop in loops if loop.get("condition")
        ),
        f"incomplete={sum(not (isinstance(loop.get('condition_ast'), Mapping) and loop.get('condition_ast_complete') is True) for loop in loops if loop.get('condition'))}",
        blocking=False,
    )
    check(
        "loop_progress_dimensions_schema",
        all(isinstance(loop.get("progress_dimensions"), list) for loop in loops),
        f"missing={sum(not isinstance(loop.get('progress_dimensions'), list) for loop in loops)}",
    )

    function_ids = {function.get("entity_id") for function in functions}
    check(
        "entity_function_references",
        all(
            not item.get("function_id") or item.get("function_id") in function_ids
            for group in [loops, calls, statements, facts]
            for item in group
        ),
        "all function-scoped entities reference an indexed function",
    )
    check(
        "call_resolution_consistent",
        all(
            not call.get("resolved_function_id")
            or call.get("resolved_function_id") in function_ids
            for call in calls
        ),
        "resolved call targets are indexed functions",
    )
    check(
        "evidence_provenance",
        all(item.get("origin") and item.get("confidence") for item in facts),
        f"facts={len(facts)}",
    )
    check(
        "function_summaries_complete",
        len(evidence.get("function_summaries", [])) == len(functions),
        f"summaries={len(evidence.get('function_summaries', []))} functions={len(functions)}",
    )
    check(
        "call_effect_accounting",
        len(evidence.get("call_effects", [])) == len(calls),
        f"call_effects={len(evidence.get('call_effects', []))} calls={len(calls)}",
    )
    function_contract_annotations = [
        item for item in annotations
        if item.get("clause_type") in {
            "REQUIRES", "ENSURES", "ASSIGNS", "ASSUMES", "BEHAVIOR",
            "COMPLETE_BEHAVIORS", "DISJOINT_BEHAVIORS", "DECREASES",
        }
    ]
    check(
        "contract_clause_ordinals_present",
        all(int(item.get("clause_ordinal") or 0) > 0 for item in function_contract_annotations),
        f"missing={sum(int(item.get('clause_ordinal') or 0) <= 0 for item in function_contract_annotations)}",
    )
    switch_models = list(evidence.get("control_models", {}).get("switches", []))
    check(
        "switch_model_accounting",
        evidence.get("control_models", {}).get("num_switches", 0) == len(switch_models),
        f"declared={evidence.get('control_models', {}).get('num_switches')} parsed={len(switch_models)}",
    )

    stage_a_provided = bool(report.get("stage_a_input", {}).get("provided"))
    if stage_a_provided:
        link_summary = goal_links.get("summary", {})
        check(
            "stage_a_source_hash_matches",
            report.get("stage_a_input", {}).get("source_hash_matches") is True,
            f"source_hash_matches={report.get('stage_a_input', {}).get('source_hash_matches')}",
        )
        expected_stage_a_report_eligible = bool(
            report.get("stage_a_input", {}).get("goal_channel_available", False)
        )
        check(
            "stage_a_report_eligibility_consistent",
            bool(link_summary.get("stage_a_report_eligible", False))
            == expected_stage_a_report_eligible,
            (
                f"reported={link_summary.get('stage_a_report_eligible')} "
                f"expected={expected_stage_a_report_eligible} "
                f"mode={report.get('stage_a_input', {}).get('goal_channel_mode')}"
            ),
        )
        # Mapping quality is observable but not report-integrity.  A real
        # unmapped/low-confidence goal is a WARN and can degrade to source-only
        # continuation; it is not a malformed Stage-B JSON report.
        check(
            "open_goals_mapped",
            link_summary.get("num_open_unmapped", 0) == 0,
            f"unmapped={link_summary.get('num_open_unmapped')}",
            blocking=False,
        )
        check(
            "open_goal_links_high_confidence",
            link_summary.get("num_open_low_confidence", 0) == 0,
            f"low_confidence={link_summary.get('num_open_low_confidence')}",
            blocking=False,
        )
        expected_link_eligible = bool(
            expected_stage_a_report_eligible
            and report.get("stage_a_input", {}).get("source_hash_matches", False)
            and int(link_summary.get("num_open_unmapped", 0) or 0) == 0
            and int(link_summary.get("num_open_low_confidence", 0) or 0) == 0
            and int(link_summary.get("num_termination_binding_failures", 0) or 0) == 0
        )
        check(
            "goal_link_eligibility_consistent",
            bool(link_summary.get("link_eligible", False)) == expected_link_eligible,
            f"reported={link_summary.get('link_eligible')} expected={expected_link_eligible}",
        )
        unbound_ids = list(goal_links.get("unbound_termination_goal_ids", []) or [])
        reported_termination_failures = int(
            link_summary.get("num_termination_binding_failures", 0) or 0
        )
        check(
            "termination_binding_accounting_consistent",
            reported_termination_failures == len(unbound_ids)
            and bool(link_summary.get("termination_binding_complete", False))
                == (reported_termination_failures == 0),
            f"failures={reported_termination_failures} ids={unbound_ids}",
        )
        check(
            "termination_binding_complete",
            reported_termination_failures == 0,
            f"failures={reported_termination_failures} ids={unbound_ids}",
            blocking=False,
        )
        bundle_summary = goal_bundles.get("summary", {})
        check(
            "open_goal_evidence_bundles",
            bundle_summary.get("num_open_goal_bundles") == link_summary.get("num_open_goals"),
            f"bundles={bundle_summary.get('num_open_goal_bundles')} open_goals={link_summary.get('num_open_goals')}",
        )
        check(
            "evidence_bundles_structurally_complete",
            bundle_summary.get("bundle_structurally_complete") is True,
            f"bundle_structurally_complete={bundle_summary.get('bundle_structurally_complete')}",
            blocking=False,
        )
        bundles = list(goal_bundles.get("bundles", []))
        semantic_count = sum(bundle.get("bundle_semantically_eligible") is True for bundle in bundles)
        generation_count = sum(bundle.get("bundle_generation_eligible", bundle.get("bundle_semantically_eligible", False)) is True for bundle in bundles)
        check(
            "semantic_bundle_accounting_consistent",
            bundle_summary.get("num_semantically_eligible_bundles", semantic_count) == semantic_count
            and abs(float(bundle_summary.get("semantic_bundle_coverage", 1.0)) - (semantic_count / len(bundles) if bundles else 1.0)) < 1e-12
            and bool(bundle_summary.get("bundle_semantically_eligible", semantic_count == len(bundles))) == (semantic_count == len(bundles)),
            f"semantic={semantic_count}/{len(bundles)} summary={bundle_summary.get('semantic_bundle_coverage')}",
        )
        check(
            "generation_bundle_accounting_consistent",
            bundle_summary.get("num_generation_eligible_bundles", generation_count) == generation_count
            and abs(float(bundle_summary.get("generation_bundle_coverage", bundle_summary.get("semantic_bundle_coverage", 1.0))) - (generation_count / len(bundles) if bundles else 1.0)) < 1e-12
            and bool(bundle_summary.get("bundle_generation_eligible", generation_count == len(bundles))) == (generation_count == len(bundles)),
            f"generation={generation_count}/{len(bundles)} summary={bundle_summary.get('generation_bundle_coverage')}",
        )
        check(
            "path_context_complete",
            all(bundle.get("path_context_complete") is True for bundle in bundles),
            f"incomplete={sum(bundle.get('path_context_complete') is not True for bundle in bundles)}",
            blocking=False,
        )
        check(
            "no_path_conflicts",
            all(not bundle.get("path_conflicts") for bundle in bundles),
            f"conflicted={sum(bool(bundle.get('path_conflicts')) for bundle in bundles)}",
            blocking=False,
        )
        check(
            "bundle_contract_binding_complete",
            all(bundle.get("contract_binding_complete") is True for bundle in bundles),
            f"incomplete={sum(bundle.get('contract_binding_complete') is not True for bundle in bundles)}",
            blocking=False,
        )
        check(
            "bundle_call_effect_instantiation_complete",
            all(bundle.get("call_effect_instantiation_complete") is True for bundle in bundles),
            f"incomplete={sum(bundle.get('call_effect_instantiation_complete') is not True for bundle in bundles)}",
            blocking=False,
        )
        check(
            "dependency_slices_complete",
            all(bundle.get("dependency_slice_complete") is True for bundle in bundles),
            f"incomplete={sum(bundle.get('dependency_slice_complete') is not True for bundle in bundles)}",
            blocking=False,
        )
        check(
            "dependency_slice_budget_not_exhausted",
            all(bundle.get("slice_budget_exhausted") is not True for bundle in bundles),
            f"exhausted={sum(bundle.get('slice_budget_exhausted') is True for bundle in bundles)}",
            blocking=False,
        )
        check(
            "no_unresolved_local_dependencies",
            all(not bundle.get("unresolved_dependency_roots") for bundle in bundles),
            f"unresolved={sum(bool(bundle.get('unresolved_dependency_roots')) for bundle in bundles)}",
            blocking=False,
        )
        call_precondition_bundles = [
            bundle for bundle in bundles if bundle.get("goal_kind") == "CALL_PRECONDITION"
        ]
        def call_clause_identity_complete(bundle: Mapping[str, Any]) -> bool:
            if bundle.get("call_precondition_clause_binding_complete") is not True:
                return False
            source_clause = bool(
                bundle.get("goal_contract_clause_id")
                and bundle.get("goal_contract_clause_text")
                and bundle.get("instantiated_goal_predicate")
            )
            proof_intrinsic = bool(
                bundle.get("goal_contract_clause_binding_source")
                == "STAGE_A_PROOF_INTRINSIC_PROPERTY_IDENTITY"
                and bundle.get("proof_intrinsic_property_id")
                and bundle.get("proof_intrinsic_projection_kind")
                == "ASSERTION_GUARD_UNREACHABILITY_SUFFICIENT_CONDITION"
                and bundle.get("source_guard_expression")
                and bundle.get("goal_contract_clause_text")
                and bundle.get("instantiated_goal_predicate")
            )
            external_proof_intrinsic = bool(
                bundle.get("goal_contract_clause_binding_source")
                == "STAGE_A_EXTERNAL_CONTRACT_PROPERTY_IDENTITY"
                and bundle.get("proof_intrinsic_property_id")
                and bundle.get("proof_intrinsic_projection_kind")
                == "OPAQUE_EXTERNAL_REQUIRES_IDENTITY_WITH_POSITIONAL_ACTUALS"
                and bundle.get("proof_intrinsic_actual_arguments")
                and bundle.get("proof_intrinsic_predicate_available") is False
                and bundle.get("goal_contract_clause_text")
                and not bundle.get("instantiated_goal_predicate")
            )
            return source_clause or proof_intrinsic or external_proof_intrinsic

        check(
            "call_precondition_clause_binding_complete",
            all(call_clause_identity_complete(bundle) for bundle in call_precondition_bundles),
            f"incomplete={sum(not call_clause_identity_complete(bundle) for bundle in call_precondition_bundles)}",
            blocking=False,
        )
        def control_gap_accounted(bundle: Mapping[str, Any]) -> bool:
            if bundle.get("transitive_control_model_complete") is True:
                return True
            deps = list(bundle.get("deferred_semantic_dependencies", []) or [])
            if not deps:
                return bundle.get("bundle_generation_eligible", False) is False
            return (
                bundle.get("bundle_semantically_eligible") is False
                and bundle.get("bundle_generation_eligible") is True
                and all(str(dep.get("kind", "")) == "EXTERNAL_CALL_SEMANTICS" for dep in deps)
            )
        check(
            "transitive_control_gaps_accounted",
            all(control_gap_accounted(bundle) for bundle in bundles),
            f"unaccounted={sum(not control_gap_accounted(bundle) for bundle in bundles)}",
        )
        check(
            "bundle_fact_references_valid",
            all(
                set(map(str, bundle.get("selected_fact_ids", []))) <= fact_ids
                for bundle in bundles
            ),
            "all selected fact ids exist in forward_evidence.facts",
        )
        check(
            "bundle_annotation_references_valid",
            all(
                set(map(str, bundle.get("selected_annotation_ids", []))) <= annotation_id_set
                for bundle in bundles
            ),
            "all selected annotation ids exist in forward_evidence.annotations",
        )
        check(
            "bundle_call_effect_references_valid",
            all(
                set(map(str, bundle.get("selected_call_effect_ids", []))) <= call_effect_ids
                for bundle in bundles
            ),
            "all selected call-effect ids exist in forward_evidence.call_effects",
        )
        check(
            "bundle_callee_summary_references_valid",
            all(
                set(map(str, bundle.get("selected_callee_summary_ids", []))) <= summary_ids
                for bundle in bundles
            ),
            "all selected callee summary ids exist in forward_evidence.function_summaries",
        )

    quality = evidence.get("quality", {})
    check(
        "function_contract_binding_complete",
        quality.get("contract_binding_complete") is True,
        f"unbound={quality.get('num_unbound_function_contract_clauses')}",
            blocking=False,
    )
    check(
        "internal_call_effects_instantiated",
        quality.get("call_effect_instantiation_complete") is True,
        f"incomplete={quality.get('num_incomplete_internal_call_effects')}",
            blocking=False,
    )
    check(
        "no_high_confidence_malformed_evidence",
        quality.get("no_high_confidence_malformed_evidence") is True,
        f"ids={quality.get('high_confidence_malformed_evidence_ids', [])}",
    )
    check(
        "interprocedural_effect_fixpoint_complete",
        quality.get("interprocedural_effect_fixpoint_complete") is True,
        f"complete={quality.get('interprocedural_effect_fixpoint_complete')}",
            blocking=False,
    )
    check(
        "fact_identity_strategy",
        quality.get("fact_identity_strategy") == "FUNCTION_LOCAL_SIGNIFICANT_TOKEN_ORDINAL_V2"
        and all(
            "function_local_token_index" in item.get("raw", {})
            for item in facts if "TOKEN_STRUCTURE" in item.get("provenance", [])
        ),
        f"strategy={quality.get('fact_identity_strategy')}",
    )
    dual_quality = report.get("dual_view", {}).get("quality", {})
    check(
        "dual_view_fail_closed",
        dual_quality.get("no_high_confidence_malformed_augmentations", True) is True,
        f"malformed={dual_quality.get('high_confidence_malformed_expressions', [])}",
    )
    check(
        "dependency_slice_strategy",
        summary.get("bundle_selection_strategy") == "GOAL_SEEDED_TRANSITIVE_DEPENDENCY_SLICE",
        f"strategy={summary.get('bundle_selection_strategy')}",
    )
    stage_a_input = report.get("stage_a_input", {})
    stage_a_binding_ok = (
        not bool(stage_a_input.get("provided", False))
        or bool(stage_a_input.get("source_hash_matches", False))
    )
    expected_continuation = (
        bool(summary.get("index_eligible"))
        and stage_a_binding_ok
        and bool(summary.get("semantic_evidence_eligible"))
        and bool(summary.get("dual_view_safe"))
    )
    recorded_continuation = bool(summary.get("stage_b_continuation_eligible", False))
    check(
        "stage_b_continuation_eligibility_consistent",
        isinstance(summary.get("stage_b_continuation_eligible"), bool)
        and recorded_continuation == expected_continuation,
        f"recorded={summary.get('stage_b_continuation_eligible')} expected={expected_continuation}",
    )
    expected_structural = (
        recorded_continuation
        and bool(summary.get("goal_link_eligible"))
        and bool(summary.get("bundle_structurally_complete"))
    )
    recorded_structural = bool(summary.get("structural_stage_b_eligible", False))
    check(
        "structural_stage_b_eligibility_recorded",
        isinstance(summary.get("structural_stage_b_eligible"), bool)
        and recorded_structural == expected_structural,
        f"recorded={summary.get('structural_stage_b_eligible')} expected={expected_structural}",
    )
    expected_strict = (
        recorded_structural
        and bool(summary.get("normalization_certification_ok", summary.get("frontend_completed", False)))
        and bool(summary.get("source_semantics_preserved"))
        and bool(summary.get("bundle_semantically_eligible"))
    )
    expected_generation = (
        recorded_structural
        and bool(summary.get("bundle_generation_eligible", summary.get("bundle_semantically_eligible", False)))
    )
    check(
        "stage_b_eligibility_consistent",
        bool(summary.get("stage_b_eligible")) == expected_strict,
        f"recorded={summary.get('stage_b_eligible')} expected={expected_strict}",
    )
    check(
        "stage_b_generation_eligibility_consistent",
        bool(summary.get("stage_b_generation_eligible", summary.get("stage_b_eligible", False))) == expected_generation,
        f"recorded={summary.get('stage_b_generation_eligible')} expected={expected_generation}",
    )
    blocking_failures = [
        item for item in checks if item.get("blocking", True) and not item["passed"]
    ]
    warnings = [
        item for item in checks if not item.get("blocking", True) and not item["passed"]
    ]
    passed = not blocking_failures
    return {
        "valid": passed,
        "checks": checks,
        "failed_checks": [item["name"] for item in blocking_failures],
        "warnings": [item["name"] for item in warnings],
    }


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Validate an AbduceSpec Stage B JSON report.")
    parser.add_argument("--report", required=True)
    parser.add_argument("--json", action="store_true", help="Print machine-readable validation output.")
    return parser


def main() -> None:
    args = build_parser().parse_args()
    report = json.loads(Path(args.report).read_text(encoding="utf-8"))
    result = validate_report(report)
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        for item in result["checks"]:
            if item["passed"]:
                label = "PASS"
            elif item.get("blocking", True):
                label = "FAIL"
            else:
                label = "WARN"
            print(f"[{label}] {item['name']}: {item['detail']}")
        print(
            f"Stage B validation: {'PASS' if result['valid'] else 'FAIL'}"
            f" (warnings={len(result.get('warnings', []))})"
        )
    if not result["valid"]:
        raise SystemExit(2)


if __name__ == "__main__":
    main()

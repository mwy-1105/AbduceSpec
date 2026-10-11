"""Fail-closed semantic validator for AbduceSpec Stage C reports."""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path
from typing import Any, List, Mapping, Optional, Sequence, Tuple

from predicate_ir import identifier_roots, normalize_predicate
from demand_clustering import family_id_for_key, family_key, signature_payload
from stage_c_build import IMPLEMENTATION_REVISION, PIPELINE_ID, SCHEMA_VERSION

_LITERAL_SUFFIX_ARTIFACTS = {"f", "F", "u", "U", "l", "L", "ll", "LL"}


def _check(name: str, condition: bool, detail: object = "") -> Tuple[str, bool, object]:
    return name, bool(condition), detail


def _explicit_null(predicate: str) -> bool:
    value = normalize_predicate(predicate)
    return "\\null" in value or "NULL" in value


def _mask_quoted_literals(value: str) -> str:
    """Mask quoted literals for validator-side lexical sanity checks."""
    chars = list(value)
    quote = ""
    escaped = False
    for index, char in enumerate(chars):
        if quote:
            if escaped:
                escaped = False
                chars[index] = " "
            elif char == "\\":
                escaped = True
                chars[index] = " "
            elif char == quote:
                chars[index] = " "
                quote = ""
            else:
                chars[index] = " "
            continue
        if char in {'"', "'"}:
            quote = char
            chars[index] = " "
    return "".join(chars)


def _contains_true_order_operator(predicate: str) -> bool:
    """Independent validator check for a real <, <=, > or >= relation.

    Member access (->), shifts (<<, >>), implication (==>) and equivalence
    (<==>) are deliberately excluded.  This implementation is kept separate
    from predicate_ir.classify_atom so a classifier regression cannot validate
    itself merely by reusing the same helper.
    """
    value = _mask_quoted_literals(normalize_predicate(predicate))
    # Mask non-order multi-character operators before checking relations.
    # The replacement preserves string length, which keeps local adjacency
    # reasoning simple while remaining independent from predicate_ir's scanner.
    for token in ("<==>", "==>", "->", "<<", ">>"):
        value = value.replace(token, " " * len(token))
    if "<=" in value or ">=" in value:
        return True
    if re.search(r"(?<![<>=])<(?![<=>])", value):
        return True
    if re.search(r"(?<![-<>=])>(?![=>])", value):
        return True
    return False


def _call_precondition_context_complete(loc: Mapping[str, Any]) -> bool:
    mode = str(loc.get("call_precondition_binding_mode", ""))
    predicate = str(loc.get("instantiated_required_predicate", ""))
    exact_call = bool(loc.get("primary_call_id")) and bool(loc.get("primary_call_effect_id"))
    if mode == "SOURCE_REQUIRES_CLAUSE":
        return exact_call and bool(loc.get("required_clause_id")) and bool(predicate)
    if mode == "ASSERTION_GUARD_PROOF_INTRINSIC":
        return (
            exact_call and bool(predicate)
            and loc.get("goal_contract_clause_binding_source") == "STAGE_A_PROOF_INTRINSIC_PROPERTY_IDENTITY"
            and loc.get("proof_intrinsic_projection_kind") == "ASSERTION_GUARD_UNREACHABILITY_SUFFICIENT_CONDITION"
            and bool(loc.get("proof_intrinsic_property_id"))
            and bool(loc.get("source_guard_expression"))
            and normalize_predicate(str(loc.get("source_guard_expression", ""))) == normalize_predicate(predicate)
        )
    # Predicate-opaque external proof identities are intentionally not accepted
    # as synthesis-ready proof demand context.
    return False


def validate_report(report: Mapping[str, Any]) -> List[Tuple[str, bool, object]]:
    summary = report.get("summary", {})
    demands = list(report.get("demands", []))
    families = list(report.get("demand_families", []))
    constraints = list(report.get("hard_constraints", []))
    demand_ids = [str(x.get("demand_id", "")) for x in demands]
    family_ids = [str(x.get("family_id", "")) for x in families]
    constraint_ids = {str(x.get("constraint_id", "")) for x in constraints}
    deferred = [x for x in demands if x.get("deferred_non_generation")]
    generation = [
        x for x in demands
        if x.get("demand_class") not in {"NON_VACUITY", "GOAL_ACCOUNTING_EXPLANATION"}
        and not x.get("deferred_non_generation")
    ]
    eligible_generation = [x for x in generation if x.get("synthesis_eligible")]
    reference_accounting_failures = [
        (x.get("demand_id", ""), x.get("blocking_reasons", []))
        for x in demands
        if not bool(x.get("references_validated"))
        and not (
            not bool(x.get("synthesis_eligible"))
            and "INVALID_STAGE_B_REFERENCE" in x.get("blocking_reasons", [])
        )
    ]
    family_members = {member for family in families for member in family.get("demand_ids", [])}
    family_eligible_demands = {str(x.get("demand_id", "")) for x in generation if x.get("demand_class") not in {"MODEL_LIMITATION"}}
    hard_refs_valid = all(set(x.get("hard_constraint_ids", [])) <= constraint_ids for x in demands)
    projected = [x for x in generation if x.get("localization", {}).get("interface_predicate_projection_complete", False)]
    literal_anomalies = []
    for demand in generation:
        loc = demand.get("localization", {})
        allowed = set(str(x) for x in loc.get("boundary_symbols", [])) | set(str(x) for x in loc.get("callee_formal_symbols", []))
        for atom in demand.get("missing_atoms", []):
            for root in atom.get("root_symbols", []):
                if root in _LITERAL_SUFFIX_ARTIFACTS and root not in allowed:
                    literal_anomalies.append((demand.get("demand_id", ""), atom.get("predicate", ""), root))
    false_nullness = [
        (x.get("demand_id", ""), atom.get("predicate", ""))
        for x in generation for atom in x.get("missing_atoms", [])
        if atom.get("atom_class") == "NULLNESS" and not _explicit_null(str(atom.get("predicate", "")))
    ]
    false_order = [
        (x.get("demand_id", ""), atom.get("predicate", ""))
        for x in generation for atom in x.get("missing_atoms", [])
        if atom.get("atom_class") == "ORDER"
        and not _contains_true_order_operator(str(atom.get("predicate", "")))
    ]
    demands_by_id = {str(x.get("demand_id", "")): x for x in demands}
    family_integrity_failures = []
    family_entity_failures = []
    for family in families:
        members = [demands_by_id.get(str(x)) for x in family.get("demand_ids", [])]
        members = [x for x in members if x is not None]
        member_keys = {family_key(x) for x in members}
        entity_ids = {str(x.get("target_entity_id", "")) for x in members}
        if len(entity_ids) != 1 or not entity_ids or "" in entity_ids:
            family_entity_failures.append((
                family.get("family_id", ""),
                {"target_entity_ids": sorted(entity_ids)},
            ))
        if len(member_keys) != 1:
            family_integrity_failures.append((family.get("family_id", ""), "MEMBER_KEY_MISMATCH"))
            continue
        key = next(iter(member_keys))
        expected = signature_payload(key)
        expected_id = family_id_for_key(key)
        if (
            family.get("family_key") != expected
            or family.get("family_signature") != expected
            or str(family.get("family_id", "")) != expected_id
        ):
            family_integrity_failures.append((family.get("family_id", ""), {
                "expected": expected,
                "expected_family_id": expected_id,
                "actual": family.get("family_key", {}),
            }))
    transition_identity_failures = []
    for demand in generation:
        transitions = list(demand.get("localization", {}).get("callee_semantic_transition_facts", []))
        transition_ids = [str(x.get("transition_id", "")) for x in transitions]
        if transitions and (not all(transition_ids) or len(transition_ids) != len(set(transition_ids))):
            transition_identity_failures.append((demand.get("demand_id", ""), transition_ids))
        for transition in transitions:
            if not transition.get("source_relation_id") or not transition.get("provenance_ids"):
                transition_identity_failures.append((demand.get("demand_id", ""), transition))
        context_ids = list(demand.get("observation_context", {}).get("semantic_transition_ids", []))
        if demand.get("interface_slot") == "ENSURES" and context_ids != transition_ids:
            transition_identity_failures.append((demand.get("demand_id", ""), {"context_ids": context_ids, "transition_ids": transition_ids}))
    semantic_contract_failures = []
    expected_semantics = {
        "ENSURES": ("INSTANCE_OBSERVATION", True, False),
        "REQUIRES": ("ENTRY_OBLIGATION", True, False),
        "CALLSITE_REQUIRES": ("CALLSITE_OBLIGATION", True, False),
        "LOOP_VARIANT": ("VARIANT_CANDIDATE", False, True),
        "ASSIGNS": ("FRAME_OBLIGATION", True, False),
    }
    for demand in generation:
        slot = str(demand.get("interface_slot", ""))
        expected = expected_semantics.get(slot)
        if expected and (
            demand.get("demand_semantics") != expected[0]
            or bool(demand.get("requires_generalization")) != expected[1]
            or bool(demand.get("candidate_usable_as_universal")) != expected[2]
            or (bool(demand.get("synthesis_eligible")) and not bool(demand.get("observation_context_complete")))
        ):
            semantic_contract_failures.append((demand.get("demand_id", ""), {
                "slot": slot,
                "semantics": demand.get("demand_semantics"),
                "requires_generalization": demand.get("requires_generalization"),
                "candidate_usable_as_universal": demand.get("candidate_usable_as_universal"),
                "context_complete": demand.get("observation_context_complete"),
            }))
    deferred_integrity_failures = []
    for demand in deferred:
        loc = demand.get("localization", {})
        dependency_kind = str(demand.get("deferred_dependency_kind", ""))
        ids = [str(x) for x in demand.get("hard_constraint_ids", []) if x]
        valid = (
            demand.get("demand_class") == "MODEL_LIMITATION"
            and demand.get("interface_slot") == "HARD_CONSTRAINT"
            and bool(demand.get("target_entity_id"))
            and demand.get("confidence") in {"EXACT", "HIGH", "MEDIUM"}
            and demand.get("demand_semantics") == "DEFERRED_DEPENDENCY"
            and not bool(demand.get("synthesis_eligible"))
            and "DEFERRED_NON_GENERATION_TARGET" in demand.get("blocking_reasons", [])
            and bool(dependency_kind)
            and bool(ids)
            and set(ids) <= constraint_ids
            and bool(loc.get("interface_predicate_projection_complete"))
            and bool(loc.get("interface_predicate_projection_not_applicable"))
        )
        if not valid:
            deferred_integrity_failures.append((
                demand.get("demand_id", ""),
                {
                    "kind": dependency_kind,
                    "slot": demand.get("interface_slot"),
                    "confidence": demand.get("confidence"),
                    "hard_constraint_ids": ids,
                    "blocking_reasons": demand.get("blocking_reasons", []),
                },
            ))

    # Validation distinguishes report integrity from synthesis readiness.
    # A report may be structurally valid while carrying blocked/deferred targets;
    # those are explicit analysis results, not validator failures.
    selected_targets = int(summary.get("num_selected_targets", -1))
    unresolved_accounting = int(summary.get("num_unresolved_accounting_demands", -1))
    expected_demand_coverage = (len(demands) / selected_targets) if selected_targets > 0 else (1.0 if selected_targets == 0 else -1.0)
    localized_generation = [
        x for x in generation
        if x.get("target_entity_id") and str(x.get("interface_slot", "")) not in {"", "UNSUPPORTED"}
    ]
    projected_generation = [
        x for x in generation
        if x.get("localization", {}).get("interface_predicate_projection_complete", False)
    ]
    expected_localization_coverage = 1.0 if not generation else len(localized_generation) / len(generation)
    expected_projection_coverage = 1.0 if not generation else len(projected_generation) / len(generation)
    projection_failures_actual = [
        x for x in generation
        if str(x.get("interface_slot", "")) in {"ENSURES", "REQUIRES", "CALLSITE_REQUIRES", "LOOP_VARIANT"}
        and not x.get("localization", {}).get("interface_predicate_projection_complete", False)
    ]
    termination_failures_actual = [
        x for x in generation
        if str(x.get("interface_slot", "")) == "LOOP_VARIANT"
        and not x.get("localization", {}).get("loop_model", {}).get("termination_model_complete", False)
    ]
    context_failures_actual = [x for x in generation if not x.get("observation_context_complete", False)]
    blocked_generation = [x for x in generation if not x.get("synthesis_eligible")]
    blocked_integrity_failures = [
        (x.get("demand_id", ""), x.get("blocking_reasons", []))
        for x in blocked_generation
        if not x.get("blocking_reasons")
    ]
    input_validation = report.get("input_validation", {})
    input_passed = bool(input_validation.get("passed", False))
    input_quality_passed = bool(summary.get("input_quality_passed", input_passed))
    expected_continuation = report.get("run_status") == "COMPLETED" and input_passed
    expected_stage_c_eligible = (
        expected_continuation
        and input_quality_passed
        and bool(summary.get("accounting_complete", False))
        and abs(float(summary.get("demand_coverage", -1.0)) - 1.0) < 1e-12
        and abs(float(summary.get("interface_localization_coverage", -1.0)) - 1.0) < 1e-12
        and abs(float(summary.get("interface_predicate_projection_coverage", -1.0)) - 1.0) < 1e-12
        and int(summary.get("num_interface_projection_failures", -1)) == 0
        and int(summary.get("num_incomplete_termination_models", -1)) == 0
        and int(summary.get("num_literal_lexing_anomalies", -1)) == 0
        and int(summary.get("num_observation_context_failures", -1)) == 0
        and bool(summary.get("all_generation_targets_synthesis_eligible", False))
    )

    checks = [
        _check("schema_version", report.get("schema_version") == SCHEMA_VERSION, report.get("schema_version")),
        _check("implementation_revision", report.get("implementation", {}).get("revision") == IMPLEMENTATION_REVISION, report.get("implementation", {})),
        _check("pipeline_id", report.get("implementation", {}).get("pipeline_id") == PIPELINE_ID, report.get("implementation", {})),
        _check("run_status", report.get("run_status") == "COMPLETED", report.get("run_status")),
        _check("input_validation_hard_gates", input_passed, input_validation),
        _check("continuation_eligibility_consistent", bool(summary.get("stage_c_continuation_eligible", False)) == expected_continuation, {"reported": summary.get("stage_c_continuation_eligible"), "expected": expected_continuation}),
        _check("generation_eligibility_consistent", bool(summary.get("stage_c_generation_eligible", False)) == expected_continuation, {"reported": summary.get("stage_c_generation_eligible"), "expected": expected_continuation}),
        _check("demand_ids_nonempty_unique", (not demand_ids or all(demand_ids)) and len(demand_ids) == len(set(demand_ids)), len(demand_ids)),
        _check("family_ids_nonempty_unique", (not family_ids or all(family_ids)) and len(family_ids) == len(set(family_ids)), len(family_ids)),
        _check("target_demand_accounting", selected_targets >= 0 and selected_targets == len(demands), {"summary": summary.get("num_selected_targets"), "actual": len(demands)}),
        _check("demand_count_accounting", int(summary.get("num_demands", -1)) == len(demands), {"summary": summary.get("num_demands"), "actual": len(demands)}),
        _check("generation_target_accounting", int(summary.get("num_generation_targets", -1)) == len(generation), {"summary": summary.get("num_generation_targets"), "actual": len(generation)}),
        _check("deferred_target_accounting", int(summary.get("num_deferred_non_generation_targets", -1)) == len(deferred), {"summary": summary.get("num_deferred_non_generation_targets"), "actual": len(deferred)}),
        _check("eligible_target_accounting", int(summary.get("num_synthesis_eligible_demands", -1)) == len([x for x in demands if x.get("synthesis_eligible")]), summary.get("num_synthesis_eligible_demands")),
        _check("blocked_target_accounting", int(summary.get("num_blocked_generation_targets", -1)) == len(blocked_generation), {"summary": summary.get("num_blocked_generation_targets"), "actual": len(blocked_generation)}),
        _check("hard_constraint_accounting", int(summary.get("num_hard_constraints", -1)) == len(constraints), len(constraints)),
        _check("family_accounting", int(summary.get("num_demand_families", -1)) == len(families), len(families)),
        _check("accounting_complete_consistent", bool(summary.get("accounting_complete", False)) == (unresolved_accounting == 0), {"unresolved": unresolved_accounting}),
        _check("demand_coverage_consistent", expected_demand_coverage >= 0.0 and abs(float(summary.get("demand_coverage", -1.0)) - expected_demand_coverage) < 1e-12, {"reported": summary.get("demand_coverage"), "expected": expected_demand_coverage}),
        _check("interface_localization_coverage_consistent", abs(float(summary.get("interface_localization_coverage", -1.0)) - expected_localization_coverage) < 1e-12, {"reported": summary.get("interface_localization_coverage"), "expected": expected_localization_coverage}),
        _check("interface_projection_coverage_consistent", abs(float(summary.get("interface_predicate_projection_coverage", -1.0)) - expected_projection_coverage) < 1e-12, {"reported": summary.get("interface_predicate_projection_coverage"), "expected": expected_projection_coverage}),
        _check("interface_projection_failures_consistent", int(summary.get("num_interface_projection_failures", -1)) == len(projection_failures_actual), {"reported": summary.get("num_interface_projection_failures"), "actual": len(projection_failures_actual)}),
        _check("termination_model_failures_consistent", int(summary.get("num_incomplete_termination_models", -1)) == len(termination_failures_actual), {"reported": summary.get("num_incomplete_termination_models"), "actual": len(termination_failures_actual)}),
        _check("literal_lexing_anomalies", int(summary.get("num_literal_lexing_anomalies", -1)) == len(literal_anomalies) and not literal_anomalies, literal_anomalies[:20]),
        _check("nullness_classification_sound", not false_nullness, false_nullness[:20]),
        _check("order_classification_sound", not false_order, false_order[:20]),
        _check("all_generation_targets_eligible_consistent", bool(summary.get("all_generation_targets_synthesis_eligible", False)) == (len(eligible_generation) == len(generation)), {"eligible": len(eligible_generation), "generation": len(generation)}),
        _check("blocked_generation_targets_accounted", not blocked_integrity_failures, blocked_integrity_failures[:20]),
        _check("stage_b_reference_accounting", not reference_accounting_failures, reference_accounting_failures[:20]),
        _check("hard_constraint_references_valid", hard_refs_valid, None),
        _check("deferred_dependency_integrity", not deferred_integrity_failures, deferred_integrity_failures[:20]),
        _check("family_members_complete", family_eligible_demands <= family_members, {"missing": sorted(family_eligible_demands - family_members)[:20]}),
        _check("family_signature_integrity", not family_integrity_failures, family_integrity_failures[:20]),
        _check("family_concrete_entity_integrity", not family_entity_failures, family_entity_failures[:20]),
        _check("transition_identity_integrity", not transition_identity_failures, transition_identity_failures[:20]),
        _check("demand_semantics_contract", not semantic_contract_failures, semantic_contract_failures[:20]),
        _check("observation_context_failures_consistent", int(summary.get("num_observation_context_failures", -1)) == len(context_failures_actual), {"reported": summary.get("num_observation_context_failures"), "actual": len(context_failures_actual)}),
        _check("instance_observation_accounting", int(summary.get("num_instance_observation_demands", -1)) == len([x for x in generation if x.get("demand_semantics") == "INSTANCE_OBSERVATION"]), summary.get("num_instance_observation_demands")),
        _check("generalization_required_accounting", int(summary.get("num_generalization_required_demands", -1)) == len([x for x in generation if x.get("requires_generalization")]), summary.get("num_generalization_required_demands")),
        _check("universal_ready_accounting", int(summary.get("num_universal_ready_demands", -1)) == len([x for x in generation if x.get("candidate_usable_as_universal")]), summary.get("num_universal_ready_demands")),
        _check("stage_c_eligibility_consistent", bool(summary.get("stage_c_eligible", False)) == expected_stage_c_eligible, {"reported": summary.get("stage_c_eligible"), "expected": expected_stage_c_eligible}),
    ]
    for demand in generation:
        demand_id = str(demand.get("demand_id", ""))
        slot = str(demand.get("interface_slot", ""))
        loc = demand.get("localization", {})
        demand_predicate = str(demand.get("demand_predicate", ""))
        synthesis_eligible = bool(demand.get("synthesis_eligible", False))
        checks.extend([
            _check(f"{demand_id}:goal_id", bool(demand.get("goal_id")), demand.get("goal_id")),
            _check(f"{demand_id}:demand_class", bool(demand.get("demand_class")), demand.get("demand_class")),
            _check(f"{demand_id}:target_entity", bool(demand.get("target_entity_id")), demand.get("target_entity_id")),
            _check(f"{demand_id}:eligibility_accounted", synthesis_eligible or bool(demand.get("blocking_reasons")), demand.get("blocking_reasons", [])),
        ])
        # Only synthesis-ready targets must satisfy the complete interface
        # contract.  An unsupported/low-confidence target is a legitimate
        # blocked result when its reason is explicit and it cannot reach D.
        if not synthesis_eligible:
            continue
        checks.extend([
            _check(f"{demand_id}:interface_slot", slot not in {"", "UNSUPPORTED"}, slot),
            _check(f"{demand_id}:confidence", demand.get("confidence") in {"EXACT", "HIGH", "MEDIUM"}, demand.get("confidence")),
            _check(f"{demand_id}:demand_predicate", bool(demand_predicate) or slot in {"ASSIGNS", "LOCAL_ASSERT"}, demand_predicate),
            _check(f"{demand_id}:interface_projection", bool(loc.get("interface_predicate_projection_complete")) or slot in {"ASSIGNS", "LOCAL_ASSERT"}, loc.get("unresolved_projection_symbols", [])),
            _check(f"{demand_id}:observation_context", bool(demand.get("observation_context_complete")), demand.get("observation_context", {})),
        ])
        if slot == "ENSURES":
            formals = set(str(x) for x in loc.get("callee_formal_symbols", []))
            declared_globals = set(str(x) for x in loc.get("callee_global_symbols", []))
            global_refs = set(str(x) for x in loc.get("callee_global_symbol_refs", []))
            declared_types = set(str(x) for x in loc.get("callee_type_symbols", []))
            type_refs = set(str(x) for x in loc.get("callee_type_symbol_refs", []))
            roots = set(identifier_roots(demand_predicate))
            macros = {x for x in roots if x.isupper()}
            unresolved = roots - formals - global_refs - type_refs - macros
            projection_kind = str(loc.get("interface_projection_kind", ""))
            inferred_channel = "RESULT" if "\\result" in demand_predicate else "STATE"
            projection_channel = str(loc.get("observation_projection_channel", inferred_channel))
            fallback_steps = [x for x in loc.get("projection_steps", []) if x.get("kind") == "SOURCE_RETURN_RELATION_FALLBACK"]
            result_steps = [
                step for step in loc.get("projection_steps", [])
                if step.get("kind") in {"EXACT_LVALUE_RESULT_BINDING", "RESULT_BINDING"}
            ]
            projection_evidence_ok = True
            projection_evidence_detail: object = {
                "kind": projection_kind,
                "channel": projection_channel,
                "steps": list(loc.get("projection_steps", [])),
            }
            if projection_kind == "SOURCE_RETURN_RELATION_FALLBACK":
                projection_evidence_ok = (
                    projection_channel == "RESULT"
                    and bool(fallback_steps)
                    and all(step.get("source_return_fact_ids") for step in fallback_steps)
                    and "\\result" in demand_predicate
                )
            elif projection_kind == "CALLER_OBSERVATION_PROJECTION":
                exact_call = bool(loc.get("primary_call_id")) and bool(loc.get("primary_call_effect_id"))
                if projection_channel == "RESULT":
                    projection_evidence_ok = (
                        exact_call
                        and bool(result_steps)
                        and "\\result" in demand_predicate
                    )
                elif projection_channel == "STATE":
                    # A call may assign its scalar return to a caller local while
                    # the proof observation concerns an out-parameter/global
                    # state change.  Validate the state channel from exact call
                    # identity plus write/formal-actual evidence; the mere
                    # existence of result_assignment_target is irrelevant.
                    projection_evidence_ok = (
                        exact_call
                        and "\\result" not in demand_predicate
                        and bool(loc.get("formal_actual_map", {}))
                        and bool(
                            loc.get("callee_semantic_transition_facts")
                            or loc.get("semantic_write_expressions")
                        )
                    )
                else:
                    projection_evidence_ok = False
            else:
                projection_evidence_ok = False
            checks.extend([
                _check(f"{demand_id}:callee_observation", bool(loc.get("callee_observation_predicate")), loc.get("callee_observation_predicate", "")),
                _check(f"{demand_id}:callee_namespace", not unresolved, sorted(unresolved)),
                _check(f"{demand_id}:global_namespace_refs", global_refs <= declared_globals and (roots & declared_globals) <= global_refs, {"refs": sorted(global_refs), "declared": sorted(declared_globals)}),
                _check(f"{demand_id}:type_namespace_refs", type_refs <= declared_types and (roots & declared_types) <= type_refs, {"refs": sorted(type_refs)}),
                _check(f"{demand_id}:projection_kind_integrity", projection_evidence_ok, projection_evidence_detail),
            ])
        elif slot == "REQUIRES":
            checks.append(_check(f"{demand_id}:boundary_projection", bool(loc.get("boundary_projection_complete")) and bool(loc.get("boundary_obligation_predicate")), loc.get("boundary_obligation_predicate", "")))
        elif slot == "CALLSITE_REQUIRES":
            checks.append(_check(
                f"{demand_id}:exact_requires_binding",
                _call_precondition_context_complete(loc),
                {
                    "mode": loc.get("call_precondition_binding_mode", ""),
                    "call": loc.get("primary_call_id", ""),
                    "effect": loc.get("primary_call_effect_id", ""),
                    "clause": loc.get("required_clause_id", ""),
                    "property": loc.get("proof_intrinsic_property_id", ""),
                    "predicate": loc.get("instantiated_required_predicate", ""),
                },
            ))
        elif slot == "LOOP_VARIANT":
            model = loc.get("loop_model", {})
            checks.extend([
                _check(f"{demand_id}:termination_model", bool(model.get("termination_model_complete")), model),
                _check(f"{demand_id}:variant_candidate", bool(model.get("variant_candidate")), model.get("variant_candidate")),
                _check(f"{demand_id}:loop_update_fact", bool(model.get("update_fact_id")), model.get("update_fact_id")),
            ])
    return checks


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Validate an AbduceSpec Stage C report")
    parser.add_argument("--report", required=True)
    parser.add_argument("--quiet", action="store_true")
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = _parser().parse_args(argv)
    report = json.loads(Path(args.report).read_text(encoding="utf-8"))
    checks = validate_report(report)
    failed = [item for item in checks if not item[1]]
    if not args.quiet:
        for name, passed, detail in checks:
            status = "PASS" if passed else "FAIL"
            print(f"[{status}] {name}: {detail}")
        print(f"summary: passed={len(checks)-len(failed)} failed={len(failed)}")
    return 0 if not failed else 2


if __name__ == "__main__":
    raise SystemExit(main())

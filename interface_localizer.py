"""Typed interface-cut localization and caller/callee predicate projection.

Stage C.3 keeps source observations and additionally projects them into the
selected specification interface.  Projection is syntactic, provenance-rich,
and fail-closed: unresolved caller-local symbols block synthesis rather than
being silently copied into an invalid callee contract.
"""
from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

from predicate_ir import (
    expand_local_definitions,
    identifier_roots,
    implication,
    normalize_predicate,
    root_base,
    substitute_expression,
    substitute_identifier,
    stable_hash,
)
from stage_c_schema import Confidence, DemandClass, InterfaceSlot
import stage_c_settings


_STANDARD_C_TYPE_NAMES = {
    "size_t", "ptrdiff_t", "wchar_t", "max_align_t",
    "int8_t", "int16_t", "int32_t", "int64_t", "uint8_t", "uint16_t", "uint32_t", "uint64_t",
    "int_least8_t", "int_least16_t", "int_least32_t", "int_least64_t",
    "uint_least8_t", "uint_least16_t", "uint_least32_t", "uint_least64_t",
    "int_fast8_t", "int_fast16_t", "int_fast32_t", "int_fast64_t",
    "uint_fast8_t", "uint_fast16_t", "uint_fast32_t", "uint_fast64_t",
    "intptr_t", "uintptr_t", "intmax_t", "uintmax_t",
    "sig_atomic_t", "clock_t", "time_t", "FILE", "fpos_t",
}
_ASSERTION_INTRINSIC_BINDING = "STAGE_A_PROOF_INTRINSIC_PROPERTY_IDENTITY"
_ASSERTION_INTRINSIC_PROJECTION = "ASSERTION_GUARD_UNREACHABILITY_SUFFICIENT_CONDITION"
_EXTERNAL_INTRINSIC_BINDING = "STAGE_A_EXTERNAL_CONTRACT_PROPERTY_IDENTITY"
_EXTERNAL_INTRINSIC_PROJECTION = "OPAQUE_EXTERNAL_REQUIRES_IDENTITY_WITH_POSITIONAL_ACTUALS"


def _authoritative_function_exit_identity(goal: Mapping[str, Any], function: str, link: Mapping[str, Any]) -> bool:
    """Recognize only Frama-C's exact function-level exits property identity.

    This is a proof-object identity, not a textual guess about arbitrary OTHER
    goals.  Without an authoritative predicate for the abrupt-exit condition,
    Stage C records a deferred dependency rather than handing an opaque symbol
    to synthesis.
    """
    property_id = str(goal.get("property_id", ""))
    link_kind = str(link.get("link_kind", ""))
    return bool(
        function
        and property_id == f"{function}_exits"
        and link_kind in {"FUNCTION_EXITS_CONTRACT", "FUNCTION_FALLBACK", ""}
    )


def _deferred_localization(
    *,
    base: Mapping[str, Any],
    function_id: str,
    function: str,
    entity_id: str,
    dependency_kind: str,
    dependency: Mapping[str, Any],
    reason: str,
    confidence: str = Confidence.HIGH.value,
) -> Dict[str, Any]:
    return {
        **dict(base),
        "demand_class": DemandClass.MODEL_LIMITATION.value,
        "interface_slot": InterfaceSlot.HARD_CONSTRAINT.value,
        "target_function_id": function_id,
        "target_function": function,
        # Deferred dependencies are attached to the function interface.  The
        # source annotation/call/goal anchor is provenance, not a FUNCTION ID.
        "target_entity_id": function_id,
        "target_entity_kind": "FUNCTION",
        "source_entity_id": entity_id,
        "boundary_symbols": [],
        "boundary_obligation_predicate": "",
        "boundary_projection_complete": False,
        "interface_predicate_projection_complete": True,
        "interface_predicate_projection_not_applicable": True,
        "deferred_non_generation": True,
        "deferred_dependency_kind": dependency_kind,
        "deferred_dependency": dict(dependency),
        "localization_confidence": confidence,
        "localization_reasons": [reason],
        "interface_chain": [],
    }


def _as_int(value: object, default: int = -1) -> int:
    try:
        return int(value)  # type: ignore[arg-type]
    except (TypeError, ValueError):
        return default


def _source_order(item: Mapping[str, Any]) -> int:
    raw = item.get("raw", {}) if isinstance(item.get("raw", {}), Mapping) else {}
    return _as_int(item.get("source_order"), _as_int(raw.get("function_local_token_index"), _as_int(raw.get("token_index"), -1)))


def _is_simple_identifier(text: str) -> bool:
    value = normalize_predicate(text)
    roots = identifier_roots(value)
    return len(roots) == 1 and roots[0] == value


def _strip_wrapping_parentheses(text: str) -> str:
    value = normalize_predicate(text)
    changed = True
    while changed and len(value) >= 2 and value.startswith("(") and value.endswith(")"):
        depth = 0
        changed = False
        for index, char in enumerate(value):
            if char == "(": depth += 1
            elif char == ")": depth -= 1
            if depth == 0 and index != len(value) - 1:
                break
        else:
            value = value[1:-1]
            changed = True
    return value


@dataclass(frozen=True)
class StageBIndexes:
    functions_by_id: Mapping[str, Mapping[str, Any]]
    functions_by_name: Mapping[str, Mapping[str, Any]]
    loops_by_id: Mapping[str, Mapping[str, Any]]
    calls_by_id: Mapping[str, Mapping[str, Any]]
    statements_by_id: Mapping[str, Mapping[str, Any]]
    globals_by_name: Mapping[str, Mapping[str, Any]]
    types_by_name: Mapping[str, Mapping[str, Any]]
    facts_by_id: Mapping[str, Mapping[str, Any]]
    facts_by_function: Mapping[str, Sequence[Mapping[str, Any]]]
    annotations_by_id: Mapping[str, Mapping[str, Any]]
    summaries_by_id: Mapping[str, Mapping[str, Any]]
    summaries_by_function: Mapping[str, Mapping[str, Any]]
    effects_by_id: Mapping[str, Mapping[str, Any]]
    effects_by_caller_id: Mapping[str, Sequence[Mapping[str, Any]]]

    @classmethod
    def build(cls, stage_b: Mapping[str, Any]) -> "StageBIndexes":
        index = stage_b.get("program_index", {})
        evidence = stage_b.get("forward_evidence", {})
        functions = list(index.get("functions", []))
        loops = list(index.get("loops", []))
        calls = list(index.get("calls", []))
        statements = list(index.get("statements", []))
        globals_ = list(index.get("globals", []))
        type_declarations = list(index.get("type_declarations", []))
        types_by_name: Dict[str, Mapping[str, Any]] = {}
        for declaration in type_declarations:
            for name in declaration.get("names", []) or []:
                if name:
                    types_by_name.setdefault(str(name), declaration)
        facts = list(evidence.get("facts", []))
        annotations = list(evidence.get("annotations", []))
        summaries = list(evidence.get("function_summaries", []))
        effects = list(evidence.get("call_effects", []))
        facts_by_function: Dict[str, List[Mapping[str, Any]]] = {}
        for fact in facts:
            facts_by_function.setdefault(str(fact.get("function_id", "")), []).append(fact)
        effects_by_caller_id: Dict[str, List[Mapping[str, Any]]] = {}
        for effect in effects:
            effects_by_caller_id.setdefault(str(effect.get("caller_id", "")), []).append(effect)
        return cls(
            functions_by_id={str(x.get("entity_id", "")): x for x in functions if x.get("entity_id")},
            functions_by_name={str(x.get("name", "")): x for x in functions if x.get("name")},
            loops_by_id={str(x.get("entity_id", "")): x for x in loops if x.get("entity_id")},
            calls_by_id={str(x.get("entity_id", "")): x for x in calls if x.get("entity_id")},
            statements_by_id={str(x.get("entity_id", "")): x for x in statements if x.get("entity_id")},
            globals_by_name={str(x.get("name", "")): x for x in globals_ if x.get("name")},
            types_by_name=types_by_name,
            facts_by_id={str(x.get("entity_id", "")): x for x in facts if x.get("entity_id")},
            facts_by_function={key: tuple(value) for key, value in facts_by_function.items()},
            annotations_by_id={str(x.get("annotation_id", "")): x for x in annotations if x.get("annotation_id")},
            summaries_by_id={str(x.get("summary_id", "")): x for x in summaries if x.get("summary_id")},
            summaries_by_function={str(x.get("function", "")): x for x in summaries if x.get("function")},
            effects_by_id={str(x.get("call_effect_id", "")): x for x in effects if x.get("call_effect_id")},
            effects_by_caller_id={key: tuple(value) for key, value in effects_by_caller_id.items()},
        )


class InterfaceLocalizer:
    def __init__(self, indexes: StageBIndexes):
        self.indexes = indexes
        self._semantic_relation_cache: Dict[str, List[Dict[str, Any]]] = {}

    def localize(
        self,
        goal: Mapping[str, Any],
        bundle: Mapping[str, Any],
        predicate: str,
        link: Optional[Mapping[str, Any]] = None,
    ) -> Dict[str, Any]:
        kind = str(goal.get("kind") or bundle.get("goal_kind") or "OTHER").upper()
        function = str(goal.get("function") or bundle.get("function") or "")
        primary_id = str(bundle.get("primary_entity_id", ""))
        facts = [self.indexes.facts_by_id[x] for x in bundle.get("selected_fact_ids", []) if x in self.indexes.facts_by_id]
        effects = [self.indexes.effects_by_id[x] for x in bundle.get("selected_call_effect_ids", []) if x in self.indexes.effects_by_id]
        definitions = self._definitions(facts)
        expanded_predicate, expanded_roots = expand_local_definitions(predicate, definitions)
        expanded_paths = [expand_local_definitions(str(x), definitions)[0] for x in bundle.get("path_predicates", [])]
        root_symbols = list(dict.fromkeys(identifier_roots(predicate) + list(bundle.get("dependency_seed_roots", []))))
        link = dict(link or {})
        function_entity = self.indexes.functions_by_name.get(function, {})
        function_id = str(function_entity.get("entity_id", ""))
        base = self._base(function, primary_id, root_symbols, facts, effects, predicate, expanded_predicate, expanded_roots, expanded_paths)

        # A Stage-B generation-grade bundle may be semantically incomplete only
        # because one or more declared external calls have no body/contract
        # model.  Preserve that uncertainty explicitly; never ask Stage D/LLM
        # to invent the missing library/platform semantics.
        deferred_external = [
            dict(x) for x in bundle.get("deferred_semantic_dependencies", [])
            if str(x.get("kind", "")) == "EXTERNAL_CALL_SEMANTICS"
        ]
        if deferred_external:
            return _deferred_localization(
                base=base, function_id=function_id, function=function, entity_id=primary_id,
                dependency_kind="EXTERNAL_CALL_SEMANTICS",
                dependency={"dependencies": deferred_external},
                reason="Stage B localized the proof slice but explicitly deferred declared-external call semantics",
                confidence=Confidence.HIGH.value,
            )

        # Frama-C can expose a function-level `exits` proof identity without a
        # source ACSL predicate.  The exact identity is useful for accounting but
        # not a synthesis predicate; treating its name as a logical formula lets
        # an LLM invent preconditions/postconditions from an opaque token.
        if kind == "OTHER" and _authoritative_function_exit_identity(goal, function, link):
            return _deferred_localization(
                base=base, function_id=function_id, function=function, entity_id=primary_id,
                dependency_kind="FUNCTION_EXIT_PROOF_INTRINSIC",
                dependency={
                    "property_id": str(goal.get("property_id", "")),
                    "link_kind": str(link.get("link_kind", "")),
                    "predicate_available": False,
                },
                reason="authoritative function-exit proof identity has no source predicate and is retained as a non-generation dependency",
                confidence=Confidence.HIGH.value if str(link.get("link_kind", "")) == "FUNCTION_EXITS_CONTRACT" else Confidence.MEDIUM.value,
            )

        if kind == "CALL_PRECONDITION":
            return self._call_precondition(goal, bundle, effects, facts, predicate, expanded_predicate, expanded_roots, expanded_paths)
        if kind == "ASSIGNS":
            return self._simple_function_slot(
                function, primary_id, DemandClass.FRAME_EFFECT.value, InterfaceSlot.ASSIGNS.value,
                "WP assigns obligation is localized to the current function frame interface.",
                root_symbols, facts, effects, predicate, expanded_predicate, expanded_roots,
                expanded_paths=expanded_paths,
            )
        if kind == "TERMINATION":
            return self._termination(
                function,
                primary_id,
                root_symbols,
                facts,
                effects,
                predicate,
                expanded_predicate,
                expanded_roots,
                expanded_paths,
                link=link,
            )
        if kind.startswith("LOOP_"):
            slot = InterfaceSlot.LOOP_VARIANT.value if "VARIANT" in kind else InterfaceSlot.LOOP_INVARIANT.value
            demand_class = DemandClass.TERMINATION_DECREASE.value if "VARIANT" in kind else DemandClass.LOOP_INDUCTIVE.value
            return self._simple_function_slot(
                function, primary_id, demand_class, slot,
                "loop proof obligation is localized to its loop contract",
                root_symbols, facts, effects, predicate, expanded_predicate, expanded_roots,
                expanded_paths=expanded_paths,
            )

        exact_cut = self._exact_goal_lvalue_cut(function, primary_id, predicate)
        if exact_cut:
            exact_fact, exact_effect = exact_cut
            augmented_facts = list(facts)
            if exact_fact not in augmented_facts:
                augmented_facts.append(exact_fact)
            augmented_effects = list(effects)
            if exact_effect not in augmented_effects:
                augmented_effects.append(exact_effect)
            scored = [(32, exact_effect, [
                "goal predicate names a concrete lvalue with a unique direct-call reaching definition",
                "exact lvalue refinement overrides a coarser same-root dependency cut",
            ])] + [item for item in self._score_effects(augmented_effects, augmented_facts, root_symbols, predicate)
                  if str(item[1].get("call_effect_id", "")) != str(exact_effect.get("call_effect_id", ""))]
            return self._callee_post_relation(
                goal, bundle, scored[0], scored, augmented_facts, augmented_effects,
                predicate, expanded_predicate, expanded_roots, expanded_paths, exact_result_fact=exact_fact,
            )

        # If a concrete lvalue in the goal is visibly defined by a call but the
        # reaching definition is control-dependent, ambiguous, or otherwise not
        # certification-grade, do not fall back to a different same-root call.
        # Such a fallback can silently bind ``a[0]`` to the call that defined
        # ``a[9]`` in table-driven tests.  Preserve fail-closed semantics.
        if self._has_unresolved_exact_call_lvalue(function, primary_id, predicate):
            return self._simple_function_slot(
                function, primary_id, DemandClass.MODEL_LIMITATION.value, InterfaceSlot.UNSUPPORTED.value,
                "a concrete goal lvalue has a call reaching definition, but the exact cut is ambiguous or control-dependent",
                root_symbols, facts, effects, predicate, expanded_predicate, expanded_roots,
                expanded_paths=expanded_paths, confidence=Confidence.LOW.value,
            )

        scored = self._score_effects(effects, facts, root_symbols, predicate)
        chosen = scored[0] if scored else None
        if chosen and chosen[0] >= 8:
            return self._callee_post_relation(
                goal, bundle, chosen, scored, facts, effects, predicate, expanded_predicate, expanded_roots, expanded_paths,
            )

        summary = self.indexes.summaries_by_function.get(function, {})
        parameter_names = {str(x.get("name", "")) for x in summary.get("parameters", []) if x.get("name")}
        global_names = set(self.indexes.globals_by_name)
        boundary_roots = set(str(x) for x in bundle.get("boundary_dependency_roots", []))
        candidate_boundary = sorted((boundary_roots | set(root_symbols)) & parameter_names)
        boundary_obligation = implication(expanded_paths, expanded_predicate)
        obligation_roots = set(identifier_roots(boundary_obligation))
        projection_complete = bool(boundary_obligation) and obligation_roots <= (parameter_names | global_names)
        if candidate_boundary and projection_complete:
            return self._simple_function_slot(
                function, primary_id, DemandClass.FUNCTION_PRECONDITION.value, InterfaceSlot.REQUIRES.value,
                "unresolved proof roots cross the current function parameter boundary and are projected to entry-visible symbols",
                root_symbols, facts, effects, predicate, expanded_predicate, expanded_roots,
                boundary_symbols=candidate_boundary,
                expanded_paths=expanded_paths,
                boundary_obligation_predicate=boundary_obligation,
                boundary_projection_complete=True,
            )

        if chosen:
            return self._callee_post_relation(
                goal, bundle, chosen, scored, facts, effects, predicate, expanded_predicate, expanded_roots, expanded_paths,
                confidence_override=Confidence.MEDIUM.value,
            )

        if predicate:
            reasons = ["no interprocedural boundary dominates the selected evidence slice"]
            if candidate_boundary and not projection_complete:
                reasons.append("parameter-boundary projection retains caller-local symbols")
            return self._simple_function_slot(
                function, primary_id, DemandClass.LOCAL_RELATION.value, InterfaceSlot.LOCAL_ASSERT.value,
                "; ".join(reasons), root_symbols, facts, effects, predicate, expanded_predicate, expanded_roots,
                expanded_paths=expanded_paths,
                confidence=Confidence.MEDIUM.value,
            )
        return self._simple_function_slot(
            function, primary_id, DemandClass.MODEL_LIMITATION.value, InterfaceSlot.UNSUPPORTED.value,
            "the open goal has no recoverable predicate or supported typed localization",
            root_symbols, facts, effects, predicate, expanded_predicate, expanded_roots,
            expanded_paths=expanded_paths,
            confidence=Confidence.LOW.value,
        )

    def _call_precondition(
        self, goal: Mapping[str, Any], bundle: Mapping[str, Any],
        effects: Sequence[Mapping[str, Any]], facts: Sequence[Mapping[str, Any]],
        predicate: str, expanded_predicate: str, expanded_roots: Sequence[str],
        expanded_paths: Sequence[str],
    ) -> Dict[str, Any]:
        call_id = str(bundle.get("primary_entity_id", ""))
        call = self.indexes.calls_by_id.get(call_id, {})
        effect = next((x for x in effects if str(x.get("call_id", "")) == call_id), effects[0] if effects else {})
        caller = str(goal.get("function") or bundle.get("function") or "")
        caller_function = self.indexes.functions_by_name.get(caller, {})
        callee_id = str(effect.get("callee_id") or call.get("resolved_function_id") or "")
        callee = str(effect.get("callee") or call.get("callee") or goal.get("callee") or "")
        roots = identifier_roots(predicate)
        clause_id = str(bundle.get("goal_contract_clause_id", ""))
        binding_source = str(bundle.get("goal_contract_clause_binding_source", ""))
        property_id = str(bundle.get("proof_intrinsic_property_id", ""))
        projection_kind = str(bundle.get("proof_intrinsic_projection_kind", ""))
        source_guard = normalize_predicate(str(bundle.get("source_guard_expression", "")))
        predicate_available = bundle.get("proof_intrinsic_predicate_available")
        instantiated = normalize_predicate(predicate)
        binding_complete = bool(bundle.get("call_precondition_clause_binding_complete"))
        effect_id = str(effect.get("call_effect_id", ""))
        exact_call = bool(call_id and call and effect_id and str(effect.get("call_id", "")) == call_id)

        deferred_opaque = False
        if clause_id and instantiated and binding_complete and exact_call:
            binding_mode, context_complete = "SOURCE_REQUIRES_CLAUSE", True
            reasons = ["WP call-precondition goal is bound to an exact source requires clause"]
        elif (
            binding_source == _ASSERTION_INTRINSIC_BINDING
            and projection_kind == _ASSERTION_INTRINSIC_PROJECTION
            and property_id
            and source_guard
            and instantiated == source_guard
            and binding_complete
            and exact_call
            and str(effect.get("effect_status", "")) == "ASSERTION_GUARD"
        ):
            binding_mode, context_complete = "ASSERTION_GUARD_PROOF_INTRINSIC", True
            reasons = ["WP call-precondition is bound by exact proof-intrinsic assertion-guard identity"]
        elif (
            binding_source == _EXTERNAL_INTRINSIC_BINDING
            and projection_kind == _EXTERNAL_INTRINSIC_PROJECTION
            and property_id
            and predicate_available is False
            and exact_call
        ):
            # Stage B has authoritative external-property identity but no
            # predicate text.  Stage C must not infer a contract from a property
            # name such as ``sqrtf_requires_arg_positive``.  The dependency is
            # nevertheless fully localized to a concrete call, so represent it
            # as an explicit non-generation hard dependency rather than as a
            # malformed synthesis target.
            binding_mode, context_complete = "OPAQUE_EXTERNAL_PROOF_INTRINSIC", False
            deferred_opaque = True
            reasons = [
                "external proof-intrinsic identity is exact but predicate-opaque",
                "predicate semantics are deferred without inference from the property name",
            ]
        else:
            binding_mode, context_complete = "INCOMPLETE_CALL_PRECONDITION_BINDING", False
            reasons = ["call-precondition identity or concrete predicate context is incomplete"]

        deferred_payload = {
            "kind": "PREDICATE_OPAQUE_EXTERNAL_PRECONDITION",
            "property_id": property_id,
            "callee": callee,
            "call_id": call_id,
            "call_effect_id": effect_id,
            "actual_arguments": list(bundle.get("proof_intrinsic_actual_arguments", []) or []),
            "binding_source": binding_source,
            "projection_kind": projection_kind,
        } if deferred_opaque else {}

        return {
            **self._base(caller, call_id, roots, facts, effects, predicate, expanded_predicate, expanded_roots, expanded_paths),
            "demand_class": DemandClass.MODEL_LIMITATION.value if deferred_opaque else DemandClass.CALLER_ESTABLISHMENT.value,
            "interface_slot": InterfaceSlot.HARD_CONSTRAINT.value if deferred_opaque else InterfaceSlot.CALLSITE_REQUIRES.value,
            "target_function_id": str(caller_function.get("entity_id", "")),
            "target_function": caller,
            "target_entity_id": call_id,
            "target_entity_kind": "CALL",
            "primary_call_id": call_id,
            "primary_call_effect_id": effect_id,
            "required_callee_function_id": callee_id,
            "required_callee_function": callee,
            "required_clause_id": clause_id,
            "required_clause_ordinal": _as_int(bundle.get("goal_contract_clause_ordinal"), 0),
            "required_clause_text": str(bundle.get("goal_contract_clause_text", "")),
            "instantiated_required_predicate": instantiated,
            "formal_actual_map": dict(effect.get("formal_actual_map", {})),
            "call_precondition_binding_mode": binding_mode,
            "goal_contract_clause_binding_source": binding_source,
            "proof_intrinsic_property_id": property_id,
            "proof_intrinsic_projection_kind": projection_kind,
            "proof_intrinsic_actual_arguments": list(bundle.get("proof_intrinsic_actual_arguments", []) or []),
            "proof_intrinsic_predicate_available": predicate_available,
            "source_guard_expression": source_guard,
            "localization_confidence": (
                Confidence.HIGH.value
                if deferred_opaque
                else Confidence.EXACT.value
                if context_complete
                else Confidence.LOW.value
            ),
            "localization_reasons": reasons,
            "boundary_symbols": roots,
            "interface_predicate_projection_complete": bool(deferred_opaque or (context_complete and instantiated)),
            "interface_predicate_projection_not_applicable": bool(deferred_opaque),
            "deferred_non_generation": bool(deferred_opaque),
            "deferred_dependency_kind": "PREDICATE_OPAQUE_EXTERNAL_PRECONDITION" if deferred_opaque else "",
            "deferred_dependency": deferred_payload,
            "interface_chain": self._interface_chain(effects, primary_effect_id=effect_id),
        }

    def _callee_post_relation(
        self,
        goal: Mapping[str, Any],
        bundle: Mapping[str, Any],
        chosen: Tuple[int, Mapping[str, Any], List[str]],
        scored: Sequence[Tuple[int, Mapping[str, Any], List[str]]],
        facts: Sequence[Mapping[str, Any]],
        effects: Sequence[Mapping[str, Any]],
        predicate: str,
        expanded_predicate: str,
        expanded_roots: Sequence[str],
        expanded_paths: Sequence[str],
        *,
        confidence_override: str = "",
        exact_result_fact: Optional[Mapping[str, Any]] = None,
    ) -> Dict[str, Any]:
        score, effect, reasons = chosen
        callee_id = str(effect.get("callee_id", ""))
        callee = str(effect.get("callee", ""))
        summary = self.indexes.summaries_by_id.get(
            next((sid for sid in bundle.get("selected_callee_summary_ids", []) if self.indexes.summaries_by_id.get(sid, {}).get("function_id") == callee_id), ""),
            self.indexes.summaries_by_function.get(callee, {}),
        )
        caller_observation = normalize_predicate(predicate)
        result_target = normalize_predicate(str(exact_result_fact.get("target", ""))) if exact_result_fact else self._result_assignment_target(effect, facts)
        observation = caller_observation
        projection_steps: List[Dict[str, Any]] = []
        result_binding_applied = False
        if result_target:
            observation, changed = substitute_expression(observation, result_target, "\\result")
            result_binding_applied = bool(changed)
            if changed:
                projection_steps.append({
                    "kind": "EXACT_LVALUE_RESULT_BINDING" if exact_result_fact else "RESULT_BINDING",
                    "caller_expression": result_target, "callee_expression": "\\result",
                    "source_fact_id": str(exact_result_fact.get("entity_id", "")) if exact_result_fact else "",
                })

        formal_parameters = [dict(x) for x in summary.get("parameters", []) if x.get("name")]
        if not formal_parameters:
            # A precise call effect already carries the formal/actual binding.
            # Do not make interface localization depend on a precomputed return
            # summary merely to recover formal names.
            formal_parameters = [
                {"name": str(name)}
                for name in effect.get("formal_actual_map", {})
                if str(name)
            ]
        projection = self._project_to_callee(observation, effect, facts, formal_parameters)
        projection_steps.extend(projection["projection_steps"])
        confidence = confidence_override or (Confidence.EXACT.value if score >= 16 else Confidence.HIGH.value if score >= 10 else Confidence.MEDIUM.value)
        if not projection["projection_complete"] and confidence in {Confidence.EXACT.value, Confidence.HIGH.value}:
            confidence = Confidence.MEDIUM.value
        formal_names = [str(x.get("name", "")) for x in formal_parameters]
        semantic_relations = self._semantic_relations(callee_id)
        semantic_fallback: Dict[str, Any] = {}
        caller_residual = list(projection["unresolved_symbols"])
        if not projection["projection_complete"] and result_binding_applied:
            semantic_fallback = self._source_return_relation(summary, formal_names)
            if semantic_fallback.get("complete"):
                projection_steps.append({
                    "kind": "SOURCE_RETURN_RELATION_FALLBACK",
                    "unprojected_caller_observation": caller_observation,
                    "residual_caller_symbols": caller_residual,
                    "source_return_fact_ids": list(semantic_fallback.get("fact_ids", [])),
                })
                projection = {**projection, "predicate": str(semantic_fallback.get("predicate", "")),
                              "projection_complete": True, "unresolved_symbols": []}
                confidence = Confidence.HIGH.value
        projected_predicate = str(projection.get("predicate", ""))
        projected_roots = set(identifier_roots(projected_predicate))
        has_result = "\\result" in normalize_predicate(projected_predicate)
        observation_projection_channel = "RESULT" if has_result else "STATE"
        global_refs = sorted(projected_roots & set(self.indexes.globals_by_name))
        type_refs = sorted(projected_roots & (set(self.indexes.types_by_name) | _STANDARD_C_TYPE_NAMES))
        return {
            **self._base(str(goal.get("function", "")), str(bundle.get("primary_entity_id", "")), identifier_roots(predicate), facts, effects, predicate, expanded_predicate, expanded_roots, expanded_paths),
            "demand_class": DemandClass.CALLEE_POST_RELATION.value,
            "interface_slot": InterfaceSlot.ENSURES.value,
            "target_function_id": callee_id,
            "target_function": callee,
            "target_entity_id": callee_id,
            "target_entity_kind": "FUNCTION",
            "primary_call_effect_id": str(effect.get("call_effect_id", "")),
            "primary_call_id": str(effect.get("call_id", "")),
            "formal_actual_map": dict(effect.get("formal_actual_map", {})),
            "caller_observation_predicate": caller_observation,
            "callee_observation_predicate": projection["predicate"],
            "result_assignment_target": result_target,
            "callee_formal_symbols": formal_names,
            "callee_global_symbols": sorted(self.indexes.globals_by_name),
            "callee_global_symbol_refs": global_refs,
            "callee_type_symbols": sorted(set(self.indexes.types_by_name) | _STANDARD_C_TYPE_NAMES),
            "callee_type_symbol_refs": type_refs,
            "boundary_symbols": list(dict.fromkeys((["\\result"] if has_result else []) + formal_names + global_refs)),
            "observation_projection_channel": observation_projection_channel,
            "result_binding_applied": bool(result_binding_applied),
            "interface_predicate_projection_complete": projection["projection_complete"],
            "interface_projection_kind": "SOURCE_RETURN_RELATION_FALLBACK" if semantic_fallback.get("complete") else "CALLER_OBSERVATION_PROJECTION",
            "caller_oracle_residual_symbols": caller_residual if semantic_fallback.get("complete") else [],
            "unresolved_projection_symbols": projection["unresolved_symbols"],
            "projection_steps": projection_steps,
            "prestate_projection_fact_ids": projection["prestate_fact_ids"],
            "instance_bindings": projection["instance_bindings"],
            "semantic_return_cases": [dict(x) for x in effect.get("return_cases", [])],
            "semantic_write_expressions": list(effect.get("write_expressions", [])),
            "callee_semantic_transition_facts": semantic_relations,
            "localization_confidence": confidence,
            "localization_score": score,
            "localization_reasons": reasons,
            "secondary_interface_candidates": [
                {
                    "call_effect_id": str(candidate.get("call_effect_id", "")),
                    "callee_function_id": str(candidate.get("callee_id", "")),
                    "callee": str(candidate.get("callee", "")),
                    "score": candidate_score,
                    "reasons": candidate_reasons,
                }
                for candidate_score, candidate, candidate_reasons in scored[1:stage_c_settings.MAX_INTERFACE_CANDIDATES]
            ],
            "interface_chain": self._interface_chain(effects, primary_effect_id=str(effect.get("call_effect_id", ""))),
        }

    def _termination(
        self,
        function: str,
        primary_id: str,
        roots: Sequence[str],
        facts: Sequence[Mapping[str, Any]],
        effects: Sequence[Mapping[str, Any]],
        predicate: str,
        expanded_predicate: str,
        expanded_roots: Sequence[str],
        expanded_paths: Sequence[str],
        *,
        link: Mapping[str, Any],
    ) -> Dict[str, Any]:
        loop = self.indexes.loops_by_id.get(primary_id)
        if not loop:
            link_kind = str(link.get("link_kind", ""))
            binding_complete = bool(link.get("binding_complete", False))
            link_confidence = str(link.get("confidence", "UNKNOWN"))
            function_entity = self.indexes.functions_by_name.get(function, {})
            function_id = str(function_entity.get("entity_id", "")) or primary_id
            function_scoped = (
                bool(function_id)
                and primary_id == function_id
                and binding_complete
                and link_confidence in {Confidence.EXACT.value, Confidence.HIGH.value}
                and (
                    link_kind.startswith("FUNCTION_TERMINATION")
                    or str(link.get("binding_status", "")).startswith("BOUND_FUNCTION")
                )
            )
            if function_scoped:
                # Stage B intentionally did not claim a loop identity.  Do not
                # reinterpret ``_terminates_partN`` as a loop ordinal here.
                # Preserve the authoritative function-level proof partition as
                # a non-generation dependency so Stage C remains complete
                # without inventing an insertion point.
                entity_ids = [
                    str(x) for x in link.get("entity_ids", []) or []
                    if str(x)
                ]
                return {
                    **self._base(
                        function, primary_id, roots, facts, effects, predicate,
                        expanded_predicate, expanded_roots, expanded_paths,
                    ),
                    "demand_class": DemandClass.MODEL_LIMITATION.value,
                    "interface_slot": InterfaceSlot.HARD_CONSTRAINT.value,
                    "target_function_id": function_id,
                    "target_function": function,
                    "target_entity_id": function_id,
                    "target_entity_kind": "FUNCTION",
                    "localization_confidence": link_confidence,
                    "localization_reasons": [
                        "Stage B authoritatively retained the termination proof partition at function scope",
                        "Stage C does not infer a loop ordinal from a generated _terminates_partN suffix",
                    ],
                    "interface_predicate_projection_complete": True,
                    "interface_predicate_projection_not_applicable": True,
                    "deferred_non_generation": True,
                    "deferred_dependency_kind": "FUNCTION_TERMINATION_PROOF_PARTITION",
                    "deferred_dependency": {
                        "kind": "FUNCTION_TERMINATION_PROOF_PARTITION",
                        "link_kind": link_kind,
                        "binding_status": str(link.get("binding_status", "")),
                        "termination_part": link.get("termination_part"),
                        "termination_partitioned": bool(link.get("termination_partitioned", False)),
                        "candidate_entity_ids": entity_ids,
                        "reason": (
                            "No unique loop insertion interface is proven by Stage B; "
                            "the proof partition is preserved without ordinal guessing."
                        ),
                    },
                }
            return self._simple_function_slot(
                function, primary_id, DemandClass.TERMINATION_DECREASE.value,
                InterfaceSlot.LOOP_VARIANT.value,
                "termination goal has no concrete loop anchor and no authoritative function-scope deferred binding",
                roots, facts, effects, predicate, expanded_predicate, expanded_roots,
                expanded_paths=expanded_paths,
                confidence=Confidence.MEDIUM.value,
            )

        induction = str(loop.get("induction_variable", ""))
        bound = str(loop.get("bound_expression", ""))
        relation = str(loop.get("relation", ""))
        update = self._loop_update(induction, facts)
        variant = ""
        if update.get("direction") == "INCREASING" and relation in {"<", "<="} and induction and bound:
            variant = normalize_predicate(f"({bound})-({induction})")
        elif update.get("direction") == "DECREASING" and relation in {">", ">="} and induction and bound:
            variant = normalize_predicate(f"({induction})-({bound})")
        complete = bool(induction and bound and relation and update.get("expression") and variant)
        reasons = ["termination goal is linked to a concrete loop"]
        reasons.append(
            "loop bound and monotone update were recovered from Stage B evidence"
            if complete
            else "structured loop update or direction is incomplete"
        )
        return {
            **self._base(function, primary_id, roots, facts, effects, predicate, expanded_predicate, expanded_roots, expanded_paths),
            "demand_class": DemandClass.TERMINATION_DECREASE.value,
            "interface_slot": InterfaceSlot.LOOP_VARIANT.value,
            "target_function_id": str(loop.get("function_id", "")),
            "target_function": str(loop.get("function", function)),
            "target_entity_id": primary_id,
            "target_entity_kind": "LOOP",
            "localization_confidence": Confidence.HIGH.value if complete else Confidence.MEDIUM.value,
            "localization_reasons": reasons,
            "interface_predicate_projection_complete": complete,
            "loop_model": {
                "condition": loop.get("condition", ""),
                "induction_variable": induction,
                "bound_expression": bound,
                "relation": relation,
                "step_expression": update.get("expression", ""),
                "step_direction": update.get("direction", ""),
                "step_amount": update.get("amount", ""),
                "update_fact_id": update.get("fact_id", ""),
                "variant_candidate": variant,
                "termination_model_complete": complete,
            },
        }

    def _base(
        self,
        function: str,
        primary_id: str,
        roots: Sequence[str],
        facts: Sequence[Mapping[str, Any]],
        effects: Sequence[Mapping[str, Any]],
        predicate: str,
        expanded_predicate: str,
        expanded_roots: Sequence[str],
        expanded_paths: Sequence[str],
    ) -> Dict[str, Any]:
        return {
            "caller_function": function,
            "source_entity_id": primary_id,
            "goal_predicate": normalize_predicate(predicate),
            "expanded_goal_predicate": expanded_predicate,
            "expanded_path_condition": list(expanded_paths),
            "expanded_local_symbols": list(expanded_roots),
            "goal_root_symbols": list(dict.fromkeys(roots)),
            "selected_fact_ids": [str(x.get("entity_id", "")) for x in facts if x.get("entity_id")],
            "selected_call_effect_ids": [str(x.get("call_effect_id", "")) for x in effects if x.get("call_effect_id")],
        }

    def _simple_function_slot(
        self,
        function: str,
        primary_id: str,
        demand_class: str,
        slot: str,
        reason: str,
        roots: Sequence[str],
        facts: Sequence[Mapping[str, Any]],
        effects: Sequence[Mapping[str, Any]],
        predicate: str,
        expanded_predicate: str,
        expanded_roots: Sequence[str],
        *,
        expanded_paths: Sequence[str],
        boundary_symbols: Optional[Sequence[str]] = None,
        boundary_obligation_predicate: str = "",
        boundary_projection_complete: bool = False,
        confidence: str = Confidence.HIGH.value,
    ) -> Dict[str, Any]:
        function_entity = self.indexes.functions_by_name.get(function, {})
        target_kind = "LOOP" if primary_id in self.indexes.loops_by_id else "FUNCTION"
        target_id = primary_id if target_kind == "LOOP" else str(function_entity.get("entity_id", primary_id))
        return {
            **self._base(function, primary_id, roots, facts, effects, predicate, expanded_predicate, expanded_roots, expanded_paths),
            "demand_class": demand_class,
            "interface_slot": slot,
            "target_function_id": str(function_entity.get("entity_id", "")),
            "target_function": function,
            "target_entity_id": target_id,
            "target_entity_kind": target_kind,
            "boundary_symbols": list(boundary_symbols or roots),
            "boundary_obligation_predicate": normalize_predicate(boundary_obligation_predicate),
            "boundary_projection_complete": bool(boundary_projection_complete),
            "interface_predicate_projection_complete": bool(boundary_projection_complete) if slot == InterfaceSlot.REQUIRES.value else bool(predicate),
            "localization_confidence": confidence,
            "localization_reasons": [reason],
            "interface_chain": self._interface_chain(effects),
        }

    def _definitions(self, facts: Sequence[Mapping[str, Any]]) -> Dict[str, str]:
        ordered = sorted(
            (x for x in facts if str(x.get("fact_type", "")) == "WRITE" and x.get("target") and x.get("value")),
            key=lambda x: (_as_int(x.get("original_line"), -1), _source_order(x)),
        )
        result: Dict[str, str] = {}
        for fact in ordered:
            target = str(fact.get("target", ""))
            if target and _is_simple_identifier(target):
                result[target] = str(fact.get("value", ""))
        return result

    def _definition_facts(self, facts: Sequence[Mapping[str, Any]], before_order: int) -> Dict[str, Mapping[str, Any]]:
        ordered = sorted(
            (x for x in facts if str(x.get("fact_type", "")) == "WRITE" and x.get("target") and x.get("value") and (_source_order(x) < before_order or before_order < 0)),
            key=lambda x: (_as_int(x.get("original_line"), -1), _source_order(x)),
        )
        result: Dict[str, Mapping[str, Any]] = {}
        for fact in ordered:
            target = str(fact.get("target", ""))
            if _is_simple_identifier(target):
                result[target] = fact
        return result

    def _project_to_callee(
        self,
        observation: str,
        effect: Mapping[str, Any],
        facts: Sequence[Mapping[str, Any]],
        formal_parameters: Sequence[Mapping[str, Any]],
    ) -> Dict[str, Any]:
        value = normalize_predicate(observation)
        mappings = dict(effect.get("formal_actual_map", {}))
        pointer_depth = {str(x.get("name", "")): _as_int(x.get("pointer_depth"), 0) for x in formal_parameters}
        steps: List[Dict[str, Any]] = []
        instance_bindings: List[Dict[str, Any]] = []

        # Pointer/lvalue mappings are applied before scalar bindings.
        pointer_items: List[Tuple[str, str]] = []
        scalar_items: List[Tuple[str, str]] = []
        for formal, actual in mappings.items():
            actual_norm = _strip_wrapping_parentheses(str(actual))
            instance_bindings.append({"formal": formal, "actual": actual_norm})
            if pointer_depth.get(formal, 0) > 0:
                pointer_items.append((formal, actual_norm))
            else:
                scalar_items.append((formal, actual_norm))

        for formal, actual in sorted(pointer_items, key=lambda item: len(item[1]), reverse=True):
            before = value
            if actual.startswith("&"):
                base = _strip_wrapping_parentheses(actual[1:])
                if _is_simple_identifier(base):
                    # object.field and object[index] before replacing object itself
                    value = re.sub(rf"(?<![A-Za-z0-9_$]){re.escape(base)}\.", f"{formal}->", value)
                    value = re.sub(rf"(?<![A-Za-z0-9_$]){re.escape(base)}(\[[^\]]+\])", rf"(*{formal})\1", value)
                    value, _ = substitute_expression(value, f"&{base}", formal)
                    value, _ = substitute_identifier(value, base, f"*{formal}")
                else:
                    value, _ = substitute_expression(value, actual, formal)
                    value, _ = substitute_expression(value, base, f"*{formal}")
            else:
                value = re.sub(rf"(?<![A-Za-z0-9_$]){re.escape(actual)}->", f"{formal}->", value)
                value = re.sub(rf"(?<![A-Za-z0-9_$]){re.escape(actual)}(\[[^\]]+\])", rf"{formal}\1", value)
                value, _ = substitute_expression(value, f"*{actual}", f"*{formal}")
                value, _ = substitute_expression(value, actual, formal)
            value = normalize_predicate(value)
            if value != before:
                steps.append({"kind": "FORMAL_ACTUAL_LVALUE", "formal": formal, "actual": actual, "result": value})

        # Unique scalar actuals can be lifted into formal observations.  The
        # concrete binding remains in instance_bindings, so no generality claim
        # is made at this stage.
        actual_counts: Dict[str, int] = {}
        for _, actual in scalar_items:
            actual_counts[actual] = actual_counts.get(actual, 0) + 1
        for formal, actual in sorted(scalar_items, key=lambda item: len(item[1]), reverse=True):
            if actual_counts.get(actual, 0) != 1:
                continue
            before = value
            value, changed = substitute_expression(value, actual, formal)
            if changed:
                steps.append({"kind": "FORMAL_ACTUAL_VALUE", "formal": formal, "actual": actual, "result": value})

        call_order = _as_int(effect.get("source_order"), -1)
        definition_facts = self._definition_facts(facts, call_order)
        mutable_roots = {root_base(str(x)) for x in effect.get("write_expressions", []) if root_base(str(x))}
        prestate_fact_ids: List[str] = []
        allowed = set(mappings) | set(self.indexes.globals_by_name)
        allowed |= set(self.indexes.types_by_name) | _STANDARD_C_TYPE_NAMES
        allowed |= {name for name in identifier_roots(value) if name.isupper()}

        for root in list(identifier_roots(value)):
            if root in allowed:
                continue
            fact = definition_facts.get(root)
            if not fact:
                continue
            rhs = normalize_predicate(str(fact.get("value", "")))
            projected_rhs = rhs
            # Reuse the same direct projection without recursively consuming
            # snapshot definitions.
            for formal, actual in sorted(pointer_items, key=lambda item: len(item[1]), reverse=True):
                if actual.startswith("&"):
                    base = _strip_wrapping_parentheses(actual[1:])
                    projected_rhs = re.sub(rf"(?<![A-Za-z0-9_$]){re.escape(base)}\.", f"{formal}->", projected_rhs)
                    projected_rhs, _ = substitute_expression(projected_rhs, f"&{base}", formal)
                    projected_rhs, _ = substitute_identifier(projected_rhs, base, f"*{formal}")
                else:
                    projected_rhs = re.sub(rf"(?<![A-Za-z0-9_$]){re.escape(actual)}->", f"{formal}->", projected_rhs)
                    projected_rhs, _ = substitute_expression(projected_rhs, actual, formal)
            rhs_roots = set(identifier_roots(rhs))
            if rhs_roots & mutable_roots:
                projected_rhs = f"\\old({normalize_predicate(projected_rhs)})"
            value, changed = substitute_identifier(value, root, projected_rhs)
            if changed:
                fact_id = str(fact.get("entity_id", ""))
                if fact_id:
                    prestate_fact_ids.append(fact_id)
                steps.append({"kind": "SNAPSHOT_TO_PRESTATE", "caller_symbol": root, "source_fact_id": fact_id, "callee_expression": projected_rhs})

        remaining = [x for x in identifier_roots(value) if x not in allowed and not x.isupper()]
        return {
            "predicate": normalize_predicate(value),
            "projection_complete": not remaining,
            "unresolved_symbols": remaining,
            "projection_steps": steps,
            "prestate_fact_ids": list(dict.fromkeys(prestate_fact_ids)),
            "instance_bindings": instance_bindings,
        }

    def _loop_update(self, induction: str, facts: Sequence[Mapping[str, Any]]) -> Dict[str, str]:
        candidates = [
            x for x in facts
            if str(x.get("fact_type", "")) == "UPDATE" and str(x.get("target", "")) == induction
        ]
        candidates.sort(key=lambda x: (_as_int(x.get("original_line"), -1), _source_order(x)))
        if not candidates:
            return {}
        fact = candidates[-1]
        expression = normalize_predicate(str(fact.get("expression") or fact.get("normalized_text") or ""))
        operator = str(fact.get("operator", ""))
        direction = ""
        amount = ""
        if operator == "++" or expression in {f"++{induction}", f"{induction}++"}:
            direction, amount = "INCREASING", "1"
        elif operator == "--" or expression in {f"--{induction}", f"{induction}--"}:
            direction, amount = "DECREASING", "1"
        elif operator == "+=" or re.search(rf"^{re.escape(induction)}\+=", expression):
            direction = "INCREASING"
            amount = expression.split("+=", 1)[1] if "+=" in expression else str(fact.get("value", ""))
        elif operator == "-=" or re.search(rf"^{re.escape(induction)}-=", expression):
            direction = "DECREASING"
            amount = expression.split("-=", 1)[1] if "-=" in expression else str(fact.get("value", ""))
        return {
            "fact_id": str(fact.get("entity_id", "")),
            "expression": expression,
            "direction": direction,
            "amount": normalize_predicate(amount),
        }

    def _semantic_relations(self, function_id: str, *, _stack: Optional[Set[str]] = None) -> List[Dict[str, Any]]:
        if function_id in self._semantic_relation_cache:
            return [dict(x) for x in self._semantic_relation_cache[function_id]]
        stack = set(_stack or set())
        if function_id in stack:
            return []
        stack.add(function_id)
        relations: List[Dict[str, Any]] = []
        for fact in self.indexes.facts_by_function.get(function_id, ()): 
            if str(fact.get("fact_type", "")) not in {"WRITE", "RETURN"}:
                continue
            source_relation_id = str(fact.get("entity_id", ""))
            relations.append({
                "transition_id": stable_hash(
                    function_id, "DIRECT_BODY_FACT", source_relation_id,
                    normalize_predicate(str(fact.get("target", ""))),
                    normalize_predicate(str(fact.get("value", ""))),
                    tuple(normalize_predicate(str(x.get("predicate", ""))) for x in fact.get("control_context", []) if x.get("predicate")),
                    prefix="trel:",
                ),
                "relation_id": source_relation_id,
                "source_relation_id": source_relation_id,
                "origin": "DIRECT_BODY_FACT",
                "fact_type": str(fact.get("fact_type", "")),
                "target": normalize_predicate(str(fact.get("target", ""))),
                "value": normalize_predicate(str(fact.get("value", ""))),
                "operator": str(fact.get("operator", "")),
                "expression": normalize_predicate(str(fact.get("expression") or fact.get("normalized_text") or "")),
                "path_predicates": [normalize_predicate(str(x.get("predicate", ""))) for x in fact.get("control_context", []) if x.get("predicate")],
                "source_order": _source_order(fact),
                "original_line": fact.get("original_line"),
                "confidence": fact.get("confidence", ""),
                "provenance_ids": [str(fact.get("entity_id", ""))],
            })
        for effect in self.indexes.effects_by_caller_id.get(function_id, ()):
            callee_id = str(effect.get("callee_id", ""))
            if not callee_id or callee_id in stack or not effect.get("instantiation_complete"):
                continue
            nested = self._semantic_relations(callee_id, _stack=stack)
            mapping = dict(effect.get("formal_actual_map", {}))
            for item in nested:
                instantiated = dict(item)
                for key in ("target", "value", "expression"):
                    text = str(instantiated.get(key, ""))
                    for formal, actual in sorted(mapping.items(), key=lambda pair: len(str(pair[0])), reverse=True):
                        text, _ = substitute_identifier(text, str(formal), str(actual))
                    instantiated[key] = normalize_predicate(text)
                paths = []
                for path in instantiated.get("path_predicates", []):
                    text = str(path)
                    for formal, actual in sorted(mapping.items(), key=lambda pair: len(str(pair[0])), reverse=True):
                        text, _ = substitute_identifier(text, str(formal), str(actual))
                    paths.append(normalize_predicate(text))
                instantiated["path_predicates"] = paths
                instantiated["origin"] = "TRANSITIVE_INTERNAL_CALL"
                instantiated["via_call_effect_id"] = str(effect.get("call_effect_id", ""))
                instantiated["via_callee_function_id"] = callee_id
                instantiated["source_relation_id"] = str(item.get("source_relation_id") or item.get("relation_id", ""))
                instantiated["provenance_ids"] = list(dict.fromkeys(list(item.get("provenance_ids", [])) + [str(effect.get("call_effect_id", ""))]))
                instantiated["transition_id"] = stable_hash(
                    function_id,
                    "TRANSITIVE_INTERNAL_CALL",
                    instantiated.get("source_relation_id", ""),
                    instantiated.get("via_call_effect_id", ""),
                    instantiated.get("fact_type", ""),
                    instantiated.get("target", ""),
                    instantiated.get("operator", ""),
                    instantiated.get("value", ""),
                    tuple(instantiated.get("path_predicates", [])),
                    prefix="trel:",
                )
                relations.append(instantiated)
        relations.sort(key=lambda x: (_as_int(x.get("original_line"), -1), _as_int(x.get("source_order"), -1), str(x.get("transition_id", ""))))
        dedup: Dict[Tuple[str, str, str, str, Tuple[str, ...]], Dict[str, Any]] = {}
        for item in relations:
            key = (
                str(item.get("fact_type", "")), str(item.get("target", "")), str(item.get("operator", "")),
                str(item.get("value", "")), tuple(item.get("path_predicates", [])),
            )
            dedup.setdefault(key, item)
        final = list(dedup.values())
        self._semantic_relation_cache[function_id] = [dict(x) for x in final]
        return [dict(x) for x in final]

    def _score_effects(
        self,
        effects: Sequence[Mapping[str, Any]],
        facts: Sequence[Mapping[str, Any]],
        roots: Sequence[str],
        predicate: str,
    ) -> List[Tuple[int, Mapping[str, Any], List[str]]]:
        root_set = set(roots) | set(identifier_roots(predicate))
        writes = [x for x in facts if str(x.get("fact_type", "")) == "WRITE"]
        result: List[Tuple[int, Mapping[str, Any], List[str]]] = []
        for effect in effects:
            score = 0
            reasons: List[str] = []
            callee = str(effect.get("callee", ""))
            line = _as_int(effect.get("original_line"), -1)
            for fact in writes:
                target = str(fact.get("target", ""))
                value = str(fact.get("value", ""))
                fact_line = _as_int(fact.get("original_line"), -2)
                if callee and fact_line == line and callee in value:
                    score += 12
                    reasons.append("call result reaches a goal-root definition at the same source anchor")
                if fact_line == line and root_base(target) in root_set:
                    score += 4
                    reasons.append("a goal root is written at the call source anchor")
            effect_writes = {root_base(str(x)) for x in effect.get("write_expressions", []) if root_base(str(x))}
            effect_reads = {root_base(str(x)) for x in effect.get("read_expressions", []) if root_base(str(x))}
            if effect_writes & root_set:
                score += 10
                reasons.append("callee effects write memory referenced by the goal")
            if effect_reads & root_set:
                score += 2
                reasons.append("callee reads goal-relevant state")
            if effect.get("return_cases"):
                score += 2
                reasons.append("callee has a source-derived return relation")
            if effect.get("eligible_for_certification"):
                score += 1
            result.append((score, effect, list(dict.fromkeys(reasons))))
        result.sort(key=lambda item: (item[0], _as_int(item[1].get("original_line"), -1), str(item[1].get("call_effect_id", ""))), reverse=True)
        return result

    def _result_assignment_target(self, effect: Mapping[str, Any], facts: Sequence[Mapping[str, Any]]) -> str:
        callee = str(effect.get("callee", ""))
        line = _as_int(effect.get("original_line"), -1)
        candidates = [
            x for x in facts
            if str(x.get("fact_type", "")) == "WRITE"
            and _as_int(x.get("original_line"), -2) == line
            and callee and callee in str(x.get("value", ""))
        ]
        if not candidates:
            return ""
        targets = {normalize_predicate(str(x.get("target", ""))) for x in candidates if x.get("target")}
        return next(iter(targets)) if len(targets) == 1 else ""

    def _goal_anchor_position(self, primary_id: str) -> Tuple[int, int]:
        """Return a conservative source position for the proof-goal anchor.

        Stage B uses different ordinal domains for some entity classes (for
        example, annotation character offsets versus evidence token ordinals).
        Original source line is therefore the primary ordering dimension; the
        entity-local ordinal is retained only as a same-kind tie-breaker.
        """
        item = self.indexes.annotations_by_id.get(primary_id, {}) or self.indexes.statements_by_id.get(primary_id, {})
        if not item:
            return -1, -1
        return _as_int(item.get("original_line"), _as_int(item.get("line"), -1)), _source_order(item)

    def _effect_for_write_fact(
        self,
        fact: Mapping[str, Any],
        effects: Sequence[Mapping[str, Any]],
    ) -> Optional[Mapping[str, Any]]:
        """Resolve the unique internal call whose value defines *fact*.

        A caller-side assignment such as ``ret = f(x)`` proves an exact
        caller/callee result boundary even when Stage B cannot summarize every
        path inside ``f`` as a closed return relation.  Return summaries are
        useful evidence for generalization/fallback, but they are not a
        prerequisite for identifying the call interface itself.
        """
        line = _as_int(fact.get("original_line"), -1)
        value = normalize_predicate(str(fact.get("value", "")))
        exact: List[Mapping[str, Any]] = []
        fallback: List[Mapping[str, Any]] = []
        for effect in effects:
            if _as_int(effect.get("original_line"), -2) != line:
                continue
            if not effect.get("eligible_for_certification"):
                continue
            callee_id = str(effect.get("callee_id", ""))
            if not callee_id:
                continue
            if str(effect.get("effect_status", "")) not in {"INTERNAL_INSTANTIATED", ""}:
                continue
            call = self.indexes.calls_by_id.get(str(effect.get("call_id", "")), {})
            if not call:
                continue
            resolved_id = str(call.get("resolved_function_id", ""))
            if resolved_id and resolved_id != callee_id:
                continue
            call_text = normalize_predicate(str(call.get("normalized_text", "")))
            callee = str(effect.get("callee", ""))
            if call_text and call_text in value:
                exact.append(effect)
            elif callee and re.search(
                rf"(?<![A-Za-z0-9_$]){re.escape(callee)}\s*\(",
                value,
            ):
                fallback.append(effect)
        pool = exact if exact else fallback
        return pool[0] if len(pool) == 1 else None

    def _exact_goal_lvalue_cut(self, caller_function: str, primary_id: str, predicate: str) -> Optional[Tuple[Mapping[str, Any], Mapping[str, Any]]]:
        function_id = str(self.indexes.functions_by_name.get(caller_function, {}).get("entity_id", ""))
        if not function_id: return None
        goal_line, _goal_order = self._goal_anchor_position(primary_id)
        facts = self.indexes.facts_by_function.get(function_id, ())
        effects = self.indexes.effects_by_caller_id.get(function_id, ())
        pred = normalize_predicate(predicate)
        matches = []
        for fact in facts:
            if str(fact.get("fact_type", "")) != "WRITE":
                continue
            target = normalize_predicate(str(fact.get("target", "")))
            if not target:
                continue
            _, occurs = substitute_expression(pred, target, "__stage_c_exact_lvalue__")
            if not occurs:
                continue
            fact_line = _as_int(fact.get("original_line"), _as_int(fact.get("line"), -1))
            # Do not compare unlike Stage-B ordinal domains.  A reaching
            # definition must be on an earlier source line; same-line ordering
            # is deliberately left unresolved and therefore fails closed.
            if goal_line >= 0 and (fact_line < 0 or fact_line >= goal_line):
                continue
            if fact.get("control_context"):
                continue
            effect = self._effect_for_write_fact(fact, effects)
            if effect is not None:
                matches.append((len(target), fact_line, _source_order(fact), fact, effect))
        if not matches:
            return None
        max_specificity = max(x[0] for x in matches)
        matches = [x for x in matches if x[0] == max_specificity]
        latest_position = max((x[1], x[2]) for x in matches)
        latest = [x for x in matches if (x[1], x[2]) == latest_position]
        return (latest[0][3], latest[0][4]) if len(latest) == 1 else None

    def _has_unresolved_exact_call_lvalue(self, caller_function: str, primary_id: str, predicate: str) -> bool:
        """Detect an exact call-defined lvalue that could not be safely cut.

        This guard prevents coarse root-level evidence from selecting a sibling
        array/member write when an exact reaching definition exists but Stage C
        cannot prove that definition unique and straight-line.
        """
        function_id = str(self.indexes.functions_by_name.get(caller_function, {}).get("entity_id", ""))
        if not function_id:
            return False
        goal_line, _ = self._goal_anchor_position(primary_id)
        pred = normalize_predicate(predicate)
        effects = self.indexes.effects_by_caller_id.get(function_id, ())
        for fact in self.indexes.facts_by_function.get(function_id, ()):
            if str(fact.get("fact_type", "")) != "WRITE":
                continue
            target = normalize_predicate(str(fact.get("target", "")))
            if not target:
                continue
            _, occurs = substitute_expression(pred, target, "__stage_c_exact_lvalue__")
            if not occurs:
                continue
            fact_line = _as_int(fact.get("original_line"), _as_int(fact.get("line"), -1))
            if goal_line >= 0 and (fact_line < 0 or fact_line >= goal_line):
                continue
            value = normalize_predicate(str(fact.get("value", "")))
            for effect in effects:
                if _as_int(effect.get("original_line"), -2) != fact_line:
                    continue
                call = self.indexes.calls_by_id.get(str(effect.get("call_id", "")), {})
                call_text = normalize_predicate(str(call.get("normalized_text", "")))
                callee = str(effect.get("callee", ""))
                if (call_text and call_text in value) or (callee and re.search(rf"(?<![A-Za-z0-9_$]){re.escape(callee)}\s*\(", value)):
                    return True
        return False

    def _source_return_relation(self, summary: Mapping[str, Any], formal_names: Sequence[str]) -> Dict[str, Any]:
        if not summary.get("return_relation_available"): return {"complete": False}
        cases = [dict(x) for x in summary.get("return_cases", []) if x.get("expression")]
        if not cases: return {"complete": False}
        atoms: List[str] = []; fact_ids: List[str] = []
        function_id = str(summary.get("function_id", ""))
        function_facts = list(self.indexes.facts_by_function.get(function_id, ()))
        for case in cases:
            if str(case.get("confidence", "UNKNOWN")) not in {"EXACT", "HIGH"}: return {"complete": False}
            return_fact = self.indexes.facts_by_id.get(str(case.get("return_fact_id", "")), {})
            return_order = _source_order(return_fact)
            definition_facts = self._definition_facts(function_facts, return_order)
            # Source-return fallback may be consumed outside the concrete caller
            # context, so only unconditional local definitions are inlined here.
            # Branch-dependent definitions require a path-sensitive model and
            # remain fail-closed in this release.
            definitions = {
                name: str(fact.get("value", ""))
                for name, fact in definition_facts.items()
                if not fact.get("control_context")
            }
            expr, _ = expand_local_definitions(str(case.get("expression", "")), definitions)
            path, _ = expand_local_definitions(str(case.get("path_predicate", "1")), definitions)
            expr = normalize_predicate(expr)
            path = normalize_predicate(path) or "1"
            equality = normalize_predicate(f"(\\result)==({expr})")
            atoms.append(equality if path == "1" else normalize_predicate(f"({path})==>({equality})"))
            if case.get("return_fact_id"): fact_ids.append(str(case.get("return_fact_id")))
        predicate = atoms[0] if len(atoms) == 1 else normalize_predicate("&&".join(f"({x})" for x in atoms))
        roots = set(identifier_roots(predicate))
        allowed = set(formal_names) | set(self.indexes.globals_by_name) | set(self.indexes.types_by_name) | _STANDARD_C_TYPE_NAMES
        allowed |= {x for x in roots if x.isupper()}
        residual = sorted(roots - allowed)
        return {"complete": bool(predicate) and not residual, "predicate": predicate,
                "fact_ids": list(dict.fromkeys(fact_ids)), "residual_symbols": residual}

    def _interface_chain(self, effects: Sequence[Mapping[str, Any]], primary_effect_id: str = "") -> List[Dict[str, Any]]:
        ordered = sorted(effects, key=lambda x: (_as_int(x.get("original_line"), -1), str(x.get("call_effect_id", ""))))
        return [
            {
                "call_effect_id": str(effect.get("call_effect_id", "")),
                "call_id": str(effect.get("call_id", "")),
                "callee_function_id": str(effect.get("callee_id", "")),
                "callee": str(effect.get("callee", "")),
                "role": "PRIMARY_CUT" if str(effect.get("call_effect_id", "")) == primary_effect_id else "SUPPORTING_EFFECT",
                "original_line": effect.get("original_line"),
                "effect_status": effect.get("effect_status", ""),
                "eligible_for_certification": bool(effect.get("eligible_for_certification", False)),
            }
            for effect in ordered
        ]

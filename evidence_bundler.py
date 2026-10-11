"""Construct bounded, path-consistent, dependency-sliced evidence bundles.

Stage B.3 extends the former "nearest preceding facts" heuristic with a
conservative backward slice over source facts, exact contract clauses, structured return cases and instantiated call effects.
The slice is benchmark-independent: seeds come from the proof goal, definitions
come from the indexed C translation unit, and interprocedural dependencies come
from call-site instantiation.  A fixed size limit remains a safety guard, but a
bundle is rejected only when the *dependency closure* exceeds the limit, not
merely because a function contains many unrelated statements.
"""
from __future__ import annotations

from collections import defaultdict, deque
import re
from typing import Any, Dict, Iterable, List, Mapping, MutableMapping, Sequence, Set, Tuple

from expression_utils import expression_tokens, malformed_expression_reason, substitute_identifiers

_DATA_FACT_TYPES = {
    "WRITE", "UPDATE", "READ", "RETURN", "INTEGER_RANGE", "POINTER_NULLNESS",
    "ZERO_COMPARISON", "RELATIONAL_GUARD", "BOOLEAN_GUARD", "LOOP_BOUND",
}
_PATH_FACT_TYPES = {
    "INTEGER_RANGE", "POINTER_NULLNESS", "ZERO_COMPARISON", "RELATIONAL_GUARD", "BOOLEAN_GUARD",
}
_DEFINITION_FACT_TYPES = {"WRITE", "UPDATE"}
_STATEMENT_SLICE_FACT_TYPES = {"WRITE", "UPDATE", "READ", "RETURN"}
_FUNCTION_CONTRACT_TYPES = {"REQUIRES", "ENSURES", "ASSIGNS", "TERMINATES", "EXITS"}

_C_AND_ACSL_WORDS = {
    "auto", "break", "case", "char", "const", "continue", "default", "do", "double",
    "else", "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long",
    "register", "restrict", "return", "short", "signed", "sizeof", "static", "struct",
    "switch", "typedef", "union", "unsigned", "void", "volatile", "while", "_Bool",
    "assert", "check", "requires", "ensures", "assigns", "assumes", "behavior",
    "complete", "disjoint", "terminates", "exits", "loop", "invariant", "variant",
    "valid", "valid_read", "separated", "initialized", "dangling", "fresh", "old", "at",
    "from", "nothing", "null", "true", "false", "result", "base_addr", "block_length",
    "offset", "typeof", "type", "integer", "real", "boolean",
}




def _deferable_external_effect(effect: Mapping[str, Any]) -> bool:
    """Return whether one call effect is safe to defer for generation only.

    This deliberately admits only a direct declared-external call whose
    argument instantiation is exact and whose sole missing semantic component
    is the callee implementation/contract model.  Unknown external targets,
    indirect dispatch, malformed bindings and any additional control issue stay
    fail-closed.
    """
    issues = {str(x) for x in effect.get("control_model_issues", [])}
    return bool(
        str(effect.get("effect_status", "")) == "DECLARED_EXTERNAL_CONTRACT_ONLY"
        and issues
        and issues <= {"EXTERNAL_CONTRACT_ONLY"}
        and bool(effect.get("argument_instantiation_complete", False))
    )


class EvidenceBundler:
    def __init__(
        self,
        goal_links: Mapping[str, Any],
        program_index: Mapping[str, Any],
        forward_evidence: Mapping[str, Any],
        *,
        max_facts_per_goal: int = 48,
    ):
        self.links = list(goal_links.get("links", []))
        self.index = program_index
        self.evidence = forward_evidence
        self.max_facts_per_goal = max(1, int(max_facts_per_goal))
        self.facts = list(forward_evidence.get("facts", []))
        self.annotations = list(forward_evidence.get("annotations", []))
        self.summaries = list(forward_evidence.get("function_summaries", []))
        self.call_effects = list(forward_evidence.get("call_effects", []))
        self.calls = list(program_index.get("calls", []))
        self.loops = list(program_index.get("loops", []))
        self.functions = list(program_index.get("functions", []))
        self.statements = list(program_index.get("statements", []))
        self.globals = list(program_index.get("globals", []))
        self.complex_features = dict(program_index.get("unsupported_or_complex_features", {}))

        self.function_names = {
            str(item.get("name", item.get("function", ""))) for item in self.functions
            if item.get("name") or item.get("function")
        }
        self.global_names = {
            str(item.get("name", "")) for item in self.globals if item.get("name")
        }
        self.function_ranges = {
            str(item.get("name", item.get("function", ""))): (
                _as_int(item.get("original_line")), _as_int(item.get("original_end_line"))
            )
            for item in self.functions
        }
        self.function_by_name = {
            str(item.get("name", item.get("function", ""))): item for item in self.functions
        }

        self.facts_by_function: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
        self.facts_by_anchor: Dict[Tuple[str, str], List[Mapping[str, Any]]] = defaultdict(list)
        self.path_facts_by_guard_branch: Dict[Tuple[str, str], List[Mapping[str, Any]]] = defaultdict(list)
        for fact in self.facts:
            function = str(fact.get("function", ""))
            self.facts_by_function[function].append(fact)
            anchor = str(fact.get("source_anchor", "")) or f"line:{_as_int(fact.get('original_line')) or 0}"
            self.facts_by_anchor[(function, anchor)].append(fact)
            if fact.get("fact_type") in _PATH_FACT_TYPES:
                for context in fact.get("control_context", []):
                    self.path_facts_by_guard_branch[
                        (str(context.get("guard_id", "")), str(context.get("branch", "")))
                    ].append(fact)
        for items in self.facts_by_function.values():
            items.sort(key=lambda item: (_as_int(item.get("original_line")) or 0, str(item.get("entity_id", ""))))

        self.summary_by_function = {str(item.get("function", "")): item for item in self.summaries}
        self.summary_by_id = {str(item.get("summary_id", "")): item for item in self.summaries}
        self.call_by_id = {str(item.get("entity_id", "")): item for item in self.calls}
        self.call_effect_by_call = {str(item.get("call_id", "")): item for item in self.call_effects}
        self.call_effect_by_id = {str(item.get("call_effect_id", "")): item for item in self.call_effects}
        self.loop_by_id = {str(item.get("entity_id", "")): item for item in self.loops}
        self.annotation_by_id = {str(item.get("annotation_id", "")): item for item in self.annotations}

        self.annotations_by_function: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
        for annotation in self.annotations:
            self.annotations_by_function[str(annotation.get("function", ""))].append(annotation)

        self.calls_by_function: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
        self.calls_by_function_line: Dict[Tuple[str, int], List[Mapping[str, Any]]] = defaultdict(list)
        self.call_effects_by_function: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
        for call in self.calls:
            function = str(call.get("function", ""))
            line = _as_int(call.get("original_line")) or 0
            self.calls_by_function[function].append(call)
            self.calls_by_function_line[(function, line)].append(call)
            effect = self.call_effect_by_call.get(str(call.get("entity_id", "")))
            if effect:
                self.call_effects_by_function[function].append(effect)
        for items in self.calls_by_function.values():
            items.sort(key=lambda item: (_as_int(item.get("original_line")) or 0, int(item.get("ordinal_in_function", 0))))
        for items in self.call_effects_by_function.values():
            items.sort(key=lambda item: (_as_int(item.get("original_line")) or 0, str(item.get("call_effect_id", ""))))

        self.parameter_names: Dict[str, Set[str]] = {}
        for function, item in self.function_by_name.items():
            self.parameter_names[function] = {
                str(parameter.get("name", "")) for parameter in item.get("parameters", [])
                if parameter.get("name")
            }

        self.local_roots: Dict[str, Set[str]] = defaultdict(set)
        for fact in self.facts:
            function = str(fact.get("function", ""))
            if fact.get("fact_type") not in _DEFINITION_FACT_TYPES:
                continue
            region = fact.get("memory_region", {})
            roots = _dependency_roots(
                str(fact.get("target", "") or fact.get("expression", "")), self.function_names
            )
            if region.get("effect_scope") == "LOCAL" or region.get("base_scope") == "LOCAL_OR_UNKNOWN":
                self.local_roots[function].update(roots)

    def build(self) -> Dict[str, Any]:
        bundles = [self._bundle(link) for link in self.links if not link.get("smoke") and link.get("is_open")]
        structural = [bundle for bundle in bundles if bundle["bundle_structurally_complete"]]
        semantic = [bundle for bundle in bundles if bundle["bundle_semantically_eligible"]]
        generation = [bundle for bundle in bundles if bundle.get("bundle_generation_eligible", bundle.get("bundle_semantically_eligible", False))]
        deferred_external = [bundle for bundle in bundles if bundle.get("deferred_semantic_dependencies")]
        budget_exhausted = [bundle for bundle in bundles if bundle.get("slice_budget_exhausted")]
        unresolved = [bundle for bundle in bundles if bundle.get("unresolved_dependency_roots")]
        clause_failures = [
            bundle for bundle in bundles
            if bundle.get("goal_kind") == "CALL_PRECONDITION"
            and not bundle.get("call_precondition_clause_binding_complete")
        ]
        control_failures = [
            bundle for bundle in bundles if not bundle.get("transitive_control_model_complete", True)
        ]
        return {
            "bundles": bundles,
            "summary": {
                "num_open_goal_bundles": len(bundles),
                "num_structurally_complete_bundles": len(structural),
                "num_semantically_eligible_bundles": len(semantic),
                "num_generation_eligible_bundles": len(generation),
                "num_deferred_external_semantic_bundles": len(deferred_external),
                "num_budget_exhausted_bundles": len(budget_exhausted),
                "num_bundles_with_unresolved_local_dependencies": len(unresolved),
                "num_call_precondition_clause_binding_failures": len(clause_failures),
                "num_transitive_control_model_failures": len(control_failures),
                "structural_bundle_coverage": len(structural) / len(bundles) if bundles else 1.0,
                "semantic_bundle_coverage": len(semantic) / len(bundles) if bundles else 1.0,
                "generation_bundle_coverage": len(generation) / len(bundles) if bundles else 1.0,
                "num_complete_bundles": len(semantic),
                "bundle_coverage": len(semantic) / len(bundles) if bundles else 1.0,
                "bundle_structurally_complete": len(structural) == len(bundles),
                "bundle_semantically_eligible": len(semantic) == len(bundles),
                "bundle_generation_eligible": len(generation) == len(bundles),
                "bundle_eligible": len(semantic) == len(bundles),
                "selection_strategy": "GOAL_SEEDED_TRANSITIVE_DEPENDENCY_SLICE",
                "max_facts_per_goal": self.max_facts_per_goal,
            },
        }

    def _bundle(self, link: Mapping[str, Any]) -> Dict[str, Any]:
        function = str(link.get("function", ""))
        kind = str(link.get("goal_kind", "OTHER"))
        line = self._goal_program_line(link)
        primary_id = str(link.get("primary_entity_id", ""))
        summary = self.summary_by_function.get(function, {})
        target_context, context_source = self._target_control_context(primary_id, kind)
        path_conflicts = _path_conflicts(target_context)
        direct_path_facts = self._path_facts(target_context)
        selection_policy: List[str] = []
        call_clause_binding = (
            self._bind_call_precondition_clause(link, primary_id)
            if kind == "CALL_PRECONDITION" else self._empty_clause_binding()
        )

        selected_fact_map: Dict[str, Mapping[str, Any]] = {}
        selected_annotation_ids: Set[str] = set()
        selected_call_effect_map: Dict[str, Mapping[str, Any]] = {}
        selected_callee_summary_ids: Set[str] = set()
        dependency_roots: Set[str] = set()
        boundary_roots: Set[str] = set()
        unresolved_roots: Set[str] = set()
        join_contexts: List[List[Dict[str, Any]]] = []
        budget_exhausted = False
        slice_complete = True

        for fact in direct_path_facts:
            if fact.get("entity_id"):
                selected_fact_map[str(fact.get("entity_id"))] = fact
        if target_context:
            selection_policy.append("path-consistent branch predicates")

        if kind in {"ASSERTION", "RTE", "OTHER", "POSTCONDITION"}:
            sliced = self._dependency_slice(link, function, kind, line, target_context)
            selected_fact_map.update(sliced["facts"])
            selected_call_effect_map.update(sliced["call_effects"])
            selected_annotation_ids.update(sliced["annotation_ids"])
            selected_callee_summary_ids.update(sliced["callee_summary_ids"])
            dependency_roots.update(sliced["seed_roots"])
            boundary_roots.update(sliced["boundary_roots"])
            unresolved_roots.update(sliced["unresolved_roots"])
            join_contexts.extend(sliced["join_contexts"])
            budget_exhausted = bool(sliced["budget_exhausted"])
            slice_complete = bool(sliced["complete"])
            selection_policy.append("goal-seeded backward data/effect dependency slice")
            if sliced["selected_call_effects"]:
                selection_policy.append("relevant instantiated call effects, return cases and callee summaries")
        else:
            generic = self._non_dataflow_selection(
                link, function, kind, line, primary_id, target_context, summary,
                call_clause_binding=call_clause_binding,
            )
            selected_fact_map.update(generic["facts"])
            selected_annotation_ids.update(generic["annotation_ids"])
            selected_call_effect_map.update(generic["call_effects"])
            selected_callee_summary_ids.update(generic["callee_summary_ids"])
            selection_policy.extend(generic["selection_policy"])
            budget_exhausted = bool(generic["budget_exhausted"])
            slice_complete = not budget_exhausted

        for context in join_contexts:
            for fact in self._path_facts(context):
                if fact.get("entity_id"):
                    selected_fact_map[str(fact.get("entity_id"))] = fact

        selected_facts = sorted(
            selected_fact_map.values(),
            key=lambda item: (
                _as_int(item.get("original_line")) or 0,
                int(item.get("raw", {}).get("function_local_token_index", 0)),
                str(item.get("fact_type", "")),
                str(item.get("entity_id", "")),
            ),
        )
        selected_effects = sorted(
            selected_call_effect_map.values(),
            key=lambda item: (_as_int(item.get("original_line")) or 0, str(item.get("call_effect_id", ""))),
        )
        selected_return_cases: List[Dict[str, Any]] = []
        if kind in {"ASSERTION", "RTE", "OTHER", "POSTCONDITION"}:
            for effect in selected_effects:
                for case in effect.get("return_cases", []):
                    selected_return_cases.append({
                        "call_effect_id": effect.get("call_effect_id", ""),
                        "callee": effect.get("callee", ""),
                        **dict(case),
                    })

        total_items = (
            len(selected_facts) + len(selected_effects) + len(selected_return_cases)
            + len(selected_annotation_ids) + len(selected_callee_summary_ids)
        )
        if total_items > self.max_facts_per_goal:
            budget_exhausted = True
            slice_complete = False
            remaining = self.max_facts_per_goal
            selected_facts = selected_facts[:remaining]
            remaining -= len(selected_facts)
            selected_effects = selected_effects[:max(0, remaining)]
            remaining -= len(selected_effects)
            selected_return_cases = selected_return_cases[:max(0, remaining)]
            remaining -= len(selected_return_cases)
            selected_annotation_ids = set(sorted(selected_annotation_ids)[:max(0, remaining)])
            remaining -= len(selected_annotation_ids)
            selected_callee_summary_ids = set(sorted(selected_callee_summary_ids)[:max(0, remaining)])

        structural_complete = bool(primary_id and (summary or selected_facts or selected_effects or selected_annotation_ids))
        uncertain_context = [
            dict(item) for item in target_context
            if str(item.get("branch", "")) in {"SWITCH_BODY", "SHORT_CIRCUIT_UNKNOWN", "UNKNOWN"}
            or str(item.get("confidence", "")).upper() == "LOW"
        ]
        complex_control_features = self._complex_control_features(function)
        path_sensitive_kind = (
            kind in {"ASSERTION", "RTE", "CALL_PRECONDITION", "TERMINATION"}
            or kind.startswith("LOOP_")
        )
        path_complete = (
            bool(context_source) and not path_conflicts and not uncertain_context
            and not (path_sensitive_kind and complex_control_features)
        )
        if kind in {"ASSIGNS", "POSTCONDITION", "PRECONDITION"} and not target_context:
            path_complete = True
        contract_complete = (
            bool(call_clause_binding.get("complete"))
            if kind == "CALL_PRECONDITION"
            else self._contract_context_complete(kind, primary_id, link)
        )
        call_complete = self._call_effect_context_complete(kind, selected_effects, summary)
        if (
            kind == "CALL_PRECONDITION"
            and call_clause_binding.get("binding_source") == "STAGE_A_EXTERNAL_CONTRACT_PROPERTY_IDENTITY"
        ):
            # A Frama-C/libc model can introduce a requires clause that has no
            # source-level ACSL declaration in the translation unit.  In that
            # case there is no formal-name map to instantiate, but the concrete
            # source call and its positional actual arguments are still exact.
            # Stage B records an identity-complete, predicate-opaque proof
            # intrinsic instead of pretending an ACSL predicate was recovered.
            call_complete = self._external_proof_intrinsic_call_complete(primary_id, selected_effects)
        transitive_control_complete = True
        transitive_control_issues: List[str] = []
        if kind in {"ASSERTION", "RTE", "OTHER", "POSTCONDITION"}:
            for effect in selected_effects:
                if not effect.get("callee_control_model_complete", True):
                    transitive_control_complete = False
                    transitive_control_issues.append(
                        f"{effect.get('callee', '')}:" + ",".join(effect.get("control_model_issues", []))
                    )
        malformed_selected = [
            str(fact.get("entity_id", "")) for fact in selected_facts
            if fact.get("eligible_for_certification") is False
        ]
        for effect in selected_effects:
            if effect.get("eligible_for_certification") is not False:
                continue
            # A call-precondition demand needs exact argument/contract binding,
            # not a complete model of the callee implementation.
            if kind == "CALL_PRECONDITION" and effect.get("argument_instantiation_complete"):
                continue
            if effect.get("effect_status") in {"UNKNOWN_EXTERNAL", "UNKNOWN_INDIRECT"}:
                continue
            malformed_selected.append(str(effect.get("call_effect_id", "")))
        semantic_eligible = (
            structural_complete and path_complete and contract_complete and call_complete
            and transitive_control_complete and not path_conflicts and not malformed_selected
            and slice_complete and not budget_exhausted and not unresolved_roots
        )

        # A declared external function may be structurally and call-site exact
        # while its implementation semantics are intentionally unavailable.
        # Such a dependency must not make the *entire module* unusable for
        # downstream demand extraction.  It is instead carried as an explicit
        # deferred dependency.  Only the narrow, auditable
        # DECLARED_EXTERNAL_CONTRACT_ONLY case is admitted here; unknown
        # indirect calls, malformed facts, unresolved roots, path ambiguity,
        # or budget exhaustion remain fail-closed.
        deferred_semantic_dependencies: List[Dict[str, Any]] = []
        for effect in selected_effects:
            issues = {str(x) for x in effect.get("control_model_issues", [])}
            if _deferable_external_effect(effect):
                deferred_semantic_dependencies.append({
                    "kind": "EXTERNAL_CALL_SEMANTICS",
                    "call_effect_id": str(effect.get("call_effect_id", "")),
                    "call_id": str(effect.get("call_id", "")),
                    "callee": str(effect.get("callee", "")),
                    "effect_status": str(effect.get("effect_status", "")),
                    "control_model_issues": sorted(issues),
                    "formal_actual_map": dict(effect.get("formal_actual_map", {})),
                })
        external_only_gap = (
            bool(deferred_semantic_dependencies)
            and not transitive_control_complete
            and all(
                str(issue).endswith(":EXTERNAL_CONTRACT_ONLY")
                for issue in transitive_control_issues
            )
            and all(
                str(effect.get("effect_status", "")) in {
                    "DECLARED_EXTERNAL_CONTRACT_ONLY", "INTERNAL_INSTANTIATED"
                }
                or effect.get("eligible_for_certification") is not False
                for effect in selected_effects
            )
        )
        generation_eligible = (
            semantic_eligible
            or (
                structural_complete and path_complete and contract_complete and call_complete
                and external_only_gap and not path_conflicts
                and slice_complete and not budget_exhausted and not unresolved_roots
            )
        )

        instantiated_goal = str(call_clause_binding.get("instantiated_predicate", ""))
        return {
            "goal_id": link.get("goal_id", ""),
            "goal_kind": kind,
            "function": function,
            "primary_entity_id": primary_id,
            "function_summary_id": summary.get("summary_id", ""),
            "selected_callee_summary_ids": sorted(item for item in selected_callee_summary_ids if item),
            "control_context_source": context_source,
            "control_context": target_context,
            "path_predicates": [item.get("predicate", "") for item in target_context],
            "selected_path_fact_ids": [
                str(fact.get("entity_id", "")) for fact in direct_path_facts if fact.get("entity_id")
            ],
            "selected_fact_ids": [str(fact.get("entity_id", "")) for fact in selected_facts if fact.get("entity_id")],
            "selected_annotation_ids": sorted(item for item in selected_annotation_ids if item),
            "selected_call_effect_ids": [
                str(effect.get("call_effect_id", "")) for effect in selected_effects if effect.get("call_effect_id")
            ],
            "selected_instantiated_return_cases": selected_return_cases,
            "goal_contract_clause_id": call_clause_binding.get("annotation_id", ""),
            "goal_contract_clause_ordinal": call_clause_binding.get("clause_ordinal", 0),
            "goal_contract_clause_text": call_clause_binding.get("clause_text", ""),
            "goal_contract_clause_binding_source": call_clause_binding.get("binding_source", ""),
            "proof_intrinsic_property_id": call_clause_binding.get("proof_intrinsic_property_id", ""),
            "proof_intrinsic_projection_kind": call_clause_binding.get("proof_intrinsic_projection_kind", ""),
            "proof_intrinsic_actual_arguments": call_clause_binding.get("proof_intrinsic_actual_arguments", []),
            "proof_intrinsic_predicate_available": call_clause_binding.get("proof_intrinsic_predicate_available", True),
            "source_guard_expression": call_clause_binding.get("source_guard_expression", ""),
            "call_precondition_clause_binding_complete": (
                bool(call_clause_binding.get("complete")) if kind == "CALL_PRECONDITION" else True
            ),
            "call_precondition_clause_binding_issues": call_clause_binding.get("issues", []),
            "instantiated_goal_predicate": instantiated_goal,
            "dependency_seed_roots": sorted(dependency_roots),
            "boundary_dependency_roots": sorted(boundary_roots),
            "unresolved_dependency_roots": sorted(unresolved_roots),
            "join_control_contexts": join_contexts,
            "selection_policy": selection_policy,
            "path_conflicts": path_conflicts,
            "uncertain_control_context": uncertain_context,
            "complex_control_features": complex_control_features,
            "transitive_control_model_complete": transitive_control_complete,
            "transitive_control_model_issues": sorted(set(transitive_control_issues)),
            "ineligible_selected_fact_ids": malformed_selected,
            "truncated": budget_exhausted,
            "slice_budget_exhausted": budget_exhausted,
            "dependency_slice_complete": slice_complete and not unresolved_roots and not budget_exhausted,
            "bundle_complete": structural_complete,
            "bundle_structurally_complete": structural_complete,
            "path_context_complete": path_complete,
            "contract_binding_complete": contract_complete,
            "call_effect_instantiation_complete": call_complete,
            "bundle_semantically_eligible": semantic_eligible,
            "bundle_generation_eligible": generation_eligible,
            "deferred_semantic_dependencies": deferred_semantic_dependencies,
            "confidence": link.get("confidence", "UNKNOWN"),
            "note": (
                "Evidence is a bounded backward dependency slice over source facts, exact contract "
                "clauses, structured control contexts, instantiated return cases and call effects; "
                "final claims remain subject to WP certification and conservative alias handling."
            ),
        }

    def _goal_program_line(self, link: Mapping[str, Any]) -> int:
        function = str(link.get("function", ""))
        kind = str(link.get("goal_kind", ""))
        line = _as_int(link.get("original_line"))
        if kind == "POSTCONDITION" or str(link.get("property_text", "")).lstrip().startswith("ensures"):
            function_item = self.function_by_name.get(function, {})
            return _as_int(function_item.get("original_end_line")) or line or 10**9
        annotation = self.annotation_by_id.get(str(link.get("primary_entity_id", "")), {})
        annotation_line = _as_int(annotation.get("original_line"))
        # Prefer the source annotation when it is locally consistent with the
        # Stage A location.  Older Stage B reports mapped statement annotations
        # to the function header; the distance guard prevents that stale mapping
        # from corrupting a rebundling pass.
        if annotation_line is not None and (line is None or abs(annotation_line - line) <= 4):
            return annotation_line
        return line or annotation_line or 10**9

    def _dependency_slice(
        self,
        link: Mapping[str, Any],
        function: str,
        kind: str,
        line: int,
        target_context: Sequence[Mapping[str, Any]],
    ) -> Dict[str, Any]:
        property_text = _goal_expression(str(link.get("property_text", "")))
        seed_roots = _dependency_roots(property_text, self.function_names)
        if kind == "POSTCONDITION" and "\\result" in property_text:
            seed_roots.add("result")

        facts = [
            fact for fact in self.facts_by_function.get(function, [])
            if (_as_int(fact.get("original_line")) or 0) <= line
            and not _contexts_conflict(fact.get("control_context", []), target_context)
        ]
        effects = [
            effect for effect in self.call_effects_by_function.get(function, [])
            if (_as_int(effect.get("original_line")) or 0) <= line
            and not _contexts_conflict(effect.get("control_context", []), target_context)
        ]

        selected_facts: Dict[str, Mapping[str, Any]] = {}
        selected_effects: Dict[str, Mapping[str, Any]] = {}
        selected_annotations: Set[str] = set()
        selected_summaries: Set[str] = set()
        boundary_roots: Set[str] = set()
        unresolved_roots: Set[str] = set()
        join_contexts: List[List[Dict[str, Any]]] = []
        queue = deque((root, line, 10**12) for root in sorted(seed_roots))
        visited: Set[Tuple[str, int, int]] = set()
        budget_exhausted = False
        selected_call_effects = False

        if not seed_roots:
            return {
                "facts": selected_facts,
                "call_effects": selected_effects,
                "annotation_ids": selected_annotations,
                "callee_summary_ids": selected_summaries,
                "seed_roots": seed_roots,
                "boundary_roots": boundary_roots,
                "unresolved_roots": unresolved_roots,
                "join_contexts": join_contexts,
                "budget_exhausted": False,
                "complete": True,
                "selected_call_effects": False,
            }

        while queue and not budget_exhausted:
            root, before_line, before_order = queue.popleft()
            state = (root, before_line, before_order)
            if state in visited:
                continue
            visited.add(state)

            definitions = self._definition_frontier(
                root, before_line, before_order, target_context, facts, effects, kind=kind
            )
            if not definitions:
                if self._is_boundary_root(function, root):
                    boundary_roots.add(root)
                elif root in self.local_roots.get(function, set()):
                    unresolved_roots.add(root)
                else:
                    boundary_roots.add(root)
                continue

            for definition_line, definition_order, definition_kind, item in definitions:
                context = [dict(entry) for entry in item.get("control_context", [])]
                if context and _context_signature(context) != _context_signature(target_context):
                    if context not in join_contexts:
                        join_contexts.append(context)

                dependency_expressions: List[str] = []
                if definition_kind == "fact":
                    anchor = str(item.get("source_anchor", "")) or f"line:{definition_line}"
                    item_order = _fact_order(item)
                    statement_facts = self.facts_by_anchor.get((function, anchor), [item])
                    # A single physical line may contain several assignments.
                    # When the dependency is an aggregate base (for example
                    # ``v`` in ``v.x``/``v.y`` or ``a`` in ``a[i]``), retain
                    # every write to that same base at the selected source
                    # anchor, and the READ facts belonging to those writes.
                    # This is conservative and field-safe without depending on
                    # benchmark-specific struct layouts.
                    relevant_orders: Set[int] = {item_order} if item_order else set()
                    for sibling in statement_facts:
                        if sibling.get("fact_type") not in _DEFINITION_FACT_TYPES:
                            continue
                        sibling_roots = _dependency_roots(
                            str(sibling.get("target", "") or sibling.get("expression", "")),
                            self.function_names,
                        )
                        if root in sibling_roots:
                            sibling_order = _fact_order(sibling)
                            if sibling_order:
                                relevant_orders.add(sibling_order)
                    for fact in statement_facts:
                        if fact.get("fact_type") not in _STATEMENT_SLICE_FACT_TYPES:
                            continue
                        if _contexts_conflict(fact.get("control_context", []), target_context):
                            continue
                        fact_order = _fact_order(fact)
                        if relevant_orders and fact_order and fact_order not in relevant_orders:
                            continue
                        if not relevant_orders and fact.get("fact_type") in _DEFINITION_FACT_TYPES:
                            fact_roots = _dependency_roots(
                                str(fact.get("target", "") or fact.get("expression", "")),
                                self.function_names,
                            )
                            if root not in fact_roots:
                                continue
                        fact_id = str(fact.get("entity_id", ""))
                        if fact_id:
                            selected_facts[fact_id] = fact
                        if fact.get("fact_type") == "READ":
                            dependency_expressions.append(str(fact.get("target", "") or fact.get("expression", "")))
                        elif fact.get("fact_type") in {"WRITE", "UPDATE"}:
                            dependency_expressions.append(str(fact.get("value", "")))
                        elif fact.get("fact_type") == "RETURN":
                            dependency_expressions.append(str(fact.get("expression", "") or fact.get("value", "")))

                    fact_text = str(item.get("value", "") or item.get("expression", ""))
                    for call in self.calls_by_function_line.get((function, definition_line), []):
                        callee_text = str(call.get("callee_expression", "") or call.get("callee", ""))
                        if callee_text and callee_text not in fact_text:
                            continue
                        effect = self.call_effect_by_call.get(str(call.get("entity_id", "")))
                        if not effect:
                            continue
                        self._include_call_context(
                            call, effect, selected_effects, selected_annotations,
                            selected_summaries, dependency_expressions,
                            include_call_arguments=True,
                        )
                        selected_call_effects = True
                else:
                    effect = item
                    call = self.call_by_id.get(str(effect.get("call_id", "")), {})
                    self._include_call_context(
                        call, effect, selected_effects, selected_annotations,
                        selected_summaries, dependency_expressions,
                        include_call_arguments=False,
                    )
                    selected_call_effects = True
                    effect_order = _effect_order(effect)
                    for fact in facts:
                        if (_as_int(fact.get("original_line")) or 0) != definition_line:
                            continue
                        if fact.get("fact_type") not in _STATEMENT_SLICE_FACT_TYPES:
                            continue
                        fact_order = _fact_order(fact)
                        if effect_order and fact_order and fact_order >= effect_order:
                            continue
                        fact_id = str(fact.get("entity_id", ""))
                        if fact_id:
                            selected_facts[fact_id] = fact
                        if fact.get("fact_type") == "READ":
                            dependency_expressions.append(str(fact.get("target", "") or fact.get("expression", "")))
                        elif fact.get("fact_type") in {"WRITE", "UPDATE"}:
                            dependency_expressions.append(str(fact.get("value", "")))

                dependency_roots: Set[str] = set()
                for expression in dependency_expressions:
                    dependency_roots.update(_dependency_roots(expression, self.function_names))
                for dependency in sorted(dependency_roots):
                    queue.append((dependency, definition_line, max(0, definition_order - 1)))

            current_size = (
                len(selected_facts) + len(selected_effects)
                + len(selected_annotations) + len(selected_summaries)
            )
            if current_size > self.max_facts_per_goal:
                budget_exhausted = True

        return {
            "facts": selected_facts,
            "call_effects": selected_effects,
            "annotation_ids": selected_annotations,
            "callee_summary_ids": selected_summaries,
            "seed_roots": seed_roots,
            "boundary_roots": boundary_roots,
            "unresolved_roots": unresolved_roots,
            "join_contexts": join_contexts,
            "budget_exhausted": budget_exhausted,
            "complete": not budget_exhausted and not unresolved_roots,
            "selected_call_effects": selected_call_effects,
        }

    def _definition_frontier(
        self,
        root: str,
        before_line: int,
        before_order: int,
        target_context: Sequence[Mapping[str, Any]],
        facts: Sequence[Mapping[str, Any]],
        effects: Sequence[Mapping[str, Any]],
        *,
        kind: str,
    ) -> List[Tuple[int, int, str, Mapping[str, Any]]]:
        candidates: List[Tuple[int, int, str, Mapping[str, Any]]] = []
        if root == "result" and kind == "POSTCONDITION":
            for fact in facts:
                if fact.get("fact_type") != "RETURN":
                    continue
                position = (_as_int(fact.get("original_line")) or 0, _fact_order(fact))
                if _position_leq(position, (before_line, before_order)):
                    candidates.append((position[0], position[1], "fact", fact))
            return sorted(candidates, key=lambda item: (item[0], item[1], str(item[3].get("entity_id", ""))))

        for fact in facts:
            if fact.get("fact_type") not in _DEFINITION_FACT_TYPES:
                continue
            position = (_as_int(fact.get("original_line")) or 0, _fact_order(fact))
            if not _position_leq(position, (before_line, before_order)):
                continue
            roots = _dependency_roots(
                str(fact.get("target", "") or fact.get("expression", "")), self.function_names
            )
            if root in roots:
                candidates.append((position[0], position[1], "fact", fact))
        for effect in effects:
            effect_order = _effect_order(effect)
            if not effect_order:
                call = self.call_by_id.get(str(effect.get("call_id", "")), {})
                try:
                    effect_order = int(call.get("raw", {}).get("start_token", 0) or 0)
                except (TypeError, ValueError):
                    effect_order = 0
            position = (_as_int(effect.get("original_line")) or 0, effect_order)
            if not _position_leq(position, (before_line, before_order)):
                continue
            roots: Set[str] = set()
            for expression in effect.get("write_expressions", []):
                roots.update(_dependency_roots(str(expression), self.function_names))
            if root in roots:
                candidates.append((position[0], position[1], "effect", effect))
        if not candidates:
            return []

        target_signature = _context_map(target_context)
        exact_path: List[Tuple[int, int, str, Mapping[str, Any]]] = []
        join_candidates: Dict[
            Tuple[Tuple[str, str], ...], Tuple[int, int, str, Mapping[str, Any]]
        ] = {}
        unconditional: Tuple[int, int, str, Mapping[str, Any]] | None = None
        for candidate in candidates:
            context = candidate[3].get("control_context", [])
            if _contexts_conflict(context, target_context):
                continue
            signature = _context_signature(context)
            extra = {guard: branch for guard, branch in signature if guard not in target_signature}
            if not extra:
                exact_path.append(candidate)
            else:
                previous = join_candidates.get(signature)
                if previous is None or (candidate[0], candidate[1]) > (previous[0], previous[1]):
                    join_candidates[signature] = candidate
            if not signature and (
                unconditional is None
                or (candidate[0], candidate[1]) > (unconditional[0], unconditional[1])
            ):
                unconditional = candidate

        if target_signature:
            if exact_path:
                latest = max((item[0], item[1]) for item in exact_path)
                return [item for item in exact_path if (item[0], item[1]) == latest]
            return []

        result = list(join_candidates.values())
        if unconditional is not None:
            result.append(unconditional)
        if result:
            baseline = (unconditional[0], unconditional[1]) if unconditional is not None else (-1, -1)
            result = [item for item in result if (item[0], item[1]) >= baseline]
            return sorted(result, key=lambda item: (item[0], item[1], item[2], str(item[3].get("entity_id", ""))))

        latest = max((item[0], item[1]) for item in candidates)
        return [item for item in candidates if (item[0], item[1]) == latest]

    def _include_call_context(
        self,
        call: Mapping[str, Any],
        effect: Mapping[str, Any],
        selected_effects: MutableMapping[str, Mapping[str, Any]],
        selected_annotations: Set[str],
        selected_summaries: Set[str],
        dependency_expressions: List[str],
        *,
        include_call_arguments: bool,
    ) -> None:
        effect_id = str(effect.get("call_effect_id", ""))
        if effect_id:
            selected_effects[effect_id] = effect
        callee = str(effect.get("callee", "") or call.get("callee", ""))
        callee_summary = self.summary_by_function.get(callee, {})
        if callee_summary.get("summary_id"):
            selected_summaries.add(str(callee_summary.get("summary_id")))
        for annotation in self.annotations_by_function.get(callee, []):
            if annotation.get("clause_type") in _FUNCTION_CONTRACT_TYPES and annotation.get("annotation_id"):
                selected_annotations.add(str(annotation.get("annotation_id")))
        dependency_expressions.extend(str(item) for item in effect.get("read_expressions", []))
        if include_call_arguments:
            # A call used as an rvalue depends on its actual arguments even when
            # the effect summary contains no memory reads (e.g. scalar helpers).
            dependency_expressions.extend(str(item) for item in call.get("arguments", []))

    def _non_dataflow_selection(
        self,
        link: Mapping[str, Any],
        function: str,
        kind: str,
        line: int,
        primary_id: str,
        target_context: Sequence[Mapping[str, Any]],
        summary: Mapping[str, Any],
        *,
        call_clause_binding: Mapping[str, Any],
    ) -> Dict[str, Any]:
        candidates: List[Tuple[int, Mapping[str, Any]]] = []
        annotation_ids: Set[str] = set()
        call_effects: Dict[str, Mapping[str, Any]] = {}
        callee_summaries: Set[str] = set()
        policy: List[str] = []
        function_facts = self.facts_by_function.get(function, [])

        if kind == "CALL_PRECONDITION":
            call = self.call_by_id.get(primary_id, {})
            effect = self.call_effect_by_call.get(primary_id, {})
            callee = str(call.get("callee", ""))
            exact_annotation_id = str(call_clause_binding.get("annotation_id", ""))
            if exact_annotation_id:
                annotation_ids.add(exact_annotation_id)
            if effect and effect.get("call_effect_id"):
                call_effects[str(effect.get("call_effect_id"))] = effect
                callee_summary = self.summary_by_function.get(callee, {})
                if callee_summary.get("summary_id"):
                    callee_summaries.add(str(callee_summary.get("summary_id")))
            for fact in function_facts:
                fact_line = _as_int(fact.get("original_line"))
                if fact_line is None or abs(fact_line - line) > 6:
                    continue
                if fact.get("fact_type") in _DATA_FACT_TYPES and not _contexts_conflict(
                    fact.get("control_context", []), target_context
                ):
                    candidates.append((abs(fact_line - line) + 2, fact))
            policy.extend([
                "instantiated call effect",
                "exact source-ordered callee requires clause and path-compatible call neighborhood",
            ])
        elif kind in {"ASSIGNS", "LOOP_ASSIGNS"}:
            for fact in function_facts:
                if fact.get("fact_type") in {"WRITE", "UPDATE"}:
                    effect_scope = fact.get("memory_region", {}).get("effect_scope")
                    candidates.append((0 if effect_scope != "LOCAL" else 30, fact))
            for effect in self._selected_call_effects(kind, primary_id, summary):
                if effect.get("call_effect_id"):
                    call_effects[str(effect.get("call_effect_id"))] = effect
                callee_summary = self.summary_by_function.get(str(effect.get("callee", "")), {})
                if callee_summary.get("summary_id"):
                    callee_summaries.add(str(callee_summary.get("summary_id")))
            policy.append("direct function write effects and instantiated call effects")
        elif kind == "TERMINATION" or kind.startswith("LOOP_"):
            linked_loop_ids = set(link.get("entity_ids", []))
            for fact in function_facts:
                if fact.get("fact_type") == "LOOP_BOUND":
                    provenance = set(fact.get("provenance", []))
                    candidates.append((0 if linked_loop_ids & provenance else 5, fact))
                elif fact.get("fact_type") in {"UPDATE", "INTEGER_RANGE", "GUARD"} and not _contexts_conflict(
                    fact.get("control_context", []), target_context
                ):
                    candidates.append((8, fact))
            policy.append("loop bounds, updates and control context")
        else:
            for fact in function_facts:
                if fact.get("fact_type") in {"RETURN", "WRITE", "READ", "GUARD"}:
                    candidates.append((10, fact))
            policy.append("function summary neighborhood")

        unique: Dict[str, Tuple[int, Mapping[str, Any]]] = {}
        for priority, fact in candidates:
            fact_id = str(fact.get("entity_id", ""))
            if not fact_id:
                continue
            previous = unique.get(fact_id)
            if previous is None or priority < previous[0]:
                unique[fact_id] = (priority, fact)
        ordered = sorted(
            unique.values(),
            key=lambda item: (
                item[0],
                abs((_as_int(item[1].get("original_line")) or line) - line),
                str(item[1].get("entity_id", "")),
            ),
        )
        total = len(ordered) + len(annotation_ids) + len(call_effects) + len(callee_summaries)
        exhausted = total > self.max_facts_per_goal
        selected = ordered[: self.max_facts_per_goal]
        return {
            "facts": {str(fact.get("entity_id")): fact for _, fact in selected if fact.get("entity_id")},
            "annotation_ids": annotation_ids,
            "call_effects": call_effects,
            "callee_summary_ids": callee_summaries,
            "selection_policy": policy,
            "budget_exhausted": exhausted,
        }

    def _empty_clause_binding(self) -> Dict[str, Any]:
        return {
            "complete": True, "annotation_id": "", "clause_ordinal": 0,
            "clause_text": "", "instantiated_predicate": "",
            "binding_source": "NOT_APPLICABLE", "issues": [],
        }

    def _bind_call_precondition_clause(
        self, link: Mapping[str, Any], primary_id: str
    ) -> Dict[str, Any]:
        call = self.call_by_id.get(primary_id, {})
        effect = self.call_effect_by_call.get(primary_id, {})
        callee = str(call.get("callee", ""))
        issues: List[str] = []
        requires = sorted(
            [
                item for item in self.annotations_by_function.get(callee, [])
                if item.get("clause_type") == "REQUIRES"
                and item.get("host_kind") in {"FUNCTION_CONTRACT", "FUNCTION_DECLARATION_CONTRACT"}
            ],
            key=lambda item: (
                int(item.get("clause_ordinal") or 0),
                int(item.get("source_order") or item.get("raw", {}).get("start_offset") or 0),
                str(item.get("annotation_id", "")),
            ),
        )
        if not call:
            issues.append("CALL_SITE_NOT_FOUND")
        if not callee:
            issues.append("CALLEE_NOT_RESOLVED")

        goal_id = str(link.get("goal_id", ""))
        property_id = str(link.get("property_id", ""))
        assertion_guard = bool(
            str(call.get("macro_semantic_role", "")) == "ASSERTION_GUARD"
            or str(call.get("call_kind", "")) == "MACRO_ASSERTION_GUARD"
            or str(effect.get("semantic_role", "")) == "ASSERTION_GUARD"
            or str(effect.get("effect_status", "")) == "ASSERTION_GUARD"
        )
        proof_identity = property_id or goal_id
        if call and assertion_guard and proof_identity and not requires:
            arguments = [str(item) for item in call.get("arguments", [])]
            source_guard = arguments[0] if arguments else ""
            if source_guard:
                return {
                    "complete": True,
                    "annotation_id": "",
                    "clause_ordinal": 0,
                    "clause_text": proof_identity,
                    # The primitive contract is introduced by preprocessing and
                    # is absent from the source ACSL.  The source assertion guard
                    # is nevertheless a sound caller-side sufficient condition:
                    # establishing it makes the failing assertion branch (and
                    # hence the intrinsic call-precondition obligation)
                    # unreachable.  Keep the exact Stage A property identity in
                    # separate provenance fields.
                    "instantiated_predicate": source_guard,
                    "binding_source": "STAGE_A_PROOF_INTRINSIC_PROPERTY_IDENTITY",
                    "proof_intrinsic_property_id": proof_identity,
                    "proof_intrinsic_projection_kind": "ASSERTION_GUARD_UNREACHABILITY_SUFFICIENT_CONDITION",
                    "source_guard_expression": source_guard,
                    "macro_replacement": str(call.get("macro_replacement", "")),
                    "issues": [],
                }

        # Frama-C may attach a named requires clause to a declaration supplied by
        # its libc/builtin model even though that declaration/ACSL contract is
        # absent from the user translation unit.  When the Stage-A property
        # identity names exactly the callee at this already-exact call site, bind
        # the *contract identity* without inventing the missing predicate text.
        # Positional actuals are preserved so later stages can either recover a
        # model predicate from a trusted source or fail closed.
        external_kind = str(call.get("call_kind", "")) in {
            "DIRECT_EXTERNAL", "DIRECT_DECLARED_EXTERNAL"
        }
        property_names_callee_requires = bool(
            callee and property_id and property_id.startswith(f"{callee}_requires_")
        )
        goal_names_callee_requires = bool(
            callee and goal_id and f"_call_{callee}_requires_" in goal_id
        )
        positional_actuals = [str(item).strip() for item in call.get("arguments", [])]
        positional_actuals_complete = bool(positional_actuals) and all(
            item and not malformed_expression_reason(item) for item in positional_actuals
        )
        if (
            call and external_kind and not requires and proof_identity
            and property_names_callee_requires and goal_names_callee_requires
            and positional_actuals_complete
        ):
            return {
                "complete": True,
                "annotation_id": "",
                "clause_ordinal": 0,
                "clause_text": proof_identity,
                "instantiated_predicate": "",
                "binding_source": "STAGE_A_EXTERNAL_CONTRACT_PROPERTY_IDENTITY",
                "proof_intrinsic_property_id": proof_identity,
                "proof_intrinsic_projection_kind": "OPAQUE_EXTERNAL_REQUIRES_IDENTITY_WITH_POSITIONAL_ACTUALS",
                "proof_intrinsic_actual_arguments": positional_actuals,
                "proof_intrinsic_predicate_available": False,
                "issues": [],
            }

        if not requires:
            issues.append("NO_BOUND_REQUIRES_CLAUSES")

        match = re.search(r"_requires(?:_(\d+))?$", goal_id)
        ordinal = int(match.group(1)) if match and match.group(1) else (1 if match else 0)
        binding_source = "GOAL_ID_REQUIRES_SUFFIX" if ordinal else ""

        property_text = str(link.get("property_text", "")).strip()
        exact_by_text = [
            item for item in requires
            if property_text and _normalized_clause(item.get("text", "")) == _normalized_clause(property_text)
        ]
        chosen: Mapping[str, Any] = {}
        if len(exact_by_text) == 1:
            chosen = exact_by_text[0]
            binding_source = "STAGE_A_PROPERTY_TEXT"
            text_ordinal = int(chosen.get("clause_ordinal") or 0)
            if ordinal and text_ordinal and ordinal != text_ordinal:
                issues.append("GOAL_ID_AND_PROPERTY_TEXT_DISAGREE")
        elif len(exact_by_text) > 1:
            issues.append("PROPERTY_TEXT_CLAUSE_AMBIGUOUS")
        elif ordinal:
            exact_by_ordinal = [item for item in requires if int(item.get("clause_ordinal") or 0) == ordinal]
            if len(exact_by_ordinal) == 1:
                chosen = exact_by_ordinal[0]
            elif not exact_by_ordinal:
                issues.append("REQUIRES_ORDINAL_OUT_OF_RANGE")
            else:
                issues.append("REQUIRES_ORDINAL_AMBIGUOUS")
        elif len(requires) == 1:
            chosen = requires[0]
            ordinal = int(chosen.get("clause_ordinal") or 1)
            binding_source = "UNIQUE_REQUIRES_CLAUSE"
        else:
            issues.append("REQUIRES_CLAUSE_IDENTITY_UNAVAILABLE")

        mapping = effect.get("formal_actual_map", {}) if effect else {}
        clause_text = str(chosen.get("text", ""))
        instantiated = ""
        if chosen:
            if not effect or not effect.get("argument_instantiation_complete", effect.get("instantiation_complete")):
                issues.append("FORMAL_ACTUAL_INSTANTIATION_INCOMPLETE")
            else:
                instantiated, _ = substitute_identifiers(clause_text, mapping)
                if not instantiated:
                    issues.append("INSTANTIATED_PREDICATE_EMPTY")
        complete = bool(chosen and instantiated and not issues)
        return {
            "complete": complete,
            "annotation_id": chosen.get("annotation_id", "") if chosen else "",
            "clause_ordinal": int(chosen.get("clause_ordinal") or ordinal or 0) if chosen else ordinal,
            "clause_text": clause_text,
            "instantiated_predicate": instantiated,
            "binding_source": binding_source,
            "issues": sorted(set(issues)),
        }

    def _is_boundary_root(self, function: str, root: str) -> bool:
        return (
            root in self.parameter_names.get(function, set())
            or root in self.global_names
            or root in self.function_names
            or root.isupper()
            or root.startswith("__builtin_")
        )

    def _complex_control_features(self, function: str) -> List[Dict[str, Any]]:
        """Return unsupported path-sensitive features affecting a function."""
        start, end = self.function_ranges.get(function, (None, None))
        result: List[Dict[str, Any]] = []
        seen: Set[Tuple[str, str, int]] = set()
        local_control_complete = bool(
            self.summary_by_function.get(function, {}).get("local_control_model_complete", False)
        )
        for category in ("GOTO", "NONLOCAL_JUMP", "SWITCH"):
            if category == "SWITCH" and local_control_complete:
                continue
            for entry in self.complex_features.get(category, []):
                entry_function = str(entry.get("function", ""))
                line = _as_int(entry.get("original_line") or entry.get("line"))
                applies = (
                    bool(entry_function and entry_function == function)
                    or bool(start is not None and end is not None and line is not None and start <= line <= end)
                )
                if not applies:
                    continue
                key = (category, str(entry.get("entity_id", "")), line or 0)
                if key not in seen:
                    result.append({"category": category, **dict(entry)})
                    seen.add(key)
        return result

    def _target_control_context(self, primary_id: str, kind: str) -> Tuple[List[Dict[str, Any]], str]:
        annotation = self.annotation_by_id.get(primary_id)
        if annotation is not None:
            return [dict(item) for item in annotation.get("control_context", [])], "ANNOTATION"
        call_effect = self.call_effect_by_call.get(primary_id)
        if call_effect is not None:
            return [dict(item) for item in call_effect.get("control_context", [])], "CALL_SITE"
        loop = self.loop_by_id.get(primary_id)
        if loop is not None:
            condition = str(loop.get("condition", ""))
            return ([{
                "guard_id": "",
                "control_type": str(loop.get("loop_type", "")).upper(),
                "branch": "LOOP_BODY",
                "predicate": condition,
                "condition": condition,
                "confidence": "HIGH",
            }] if condition else []), "LOOP"
        if primary_id:
            return [], "FUNCTION_OR_ENTITY"
        return [], ""

    def _path_facts(self, context: Sequence[Mapping[str, Any]]) -> List[Mapping[str, Any]]:
        result: Dict[str, Mapping[str, Any]] = {}
        for item in context:
            guard_id, branch = str(item.get("guard_id", "")), str(item.get("branch", ""))
            if not guard_id:
                continue
            for fact in self.path_facts_by_guard_branch.get((guard_id, branch), []):
                if fact.get("eligible_for_certification") is not False:
                    result[str(fact.get("entity_id", ""))] = fact
        return list(result.values())

    def _selected_call_effects(self, kind: str, primary_id: str, summary: Mapping[str, Any]) -> List[Mapping[str, Any]]:
        if kind == "CALL_PRECONDITION":
            item = self.call_effect_by_call.get(primary_id)
            return [item] if item else []
        if kind in {"ASSIGNS", "LOOP_ASSIGNS"}:
            function_id = str(summary.get("function_id", ""))
            return [item for item in self.call_effects if item.get("caller_id") == function_id]
        return []

    def _contract_context_complete(self, kind: str, primary_id: str, link: Mapping[str, Any]) -> bool:
        if kind != "CALL_PRECONDITION":
            return bool(self.evidence.get("quality", {}).get("contract_binding_complete", True))
        call = self.call_by_id.get(primary_id, {})
        callee = str(call.get("callee", ""))
        requires = [
            item for item in self.annotations_by_function.get(callee, [])
            if item.get("clause_type") == "REQUIRES"
            and item.get("host_kind") in {"FUNCTION_CONTRACT", "FUNCTION_DECLARATION_CONTRACT"}
        ]
        return bool(requires) and all(item.get("function_id") for item in requires)

    def _external_proof_intrinsic_call_complete(
        self, primary_id: str, call_effects: Sequence[Mapping[str, Any]]
    ) -> bool:
        """Validate the concrete call side of an opaque external requires goal.

        No source declaration means Stage B cannot construct a formal/actual map.
        Completeness here therefore means: one exact call site exists, every
        positional actual is syntactically well formed, and the selected effect
        is the effect record for that same call.  This is intentionally weaker
        than claiming the external implementation/effects are modeled.
        """
        call = self.call_by_id.get(primary_id, {})
        if not call or str(call.get("call_kind", "")) not in {
            "DIRECT_EXTERNAL", "DIRECT_DECLARED_EXTERNAL"
        }:
            return False
        arguments = [str(item).strip() for item in call.get("arguments", [])]
        if not arguments or any(not item or malformed_expression_reason(item) for item in arguments):
            return False
        if not call_effects:
            return False
        return all(str(item.get("call_id", "")) == primary_id for item in call_effects)

    def _call_effect_context_complete(
        self,
        kind: str,
        call_effects: Sequence[Mapping[str, Any]],
        summary: Mapping[str, Any],
    ) -> bool:
        if kind == "CALL_PRECONDITION":
            return bool(call_effects) and all(
                item.get("argument_instantiation_complete", item.get("instantiation_complete"))
                for item in call_effects
            )
        if kind in {"ASSIGNS", "LOOP_ASSIGNS"}:
            return all(
                item.get("effect_status") in {"INTERNAL_INSTANTIATED", "DECLARED_EXTERNAL_CONTRACT_ONLY"}
                for item in call_effects
            ) and not bool(summary.get("unknown_call_effect"))
        return all(
            item.get("effect_status") not in {"INTERNAL_INCOMPLETE"}
            and item.get("argument_instantiation_complete", item.get("instantiation_complete", True))
            for item in call_effects
        )


def _normalized_clause(value: Any) -> str:
    return "".join(str(value or "").strip().rstrip(";").split())


def _goal_expression(property_text: str) -> str:
    value = property_text.strip()
    lowered = value.lower()
    if ":" in value and (lowered.startswith("assert ") or lowered.startswith("check ")):
        return value.split(":", 1)[1].strip()
    for prefix in ("assert ", "check ", "ensures ", "requires "):
        if lowered.startswith(prefix):
            return value[len(prefix):].strip()
    return value


def _dependency_roots(expression: str, function_names: Set[str]) -> Set[str]:
    tokens = expression_tokens(expression)
    result: Set[str] = set()
    for index, token in enumerate(tokens):
        if token.kind != "IDENT":
            continue
        name = token.value
        previous = tokens[index - 1].value if index > 0 else ""
        previous_previous = tokens[index - 2].value if index > 1 else ""
        next_value = tokens[index + 1].value if index + 1 < len(tokens) else ""
        is_member = previous == "->" or (previous == "." and not previous_previous.endswith("."))
        escaped_logic = previous == "\\"
        if is_member or escaped_logic:
            continue
        if name in _C_AND_ACSL_WORDS or name.startswith("target_"):
            continue
        if name in function_names or next_value == "(" and name in function_names:
            continue
        result.add(name)
    return result


def _context_map(context: Sequence[Mapping[str, Any]]) -> Dict[str, str]:
    return {
        str(item.get("guard_id", "")): str(item.get("branch", ""))
        for item in context if item.get("guard_id")
    }


def _context_signature(context: Sequence[Mapping[str, Any]]) -> Tuple[Tuple[str, str], ...]:
    return tuple(sorted(_context_map(context).items()))


def _contexts_conflict(
    first: Sequence[Mapping[str, Any]],
    second: Sequence[Mapping[str, Any]],
) -> bool:
    left, right = _context_map(first), _context_map(second)
    return any(guard in right and right[guard] != branch for guard, branch in left.items())


def _path_conflicts(context: Sequence[Mapping[str, Any]]) -> List[Dict[str, str]]:
    branches: Dict[str, str] = {}
    conflicts: List[Dict[str, str]] = []
    for item in context:
        guard_id, branch = str(item.get("guard_id", "")), str(item.get("branch", ""))
        if not guard_id:
            continue
        previous = branches.get(guard_id)
        if previous and previous != branch:
            conflicts.append({"guard_id": guard_id, "first_branch": previous, "second_branch": branch})
        branches[guard_id] = branch
    return conflicts



def _fact_order(fact: Mapping[str, Any]) -> int:
    try:
        return int(fact.get("source_order") or fact.get("raw", {}).get("token_index") or 0)
    except (TypeError, ValueError):
        return 0


def _effect_order(effect: Mapping[str, Any]) -> int:
    try:
        return int(effect.get("source_order") or 0)
    except (TypeError, ValueError):
        return 0


def _position_leq(left: Tuple[int, int], right: Tuple[int, int]) -> bool:
    return left[0] < right[0] or (left[0] == right[0] and left[1] <= right[1])

def _as_int(value: Any) -> int | None:
    try:
        result = int(value)
        return result if result > 0 else None
    except (TypeError, ValueError):
        return None

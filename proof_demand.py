"""Goal selection and typed proof-demand extraction for Stage C."""
from __future__ import annotations

from collections import Counter
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

from demand_clustering import build_families
from interface_localizer import InterfaceLocalizer, StageBIndexes
from predicate_ir import (
    canonical_shape,
    classify_atom,
    identifier_roots,
    normalize_predicate,
    predicate_atoms,
    stable_hash,
    strip_clause_prefix,
)
from stage_c_schema import Confidence, DemandClass, InterfaceSlot, StageCMode
import stage_c_settings


_CONFIDENCE_RANK = {"EXACT": 5, "HIGH": 4, "MEDIUM": 3, "LOW": 2, "UNKNOWN": 1}


class ProofDemandExtractor:
    def __init__(
        self,
        baseline_stage_a: Mapping[str, Any],
        baseline_stage_b: Mapping[str, Any],
        *,
        candidate_stage_a: Optional[Mapping[str, Any]] = None,
        candidate_stage_b: Optional[Mapping[str, Any]] = None,
        diff_report: Optional[Mapping[str, Any]] = None,
        mode: str = StageCMode.ORIGINAL_ONLY.value,
    ):
        self.baseline_a = baseline_stage_a
        self.baseline_b = baseline_stage_b
        self.candidate_a = candidate_stage_a or {}
        self.candidate_b = candidate_stage_b or {}
        self.diff = diff_report or {}
        self.mode = mode
        self.baseline_indexes = StageBIndexes.build(self.baseline_b)
        self.candidate_indexes = StageBIndexes.build(self.candidate_b) if self.candidate_b else None
        self.baseline_localizer = InterfaceLocalizer(self.baseline_indexes)
        self.candidate_localizer = InterfaceLocalizer(self.candidate_indexes) if self.candidate_indexes else None
        self.baseline_goals = {str(x.get("goal_id", "")): x for x in self.baseline_a.get("goals", []) if x.get("goal_id")}
        self.candidate_goals = {str(x.get("goal_id", "")): x for x in self.candidate_a.get("goals", []) if x.get("goal_id")}
        self.baseline_bundles = {str(x.get("goal_id", "")): x for x in self.baseline_b.get("goal_evidence_bundles", {}).get("bundles", []) if x.get("goal_id")}
        self.candidate_bundles = {str(x.get("goal_id", "")): x for x in self.candidate_b.get("goal_evidence_bundles", {}).get("bundles", []) if x.get("goal_id")}
        self.baseline_links = {str(x.get("goal_id", "")): x for x in self.baseline_b.get("goal_links", {}).get("links", []) if x.get("goal_id")}
        self.candidate_links = {str(x.get("goal_id", "")): x for x in self.candidate_b.get("goal_links", {}).get("links", []) if x.get("goal_id")}

    def extract(self) -> Dict[str, Any]:
        targets, positive_specs = self._select_targets()
        demands: List[Dict[str, Any]] = []
        hard_constraints: List[Dict[str, Any]] = []
        diagnostics: List[Dict[str, Any]] = []
        for target in targets:
            category = target["source_category"]
            if category == "SMOKE_REGRESSION":
                constraint = self._smoke_constraint(target)
                hard_constraints.append(constraint)
                demands.append(self._constraint_demand(target, constraint))
                continue
            if category == "DISAPPEARED_OPEN":
                demands.append(self._disappeared_demand(target))
                continue
            demand = self._extract_one(target)
            if demand.get("deferred_non_generation"):
                constraint = self._deferred_constraint(target, demand)
                hard_constraints.append(constraint)
                demand["hard_constraint_ids"] = [constraint["constraint_id"]]
                diagnostics.append({
                    "category": "DEFERRED_NON_GENERATION_DEPENDENCY",
                    "severity": "info",
                    "goal_id": demand.get("goal_id", ""),
                    "demand_id": demand.get("demand_id", ""),
                    "dependency_kind": demand.get("deferred_dependency_kind", ""),
                })
            elif not demand.get("synthesis_eligible"):
                diagnostics.append({
                    "category": "DEMAND_NOT_SYNTHESIS_ELIGIBLE",
                    "severity": "warning",
                    "goal_id": demand.get("goal_id", ""),
                    "demand_id": demand.get("demand_id", ""),
                    "reasons": demand.get("blocking_reasons", []),
                })
            demands.append(demand)
        positive_examples = [self._positive_example(item) for item in positive_specs]
        families = build_families(demands)
        return {
            "demands": demands,
            "demand_families": families,
            "positive_examples": positive_examples,
            "hard_constraints": hard_constraints,
            "diagnostics": diagnostics,
            "target_accounting": self._accounting(targets, demands, hard_constraints, positive_examples, families),
        }

    def _select_targets(self) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
        if self.mode == StageCMode.ORIGINAL_ONLY.value:
            targets = []
            for goal_id, bundle in sorted(self.baseline_bundles.items()):
                goal = self.baseline_goals.get(goal_id)
                if not goal or bool(goal.get("passed")) or bool(goal.get("smoke")):
                    continue
                targets.append({
                    "source_category": "BASELINE_OPEN",
                    "view": "BASELINE",
                    "goal": goal,
                    "bundle": bundle,
                    "link": self.baseline_links.get(goal_id, {}),
                })
            for goal in self.baseline_a.get("goals", []):
                if goal.get("smoke") and not goal.get("passed"):
                    targets.append({
                        "source_category": "SMOKE_REGRESSION",
                        "view": "BASELINE",
                        "goal": goal,
                        "bundle": {},
                        "link": self.baseline_links.get(str(goal.get("goal_id", "")), {}),
                    })
            return targets, []

        targets: List[Dict[str, Any]] = []
        positives: List[Dict[str, Any]] = []
        for category, key in (
            ("DIFF_NEW", "new"),
            ("DIFF_STILL_OPEN", "still_open"),
            ("DIFF_REGRESSED", "regressed"),
        ):
            for item in self.diff.get(key, []):
                compact = item.get("after", item) if isinstance(item, Mapping) else {}
                goal_id = str(compact.get("goal_id", ""))
                goal = self.candidate_goals.get(goal_id, compact)
                targets.append({
                    "source_category": category,
                    "view": "CANDIDATE",
                    "goal": goal,
                    "bundle": self.candidate_bundles.get(goal_id, {}),
                    "link": self.candidate_links.get(goal_id, {}),
                    "diff_item": item,
                })
        for item in self.diff.get("smoke_regressions", []):
            compact = item.get("after", item) if isinstance(item, Mapping) else {}
            goal_id = str(compact.get("goal_id", ""))
            goal = self.candidate_goals.get(goal_id, compact)
            targets.append({
                "source_category": "SMOKE_REGRESSION",
                "view": "CANDIDATE",
                "goal": goal,
                "bundle": {},
                "link": self.candidate_links.get(goal_id, {}),
                "diff_item": item,
            })
        for item in self.diff.get("disappeared_open", []):
            goal_id = str(item.get("goal_id", ""))
            goal = self.baseline_goals.get(goal_id, item)
            targets.append({
                "source_category": "DISAPPEARED_OPEN",
                "view": "BASELINE",
                "goal": goal,
                "bundle": self.baseline_bundles.get(goal_id, {}),
                "link": self.baseline_links.get(goal_id, {}),
                "diff_item": item,
            })
        for item in self.diff.get("solved", []):
            compact = item.get("before", item) if isinstance(item, Mapping) else {}
            goal_id = str(compact.get("goal_id", ""))
            positives.append({
                "source_category": "DIFF_SOLVED",
                "view": "BASELINE",
                "goal": self.baseline_goals.get(goal_id, compact),
                "bundle": self.baseline_bundles.get(goal_id, {}),
                "link": self.baseline_links.get(goal_id, {}),
                "diff_item": item,
            })
        return targets, positives

    def _extract_one(self, target: Mapping[str, Any]) -> Dict[str, Any]:
        goal = target.get("goal", {})
        bundle = target.get("bundle", {})
        view = str(target.get("view", "BASELINE"))
        indexes = self.candidate_indexes if view == "CANDIDATE" else self.baseline_indexes
        localizer = self.candidate_localizer if view == "CANDIDATE" else self.baseline_localizer
        assert indexes is not None and localizer is not None
        predicate = self._goal_predicate(goal, bundle)
        localization = localizer.localize(
            goal,
            bundle,
            predicate,
            link=target.get("link", {}),
        )
        demand_predicate = self._interface_predicate(predicate, localization)
        semantics = self._demand_semantics(localization)
        atoms = predicate_atoms(demand_predicate, stage_c_settings.MAX_ATOMS_PER_GOAL)
        selected_formula_map = self._selected_formula_map(indexes, bundle)
        missing_atoms = self._missing_atoms(atoms, selected_formula_map, localization)
        existing_contract_ids = self._existing_contract_ids(indexes, localization)
        soundness_flags = self._soundness_flags(view, indexes, bundle, localization, missing_atoms)
        deferred_non_generation = bool(localization.get("deferred_non_generation", False))
        blocking_reasons: List[str] = []
        if deferred_non_generation:
            # The proof gap is fully accounted for, but Stage C deliberately
            # has no sound candidate predicate/insertion interface to hand to
            # synthesis.  This is an explicit hard dependency, not an
            # unsupported generation target.
            blocking_reasons.append("DEFERRED_NON_GENERATION_TARGET")
        else:
            if not bundle:
                blocking_reasons.append("MISSING_STAGE_B_EVIDENCE_BUNDLE")
            elif not bundle.get("bundle_semantically_eligible"):
                blocking_reasons.append("STAGE_B_BUNDLE_NOT_SEMANTICALLY_ELIGIBLE")
            if not predicate and str(goal.get("kind", "")).upper() not in {"TERMINATION", "ASSIGNS"}:
                blocking_reasons.append("GOAL_PREDICATE_UNAVAILABLE")
            if str(localization.get("demand_class", "")) == DemandClass.MODEL_LIMITATION.value:
                blocking_reasons.append("UNSUPPORTED_LOCALIZATION")
            if _CONFIDENCE_RANK.get(str(localization.get("localization_confidence", "UNKNOWN")), 0) < _CONFIDENCE_RANK["MEDIUM"]:
                blocking_reasons.append("LOCALIZATION_CONFIDENCE_TOO_LOW")
            if str(localization.get("interface_slot", "")) in {
                InterfaceSlot.ENSURES.value,
                InterfaceSlot.REQUIRES.value,
                InterfaceSlot.CALLSITE_REQUIRES.value,
                InterfaceSlot.LOOP_VARIANT.value,
            } and not localization.get("interface_predicate_projection_complete", False):
                blocking_reasons.append("INTERFACE_PREDICATE_PROJECTION_INCOMPLETE")
            if not demand_predicate and str(localization.get("interface_slot", "")) not in {
                InterfaceSlot.ASSIGNS.value,
                InterfaceSlot.LOCAL_ASSERT.value,
            }:
                blocking_reasons.append("INTERFACE_DEMAND_PREDICATE_UNAVAILABLE")
            if str(localization.get("interface_slot", "")) == InterfaceSlot.LOOP_VARIANT.value:
                if not localization.get("loop_model", {}).get("termination_model_complete", False):
                    blocking_reasons.append("TERMINATION_MODEL_INCOMPLETE")
            if str(localization.get("interface_slot", "")) in {
                InterfaceSlot.ENSURES.value, InterfaceSlot.REQUIRES.value,
                InterfaceSlot.CALLSITE_REQUIRES.value, InterfaceSlot.LOOP_VARIANT.value,
            } and not semantics.get("observation_context_complete", False):
                blocking_reasons.append("DEMAND_CONTEXT_INCOMPLETE")
        references_valid = self._references_valid(indexes, bundle, localization)
        if not references_valid:
            blocking_reasons.append("INVALID_STAGE_B_REFERENCE")
        blocking_reasons = list(dict.fromkeys(blocking_reasons))
        synthesis_eligible = (not deferred_non_generation) and not blocking_reasons
        goal_id = str(goal.get("goal_id", ""))
        demand_id = stable_hash(
            self.mode,
            target.get("source_category", ""),
            goal_id,
            localization.get("demand_class", ""),
            localization.get("interface_slot", ""),
            localization.get("target_entity_id", ""),
            canonical_shape(demand_predicate),
            prefix="demand:",
        )
        return {
            "demand_id": demand_id,
            "source_category": target.get("source_category", ""),
            "analysis_view": view,
            "goal_id": goal_id,
            "property_id": goal.get("property_id", ""),
            "goal_kind": str(goal.get("kind") or bundle.get("goal_kind") or "OTHER"),
            "goal_verdict": goal.get("verdict", ""),
            "function": goal.get("function", ""),
            "goal_predicate": normalize_predicate(predicate),
            "goal_predicate_shape": canonical_shape(predicate),
            "demand_predicate": normalize_predicate(demand_predicate),
            "demand_predicate_shape": canonical_shape(demand_predicate),
            "demand_semantics": semantics.get("demand_semantics", ""),
            "requires_generalization": bool(semantics.get("requires_generalization", False)),
            "candidate_usable_as_universal": bool(semantics.get("candidate_usable_as_universal", False)),
            "observation_context_complete": bool(semantics.get("observation_context_complete", False)),
            "observation_context": semantics.get("observation_context", {}),
            "path_condition": list(bundle.get("path_predicates", [])),
            "demand_class": localization.get("demand_class", DemandClass.MODEL_LIMITATION.value),
            "interface_slot": localization.get("interface_slot", InterfaceSlot.UNSUPPORTED.value),
            "target_function_id": localization.get("target_function_id", ""),
            "target_function": localization.get("target_function", ""),
            "target_entity_id": localization.get("target_entity_id", ""),
            "target_entity_kind": localization.get("target_entity_kind", ""),
            "localization": localization,
            "known_support_ids": sorted(selected_formula_map),
            "existing_contract_annotation_ids": existing_contract_ids,
            "missing_atoms": missing_atoms,
            "hard_constraint_ids": [],
            "deferred_non_generation": deferred_non_generation,
            "deferred_dependency_kind": localization.get("deferred_dependency_kind", ""),
            "deferred_dependency": localization.get("deferred_dependency", {}),
            "soundness_flags": soundness_flags,
            "references_validated": references_valid,
            "synthesis_eligible": synthesis_eligible,
            "blocking_reasons": blocking_reasons,
            "confidence": localization.get("localization_confidence", Confidence.UNKNOWN.value),
            "provenance": {
                "stage_a_goal_semantic_signature": goal.get("semantic_signature", ""),
                "stage_a_goal_relaxed_signature": goal.get("relaxed_signature", ""),
                "stage_b_primary_entity_id": bundle.get("primary_entity_id", ""),
                "stage_b_bundle_confidence": bundle.get("confidence", ""),
                "stage_b_selection_strategy": "GOAL_SEEDED_TRANSITIVE_DEPENDENCY_SLICE",
            },
        }

    def _demand_semantics(self, localization: Mapping[str, Any]) -> Dict[str, Any]:
        """Describe how a projected predicate may be consumed by later stages.

        Projected postconditions are instance observations, not universal
        contracts.  This distinction is explicit so Stage D cannot promote a
        test observation such as ``\result == a`` without conditioning on the
        recorded call instance and checking implementation semantics.
        """
        slot = str(localization.get("interface_slot", ""))
        if localization.get("deferred_non_generation"):
            return {
                "demand_semantics": "DEFERRED_DEPENDENCY",
                "requires_generalization": False,
                "candidate_usable_as_universal": False,
                "observation_context_complete": False,
                "observation_context": {
                    "dependency_kind": localization.get("deferred_dependency_kind", ""),
                    "dependency": dict(localization.get("deferred_dependency", {})),
                },
            }
        transitions = list(localization.get("callee_semantic_transition_facts", []))
        transition_ids = [str(x.get("transition_id", "")) for x in transitions if x.get("transition_id")]
        if slot == InterfaceSlot.ENSURES.value:
            context_complete = bool(localization.get("interface_predicate_projection_complete", False)) and bool(
                localization.get("primary_call_id") or localization.get("primary_call_effect_id")
            )
            return {
                "demand_semantics": "INSTANCE_OBSERVATION",
                "requires_generalization": True,
                "candidate_usable_as_universal": False,
                "observation_context_complete": context_complete,
                "observation_context": {
                    "primary_call_id": localization.get("primary_call_id", ""),
                    "primary_call_effect_id": localization.get("primary_call_effect_id", ""),
                    "instance_bindings": list(localization.get("instance_bindings", [])),
                    "formal_actual_map": dict(localization.get("formal_actual_map", {})),
                    "expanded_path_condition": list(localization.get("expanded_path_condition", [])),
                    "prestate_projection_fact_ids": list(localization.get("prestate_projection_fact_ids", [])),
                    "semantic_transition_ids": transition_ids,
                    "interface_projection_kind": localization.get("interface_projection_kind", ""),
                    "caller_observation_predicate": localization.get("caller_observation_predicate", ""),
                    "caller_oracle_residual_symbols": list(localization.get("caller_oracle_residual_symbols", [])),
                },
            }
        if slot == InterfaceSlot.REQUIRES.value:
            return {
                "demand_semantics": "ENTRY_OBLIGATION",
                "requires_generalization": True,
                "candidate_usable_as_universal": False,
                "observation_context_complete": bool(localization.get("boundary_projection_complete", False)),
                "observation_context": {
                    "expanded_path_condition": list(localization.get("expanded_path_condition", [])),
                    "boundary_symbols": list(localization.get("boundary_symbols", [])),
                },
            }
        if slot == InterfaceSlot.CALLSITE_REQUIRES.value:
            mode = str(localization.get("call_precondition_binding_mode", ""))
            predicate = bool(localization.get("instantiated_required_predicate"))
            call_identity = bool(localization.get("primary_call_id")) and bool(localization.get("primary_call_effect_id"))
            if mode == "SOURCE_REQUIRES_CLAUSE":
                context_complete = call_identity and predicate and bool(localization.get("required_clause_id"))
            elif mode == "ASSERTION_GUARD_PROOF_INTRINSIC":
                context_complete = (
                    call_identity and predicate
                    and bool(localization.get("proof_intrinsic_property_id"))
                    and bool(localization.get("source_guard_expression"))
                    and localization.get("source_guard_expression") == localization.get("instantiated_required_predicate")
                )
            else:
                context_complete = False
            return {
                "demand_semantics": "CALLSITE_OBLIGATION",
                "requires_generalization": True,
                "candidate_usable_as_universal": False,
                "observation_context_complete": context_complete,
                "observation_context": {
                    "primary_call_id": localization.get("primary_call_id", ""),
                    "primary_call_effect_id": localization.get("primary_call_effect_id", ""),
                    "binding_mode": mode,
                    "required_clause_id": localization.get("required_clause_id", ""),
                    "proof_intrinsic_property_id": localization.get("proof_intrinsic_property_id", ""),
                    "proof_intrinsic_projection_kind": localization.get("proof_intrinsic_projection_kind", ""),
                    "source_guard_expression": localization.get("source_guard_expression", ""),
                    "formal_actual_map": dict(localization.get("formal_actual_map", {})),
                },
            }
        if slot == InterfaceSlot.LOOP_VARIANT.value:
            return {
                "demand_semantics": "VARIANT_CANDIDATE",
                "requires_generalization": False,
                "candidate_usable_as_universal": True,
                "observation_context_complete": bool(localization.get("loop_model", {}).get("termination_model_complete", False)),
                "observation_context": {"loop_model": dict(localization.get("loop_model", {}))},
            }
        if slot == InterfaceSlot.ASSIGNS.value:
            return {
                "demand_semantics": "FRAME_OBLIGATION",
                "requires_generalization": True,
                "candidate_usable_as_universal": False,
                "observation_context_complete": True,
                "observation_context": {},
            }
        return {
            "demand_semantics": "DIRECT_OBLIGATION",
            "requires_generalization": False,
            "candidate_usable_as_universal": False,
            "observation_context_complete": bool(localization.get("interface_predicate_projection_complete", False)),
            "observation_context": {},
        }

    def _interface_predicate(self, goal_predicate: str, localization: Mapping[str, Any]) -> str:
        slot = str(localization.get("interface_slot", ""))
        if slot == InterfaceSlot.ENSURES.value:
            return normalize_predicate(str(localization.get("callee_observation_predicate", "")))
        if slot == InterfaceSlot.REQUIRES.value:
            return normalize_predicate(str(localization.get("boundary_obligation_predicate", "")))
        if slot == InterfaceSlot.CALLSITE_REQUIRES.value:
            return normalize_predicate(str(localization.get("instantiated_required_predicate", goal_predicate)))
        if slot == InterfaceSlot.LOOP_VARIANT.value:
            return normalize_predicate(str(localization.get("loop_model", {}).get("variant_candidate", "")))
        if slot == InterfaceSlot.LOCAL_ASSERT.value:
            return normalize_predicate(str(localization.get("expanded_goal_predicate", goal_predicate)))
        if slot == InterfaceSlot.HARD_CONSTRAINT.value and localization.get("deferred_non_generation"):
            return ""
        return normalize_predicate(goal_predicate)

    def _goal_predicate(self, goal: Mapping[str, Any], bundle: Mapping[str, Any]) -> str:
        if str(goal.get("kind", "")).upper() == "CALL_PRECONDITION":
            return strip_clause_prefix(str(bundle.get("instantiated_goal_predicate", "")))
        for key in ("normalized_property_text", "property_text", "description"):
            value = strip_clause_prefix(str(goal.get(key, "")))
            if value and value != str(goal.get("goal_id", "")):
                return value
        return ""

    def _selected_formula_map(self, indexes: StageBIndexes, bundle: Mapping[str, Any]) -> Dict[str, str]:
        result: Dict[str, str] = {}
        for fact_id in bundle.get("selected_fact_ids", []):
            fact = indexes.facts_by_id.get(str(fact_id), {})
            formula = str(fact.get("expression") or fact.get("normalized_text") or "")
            if formula:
                result[str(fact_id)] = normalize_predicate(formula)
        for effect_id in bundle.get("selected_call_effect_ids", []):
            effect = indexes.effects_by_id.get(str(effect_id), {})
            formulas: List[str] = []
            formulas.extend(str(x) for x in effect.get("read_expressions", []))
            formulas.extend(str(x) for x in effect.get("write_expressions", []))
            formulas.extend(str(x.get("expression", "")) for x in effect.get("return_cases", []))
            result[str(effect_id)] = " && ".join(normalize_predicate(x) for x in formulas if x)
        for annotation_id in bundle.get("selected_annotation_ids", []):
            annotation = indexes.annotations_by_id.get(str(annotation_id), {})
            if annotation.get("text"):
                result[str(annotation_id)] = normalize_predicate(str(annotation.get("text")))
        return result

    def _missing_atoms(
        self,
        atoms: Sequence[str],
        support: Mapping[str, str],
        localization: Mapping[str, Any],
    ) -> List[Dict[str, Any]]:
        normalized_support = {key: normalize_predicate(value) for key, value in support.items() if value}
        target_roots = set(str(x) for x in localization.get("boundary_symbols", []))
        result: List[Dict[str, Any]] = []
        for index, atom in enumerate(atoms):
            normalized = normalize_predicate(atom)
            exact_ids = [key for key, formula in normalized_support.items() if formula == normalized]
            roots = identifier_roots(normalized)
            if exact_ids:
                status = "EXACT_SOURCE_EVIDENCE"
                relevance = "SEMANTIC_WITNESS_ALREADY_PRESENT"
            elif target_roots & set(roots) or str(localization.get("interface_slot", "")) in {
                InterfaceSlot.ENSURES.value, InterfaceSlot.REQUIRES.value,
                InterfaceSlot.CALLSITE_REQUIRES.value, InterfaceSlot.ASSIGNS.value,
                InterfaceSlot.LOOP_INVARIANT.value, InterfaceSlot.LOOP_VARIANT.value,
            }:
                status = "UNEXPORTED_INTERFACE_RELATION"
                relevance = "PRIMARY_INTERFACE_GAP"
            else:
                status = "UNPROVEN_BY_SYNTACTIC_CLOSURE"
                relevance = "LOCAL_OR_SECONDARY_GAP"
            result.append({
                "atom_id": stable_hash(localization.get("source_entity_id", ""), index, normalized, prefix="atom:"),
                "predicate": normalized,
                "predicate_shape": canonical_shape(normalized),
                "atom_class": classify_atom(normalized),
                "root_symbols": roots,
                "support_status": status,
                "supporting_evidence_ids": exact_ids,
                "interface_relevance": relevance,
            })
        return result

    def _existing_contract_ids(self, indexes: StageBIndexes, localization: Mapping[str, Any]) -> List[str]:
        target = str(localization.get("target_function_id", ""))
        slot = str(localization.get("interface_slot", ""))
        allowed = {
            InterfaceSlot.ENSURES.value: {"ENSURES"},
            InterfaceSlot.REQUIRES.value: {"REQUIRES"},
            InterfaceSlot.CALLSITE_REQUIRES.value: {"REQUIRES"},
            InterfaceSlot.ASSIGNS.value: {"ASSIGNS"},
            InterfaceSlot.LOOP_INVARIANT.value: {"LOOP_INVARIANT"},
            InterfaceSlot.LOOP_VARIANT.value: {"LOOP_VARIANT"},
        }.get(slot, set())
        result = []
        for annotation_id, annotation in indexes.annotations_by_id.items():
            if allowed and str(annotation.get("clause_type", "")) not in allowed:
                continue
            if target and str(annotation.get("function_id", "")) != target and str(annotation.get("host_entity_id", "")) != str(localization.get("target_entity_id", "")):
                continue
            result.append(annotation_id)
        return sorted(result)

    def _soundness_flags(
        self,
        view: str,
        indexes: StageBIndexes,
        bundle: Mapping[str, Any],
        localization: Mapping[str, Any],
        atoms: Sequence[Mapping[str, Any]],
    ) -> List[str]:
        stage_a = self.candidate_a if view == "CANDIDATE" else self.baseline_a
        flags: List[str] = []
        if not stage_a.get("certification_eligible", False):
            flags.append("UPSTREAM_STAGE_A_NOT_CERTIFICATION_GRADE")
        if any(str(atom.get("atom_class", "")) in {"READ_VALIDITY", "WRITE_VALIDITY", "SEPARATION", "MEMORY_RANGE"} for atom in atoms):
            flags.append("MEMORY_ALIAS_REASONING_REMAINS_CONSERVATIVE")
        if any(str(atom.get("atom_class", "")) == "ZERO_EQUALITY" for atom in atoms):
            flags.append("ZERO_COMPARISON_TYPE_DEFERRED")
        if localization.get("secondary_interface_candidates"):
            flags.append("MULTIPLE_INTERFACE_CANDIDATES_RETAINED")
        if not localization.get("interface_predicate_projection_complete", False) and str(localization.get("interface_slot", "")) in {
            InterfaceSlot.ENSURES.value, InterfaceSlot.REQUIRES.value,
            InterfaceSlot.CALLSITE_REQUIRES.value, InterfaceSlot.LOOP_VARIANT.value,
        }:
            flags.append("INTERFACE_PREDICATE_PROJECTION_INCOMPLETE")
        if bundle.get("confidence") not in {"EXACT", "HIGH"}:
            flags.append("STAGE_B_EVIDENCE_CONFIDENCE_BELOW_HIGH")
        return list(dict.fromkeys(flags))

    def _references_valid(self, indexes: StageBIndexes, bundle: Mapping[str, Any], localization: Mapping[str, Any]) -> bool:
        for fact_id in bundle.get("selected_fact_ids", []):
            if str(fact_id) not in indexes.facts_by_id:
                return False
        for effect_id in bundle.get("selected_call_effect_ids", []):
            if str(effect_id) not in indexes.effects_by_id:
                return False
        for annotation_id in bundle.get("selected_annotation_ids", []):
            if str(annotation_id) not in indexes.annotations_by_id:
                return False
        target = str(localization.get("target_entity_id", ""))
        kind = str(localization.get("target_entity_kind", ""))
        if target:
            if kind == "FUNCTION" and target not in indexes.functions_by_id:
                return False
            if kind == "LOOP" and target not in indexes.loops_by_id:
                return False
            if kind == "CALL" and target not in indexes.calls_by_id:
                return False
        return True

    def _deferred_constraint(
        self,
        target: Mapping[str, Any],
        demand: Mapping[str, Any],
    ) -> Dict[str, Any]:
        goal = target.get("goal", {})
        goal_id = str(goal.get("goal_id", ""))
        kind = str(demand.get("deferred_dependency_kind", "DEFERRED_PROOF_DEPENDENCY"))
        entity_id = str(demand.get("target_entity_id", ""))
        constraint_id = stable_hash(
            self.mode,
            goal_id,
            kind,
            entity_id,
            prefix="constraint:",
        )
        dependency = dict(demand.get("deferred_dependency", {}))
        if kind == "PREDICATE_OPAQUE_EXTERNAL_PRECONDITION":
            required = (
                "Preserve the exact external precondition property dependency; "
                "no ACSL predicate may be synthesized from the property name "
                "until authoritative predicate text is available."
            )
            effect = (
                "Do not emit a caller/callee requires candidate for this goal. "
                "Downstream certification must retain the unresolved external contract dependency."
            )
        elif kind == "FUNCTION_TERMINATION_PROOF_PARTITION":
            required = (
                "Preserve the Stage-B function-level termination proof partition "
                "without assigning it to a loop unless a concrete loop identity is proven."
            )
            effect = (
                "Do not synthesize a loop variant from the numeric proof-part suffix. "
                "A later stage may resolve the partition only with stronger source/WP identity."
            )
        elif kind == "EXTERNAL_CALL_SEMANTICS":
            required = (
                "Preserve the explicitly deferred declared-external call semantics and its exact call-site binding."
            )
            effect = (
                "Do not synthesize library/platform behavior. Other independent proof demands may continue through generation-grade Stage B evidence."
            )
        elif kind == "FUNCTION_EXIT_PROOF_INTRINSIC":
            required = (
                "Preserve the authoritative function-level exits proof identity without interpreting its property name as an ACSL predicate."
            )
            effect = (
                "Do not ask deterministic or LLM synthesis to invent an exits contract until an authoritative abrupt-exit predicate is available."
            )
        else:
            required = "Preserve this deferred proof dependency without inventing missing semantics."
            effect = "Exclude the dependency from candidate generation until its interface semantics are authoritative."
        return {
            "constraint_id": constraint_id,
            "kind": kind,
            "severity": "HARD",
            "goal_id": goal_id,
            "property_id": goal.get("property_id", ""),
            "function": goal.get("function", ""),
            "entity_id": entity_id,
            "dependency": dependency,
            "required_condition": required,
            "synthesis_effect": effect,
        }

    def _smoke_constraint(self, target: Mapping[str, Any]) -> Dict[str, Any]:
        goal = target.get("goal", {})
        link = target.get("link", {})
        goal_id = str(goal.get("goal_id", ""))
        constraint_id = stable_hash(self.mode, goal_id, "PRESERVE_REACHABILITY", prefix="constraint:")
        return {
            "constraint_id": constraint_id,
            "kind": "PRESERVE_REACHABILITY",
            "severity": "HARD",
            "goal_id": goal_id,
            "function": goal.get("function", ""),
            "entity_id": link.get("primary_entity_id", ""),
            "program_anchor": goal.get("original_program_anchor") or goal.get("program_anchor") or goal.get("source_anchor") or "",
            "required_condition": "The candidate specification must not make the referenced program point unreachable.",
            "synthesis_effect": "Reject candidates that prove this smoke goal by contradiction or over-strong preconditions.",
        }

    def _constraint_demand(self, target: Mapping[str, Any], constraint: Mapping[str, Any]) -> Dict[str, Any]:
        goal = target.get("goal", {})
        goal_id = str(goal.get("goal_id", ""))
        demand_id = stable_hash(self.mode, goal_id, DemandClass.NON_VACUITY.value, prefix="demand:")
        return {
            "demand_id": demand_id,
            "source_category": target.get("source_category", ""),
            "analysis_view": target.get("view", ""),
            "goal_id": goal_id,
            "property_id": goal.get("property_id", ""),
            "goal_kind": "SMOKE",
            "goal_verdict": goal.get("verdict", ""),
            "function": goal.get("function", ""),
            "goal_predicate": "",
            "goal_predicate_shape": "",
            "path_condition": [],
            "demand_class": DemandClass.NON_VACUITY.value,
            "interface_slot": InterfaceSlot.HARD_CONSTRAINT.value,
            "target_function_id": "",
            "target_function": goal.get("function", ""),
            "target_entity_id": constraint.get("entity_id", ""),
            "target_entity_kind": "PROGRAM_POINT",
            "localization": {"localization_confidence": Confidence.EXACT.value, "localization_reasons": ["Stage A smoke regression"]},
            "known_support_ids": [],
            "existing_contract_annotation_ids": [],
            "missing_atoms": [],
            "hard_constraint_ids": [constraint.get("constraint_id", "")],
            "soundness_flags": ["NON_VACUITY_HARD_CONSTRAINT"],
            "references_validated": True,
            "synthesis_eligible": False,
            "blocking_reasons": ["ANTI_DEMAND_NOT_A_GENERATION_TARGET"],
            "confidence": Confidence.EXACT.value,
            "provenance": {"stage_a_goal_semantic_signature": goal.get("semantic_signature", "")},
        }

    def _disappeared_demand(self, target: Mapping[str, Any]) -> Dict[str, Any]:
        goal = target.get("goal", {})
        bundle = target.get("bundle", {})
        goal_id = str(goal.get("goal_id", ""))
        demand_id = stable_hash(self.mode, goal_id, DemandClass.GOAL_ACCOUNTING_EXPLANATION.value, prefix="demand:")
        return {
            "demand_id": demand_id,
            "source_category": "DISAPPEARED_OPEN",
            "analysis_view": "BASELINE",
            "goal_id": goal_id,
            "property_id": goal.get("property_id", ""),
            "goal_kind": goal.get("kind", "OTHER"),
            "goal_verdict": goal.get("verdict", ""),
            "function": goal.get("function", ""),
            "goal_predicate": self._goal_predicate(goal, bundle),
            "goal_predicate_shape": canonical_shape(self._goal_predicate(goal, bundle)),
            "path_condition": list(bundle.get("path_predicates", [])),
            "demand_class": DemandClass.GOAL_ACCOUNTING_EXPLANATION.value,
            "interface_slot": InterfaceSlot.ACCOUNTING.value,
            "target_function_id": "",
            "target_function": goal.get("function", ""),
            "target_entity_id": bundle.get("primary_entity_id", ""),
            "target_entity_kind": "GOAL_ACCOUNTING",
            "localization": {"localization_confidence": Confidence.EXACT.value, "localization_reasons": ["baseline open goal disappeared from candidate accounting"]},
            "known_support_ids": list(bundle.get("selected_fact_ids", [])),
            "existing_contract_annotation_ids": [],
            "missing_atoms": [],
            "hard_constraint_ids": [],
            "soundness_flags": ["GOAL_DISAPPEARANCE_REQUIRES_EXPLANATION"],
            "references_validated": True,
            "synthesis_eligible": False,
            "blocking_reasons": ["ACCOUNTING_EXPLANATION_REQUIRED_BEFORE_SYNTHESIS"],
            "confidence": Confidence.EXACT.value,
            "provenance": {"stage_a_goal_semantic_signature": goal.get("semantic_signature", "")},
        }

    def _positive_example(self, target: Mapping[str, Any]) -> Dict[str, Any]:
        goal = target.get("goal", {})
        bundle = target.get("bundle", {})
        predicate = self._goal_predicate(goal, bundle)
        return {
            "example_id": stable_hash("solved", goal.get("goal_id", ""), prefix="positive:"),
            "goal_id": goal.get("goal_id", ""),
            "function": goal.get("function", ""),
            "goal_kind": goal.get("kind", ""),
            "goal_predicate": normalize_predicate(predicate),
            "goal_predicate_shape": canonical_shape(predicate),
            "baseline_bundle_id": goal.get("goal_id", ""),
            "matched_by": target.get("diff_item", {}).get("matched_by", ""),
            "purpose": "Positive differential evidence for later ranking; it is not copied as a specification.",
        }

    def _accounting(
        self,
        targets: Sequence[Mapping[str, Any]],
        demands: Sequence[Mapping[str, Any]],
        constraints: Sequence[Mapping[str, Any]],
        positives: Sequence[Mapping[str, Any]],
        families: Sequence[Mapping[str, Any]],
    ) -> Dict[str, Any]:
        category_counts = Counter(str(x.get("source_category", "")) for x in targets)
        class_counts = Counter(str(x.get("demand_class", "")) for x in demands)
        eligible = [x for x in demands if x.get("synthesis_eligible")]
        deferred_non_generation = [x for x in demands if x.get("deferred_non_generation")]
        generation_targets = [
            x for x in demands
            if str(x.get("demand_class", "")) not in {
                DemandClass.NON_VACUITY.value,
                DemandClass.GOAL_ACCOUNTING_EXPLANATION.value,
            }
            and not x.get("deferred_non_generation")
        ]
        blocked = [x for x in generation_targets if not x.get("synthesis_eligible")]
        accounting_demands = [x for x in demands if str(x.get("demand_class", "")) == DemandClass.GOAL_ACCOUNTING_EXPLANATION.value]
        localized = [x for x in generation_targets if x.get("target_entity_id") and x.get("interface_slot") != InterfaceSlot.UNSUPPORTED.value]
        projected = [x for x in generation_targets if x.get("localization", {}).get("interface_predicate_projection_complete", False)]
        projection_failures = [x for x in generation_targets if str(x.get("interface_slot", "")) in {
            InterfaceSlot.ENSURES.value, InterfaceSlot.REQUIRES.value,
            InterfaceSlot.CALLSITE_REQUIRES.value, InterfaceSlot.LOOP_VARIANT.value,
        } and not x.get("localization", {}).get("interface_predicate_projection_complete", False)]
        termination_failures = [x for x in generation_targets if str(x.get("interface_slot", "")) == InterfaceSlot.LOOP_VARIANT.value and not x.get("localization", {}).get("loop_model", {}).get("termination_model_complete", False)]
        literal_suffix_anomalies = []
        for demand in generation_targets:
            loc = demand.get("localization", {})
            allowed = set(str(x) for x in loc.get("boundary_symbols", [])) | set(str(x) for x in loc.get("callee_formal_symbols", []))
            if any(root in {"f", "F", "u", "U", "l", "L", "ll", "LL"} and root not in allowed for atom in demand.get("missing_atoms", []) for root in atom.get("root_symbols", [])):
                literal_suffix_anomalies.append(demand)
        instance_observations = [x for x in generation_targets if x.get("demand_semantics") == "INSTANCE_OBSERVATION"]
        generalization_required = [x for x in generation_targets if x.get("requires_generalization")]
        universal_ready = [x for x in generation_targets if x.get("candidate_usable_as_universal")]
        context_failures = [x for x in generation_targets if not x.get("observation_context_complete", False)]
        return {
            "num_selected_targets": len(targets),
            "num_demands": len(demands),
            "num_generation_targets": len(generation_targets),
            "num_deferred_non_generation_targets": len(deferred_non_generation),
            "num_synthesis_eligible_demands": len(eligible),
            "num_blocked_generation_targets": len(blocked),
            "num_hard_constraints": len(constraints),
            "num_positive_examples": len(positives),
            "num_demand_families": len(families),
            "num_unresolved_accounting_demands": len(accounting_demands),
            "accounting_complete": not accounting_demands,
            "target_category_counts": dict(sorted(category_counts.items())),
            "demand_class_counts": dict(sorted(class_counts.items())),
            "demand_coverage": len(demands) / len(targets) if targets else 1.0,
            "interface_localization_coverage": len(localized) / len(generation_targets) if generation_targets else 1.0,
            "interface_predicate_projection_coverage": len(projected) / len(generation_targets) if generation_targets else 1.0,
            "num_interface_projection_failures": len(projection_failures),
            "num_incomplete_termination_models": len(termination_failures),
            "num_literal_lexing_anomalies": len(literal_suffix_anomalies),
            "num_instance_observation_demands": len(instance_observations),
            "num_generalization_required_demands": len(generalization_required),
            "num_universal_ready_demands": len(universal_ready),
            "num_observation_context_failures": len(context_failures),
            "all_generation_targets_synthesis_eligible": not blocked,
        }

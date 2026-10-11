"""Deterministic, demand-conditioned Typed ACSL candidate construction.

Stage D generates *uncertified* clauses and alternative contract groups.  It
never calls Frama-C, mutates source text, or marks a candidate valid.  The main
strategies are implementation-derived return/write lifting, source-derived
frame construction, structural loop variants, and bounded precondition
abduction.
"""
from __future__ import annotations

from collections import defaultdict
import copy
import re
from typing import Any, Dict, Iterable, List, Mapping, MutableMapping, Optional, Sequence, Tuple

from stage_d_index import StageDInputs
from semantic_projection import SemanticRefinement
from interface_closure import (
    compound_literal_field_texts,
    normalize_declared_lvalue_target,
    recover_preloop_initializer,
    resolve_guard_partition,
    syntactic_tautology,
)
from stage_d_schema import CandidateStatus, CandidateStrength, CertificationState
from stage_d_settings import (
    MAX_ABDUCTION_ATOMS,
    MAX_ABDUCTION_GROUPS,
    MAX_CANDIDATES_PER_TARGET,
    MAX_CLAUSES_PER_GROUP,
    MAX_GROUPS_PER_TARGET,
    MAX_INLINE_DEPTH,
    MAX_PREFIX_INVARIANTS_PER_LOOP,
    MAX_STRUCTURAL_INVARIANTS_PER_LOOP,
)
from stage_d_types import CType, FunctionTypeContext, TypeEnvironment, bool_type, integer_type, unknown_type
from stage_d_utils import canonical_json, stable_hash, unique_preserve
from typed_acsl_ir import (
    ast_key,
    ast_size,
    clone_ast,
    contains_node,
    free_symbols,
    inline_calls,
    is_lvalue,
    is_memory_access,
    make_old,
    node,
    node_type,
    oldify_memory_reads,
    parse_expression,
    replace_ast,
    render_clause,
    render_expression,
    static_expression_checks,
    substitute_symbols,
    walk_ast,
)


def _ctype_aggregate_name(ctype: CType) -> str:
    name = str(getattr(ctype, "aggregate_name", "") or "")
    if not name and str(getattr(ctype, "base", "")).startswith(("struct ", "union ")):
        name = str(ctype.base).split(None, 1)[1]
    return name


class CandidateStore:
    def __init__(self, inputs: StageDInputs):
        self.inputs = inputs
        self.semantics = SemanticRefinement(inputs)
        self.clauses: Dict[str, Dict[str, Any]] = {}
        self.groups: List[Dict[str, Any]] = []
        self.diagnostics: List[Dict[str, Any]] = []
        self._clause_dedup: Dict[Tuple[str, str, str, str, str, str], str] = {}
        self._group_dedup: set[str] = set()
        self.demand_map: Dict[str, Mapping[str, Any]] = {
            str(x.get("demand_id", "")): x for x in inputs.stage_c.get("demands", []) if x.get("demand_id")
        }
        self.budget_exhausted_target_ids: set[str] = set()
        self.suppressed_candidate_count = 0

    def diagnostic(self, code: str, message: str, *, severity: str = "INFO", **context: Any) -> None:
        self.diagnostics.append({"code": code, "severity": severity, "message": message, **context})

    def _compatible_supported_demands(self, clause_kind: str, demand_ids: Sequence[str]) -> List[str]:
        """Keep proof-demand credit only when the ACSL interface role matches.

        Deduplicated source-derived and LLM clauses may share identical text.
        Their provenance may be merged, but an LLM's claimed demand IDs must not
        turn an unrelated deterministic frame/support clause into semantic proof
        coverage.  Compatibility is intentionally interface-based and contains
        no benchmark or function-name knowledge.
        """
        compatible_slots = {
            "REQUIRES": {"REQUIRES", "CALLSITE_REQUIRES"},
            "ENSURES": {"ENSURES"},
            "ASSIGNS": {"ASSIGNS"},
            "LOOP_INVARIANT": {"LOOP_INVARIANT"},
            "LOOP_ASSIGNS": {"LOOP_ASSIGNS"},
            "LOOP_VARIANT": {"LOOP_VARIANT"},
        }.get(str(clause_kind), set())
        result: List[str] = []
        for demand_id in demand_ids:
            demand_id = str(demand_id)
            demand = self.demand_map.get(demand_id, {})
            if demand_id and str(demand.get("interface_slot", "")) in compatible_slots:
                result.append(demand_id)
        return unique_preserve(result)

    def add_clause(
        self,
        *,
        pack: Mapping[str, Any],
        clause_kind: str,
        expression: Optional[Mapping[str, Any]] = None,
        assigns_targets: Sequence[Mapping[str, Any]] = (),
        generation_strategy: str,
        candidate_strength: str,
        source_demand_ids: Sequence[str],
        source_family_ids: Sequence[str],
        supported_demand_ids: Sequence[str] = (),
        covered_completion_slot_ids: Sequence[str] = (),
        source_transition_ids: Sequence[str] = (),
        source_fact_ids: Sequence[str] = (),
        support_kind: str = "SOURCE_DERIVED",
        risk_flags: Sequence[str] = (),
        metadata: Optional[Mapping[str, Any]] = None,
        context: Optional[FunctionTypeContext] = None,
    ) -> str:
        function_id = str(pack.get("target_function_id", ""))
        entity_id = str(pack.get("target_entity_id", ""))
        context = context or self.inputs.types.clone_for_function(function_id)
        # Function contracts live at the public ACSL interface and therefore
        # cannot mention C function locals.  Loop contracts, by contrast, may
        # legitimately mention the loop induction/local state.  Admission is
        # checked in the appropriate scope even if body analysis used a richer
        # local context to build the Typed ACSL AST.
        admission_context = (
            context
            if clause_kind in {"LOOP_INVARIANT", "LOOP_ASSIGNS", "LOOP_VARIANT"}
            else self.inputs.types.clone_for_function(function_id, include_locals=False)
        )
        if expression is not None:
            if clause_kind in {"REQUIRES", "ENSURES", "LOOP_INVARIANT"} and syntactic_tautology(expression):
                self.suppressed_candidate_count += 1
                self.diagnostic(
                    "SYNTACTIC_TAUTOLOGY_SUPPRESSED",
                    "candidate is an indisputable AST-level tautology and carries no specification information",
                    severity="INFO",
                    target_pack_id=str(pack.get("target_pack_id", "")),
                    clause_kind=clause_kind,
                    generation_strategy=generation_strategy,
                )
                return ""
            static = static_expression_checks(expression, admission_context, clause_kind=clause_kind)
            rendered = render_clause(clause_kind, expression)
            ir = clone_ast(expression)
        else:
            checks = [
                static_expression_checks(target, admission_context, clause_kind=clause_kind)
                for target in assigns_targets
            ]
            failures = unique_preserve(x for check in checks for x in check.get("failures", []))
            non_lvalues = [render_expression(target) for target in assigns_targets if not is_lvalue(target) and target.get("node") != "POINTER_RANGE"]
            if non_lvalues:
                failures.append("ASSIGNS_TARGET_NOT_LVALUE_OR_RANGE")
            static = {
                "passed": not failures,
                "failures": unique_preserve(failures),
                "free_symbols": unique_preserve(x for check in checks for x in check.get("free_symbols", [])),
                "unresolved_symbols": unique_preserve(x for check in checks for x in check.get("unresolved_symbols", [])),
                "unsupported_nodes": unique_preserve(x for check in checks for x in check.get("unsupported_nodes", [])),
                "residual_calls": unique_preserve(x for check in checks for x in check.get("residual_calls", [])),
                "type_completeness": min((float(check.get("type_completeness", 0.0)) for check in checks), default=1.0),
                "ast_nodes": sum(int(check.get("ast_nodes", 0)) for check in checks),
                "non_lvalue_targets": non_lvalues,
            }
            rendered = render_clause(clause_kind, assigns_targets=assigns_targets)
            ir = {"node": "ASSIGNS_SET", "targets": [clone_ast(x) for x in assigns_targets]}
        supported_demand_ids = self._compatible_supported_demands(clause_kind, supported_demand_ids)
        # Preserve epistemic provenance when identical ACSL text is proposed by
        # deterministic analysis and by the LLM.  Merging across those classes
        # contaminates source-derived clauses with LLM risk flags and claimed
        # support.  Within one class, textual deduplication is still useful.
        provenance_class = (
            "LLM"
            if "LLM" in str(generation_strategy).upper() or "LLM" in str(support_kind).upper()
            else "DETERMINISTIC"
        )
        dedup_key = (str(pack.get("target_pack_id", "")), function_id, entity_id, clause_kind, rendered, provenance_class)
        existing = self._clause_dedup.get(dedup_key)
        if existing:
            clause = self.clauses[existing]
            clause["source_demand_ids"] = unique_preserve(clause.get("source_demand_ids", []) + list(source_demand_ids))
            clause["source_family_ids"] = unique_preserve(clause.get("source_family_ids", []) + list(source_family_ids))
            clause["source_transition_ids"] = unique_preserve(clause.get("source_transition_ids", []) + list(source_transition_ids))
            clause["source_fact_ids"] = unique_preserve(clause.get("source_fact_ids", []) + list(source_fact_ids))
            clause["supported_demand_ids"] = unique_preserve(clause.get("supported_demand_ids", []) + list(supported_demand_ids))
            clause["covered_completion_slot_ids"] = unique_preserve(clause.get("covered_completion_slot_ids", []) + list(covered_completion_slot_ids))
            clause["risk_flags"] = unique_preserve(clause.get("risk_flags", []) + list(risk_flags))
            clause["generation_channels"] = unique_preserve(clause.get("generation_channels", []) + list(pack.get("generation_channels", [])))
            clause.setdefault("metadata", {})["merged_generation_strategies"] = unique_preserve(
                list(clause.get("metadata", {}).get("merged_generation_strategies", []))
                + [str(clause.get("generation_strategy", "")), str(generation_strategy)]
            )
            return existing
        target_candidate_count = sum(1 for item in self.clauses.values() if item.get("target_pack_id") == pack.get("target_pack_id"))
        if target_candidate_count >= MAX_CANDIDATES_PER_TARGET:
            target_id = str(pack.get("target_pack_id", ""))
            self.budget_exhausted_target_ids.add(target_id)
            self.suppressed_candidate_count += 1
            self.diagnostic(
                "TARGET_CANDIDATE_BUDGET_EXHAUSTED",
                "candidate suppressed by the per-target budget",
                severity="WARNING",
                target_pack_id=target_id,
                clause_kind=clause_kind,
                generation_strategy=generation_strategy,
            )
            return ""
        candidate_id = stable_hash(str(pack.get("target_pack_id", "")), function_id, entity_id, clause_kind, rendered, generation_strategy, prefix="cand:")
        status = CandidateStatus.STATICALLY_ADMISSIBLE.value if static.get("passed") else CandidateStatus.BLOCKED.value
        clause = {
            "candidate_id": candidate_id,
            "target_pack_id": str(pack.get("target_pack_id", "")),
            "target_function_id": function_id,
            "target_function": str(pack.get("target_function", "")),
            "target_entity_id": entity_id,
            "target_entity_kind": str(pack.get("target_entity_kind", "")),
            "clause_kind": clause_kind,
            "typed_ir": ir,
            "rendered_acsl": rendered,
            "generation_strategy": generation_strategy,
            "generation_channels": list(pack.get("generation_channels", ["PROOF_DEMAND"])),
            "candidate_strength": candidate_strength,
            "support_kind": support_kind,
            "source_demand_ids": unique_preserve(source_demand_ids),
            "supported_demand_ids": unique_preserve(supported_demand_ids),
            "covered_completion_slot_ids": unique_preserve(covered_completion_slot_ids),
            "source_family_ids": unique_preserve(source_family_ids),
            "source_transition_ids": unique_preserve(source_transition_ids),
            "source_fact_ids": unique_preserve(source_fact_ids),
            "static_checks": static,
            "status": status,
            "certification_state": CertificationState.UNCERTIFIED.value,
            "risk_flags": unique_preserve(risk_flags),
            "metadata": dict(metadata or {}),
            "insertion": {
                "source_path": self.inputs.source_path,
                "anchor_entity_id": entity_id or function_id,
                "function_original_line": int(pack.get("function", {}).get("original_line", 0) or 0),
                "entity_original_line": int(pack.get("loop", {}).get("original_line", 0) or pack.get("function", {}).get("original_line", 0) or 0),
                "placement": "BEFORE_LOOP" if clause_kind in {"LOOP_INVARIANT", "LOOP_ASSIGNS", "LOOP_VARIANT"} else "BEFORE_FUNCTION_DEFINITION",
            },
        }
        self.clauses[candidate_id] = clause
        self._clause_dedup[dedup_key] = candidate_id
        return candidate_id

    def add_group(
        self,
        *,
        pack: Mapping[str, Any],
        clause_ids: Sequence[str],
        strategy: str,
        source_demand_ids: Sequence[str],
        source_family_ids: Sequence[str],
        alternative_kind: str,
        covered_demand_ids: Optional[Sequence[str]] = None,
        covered_completion_slot_ids: Optional[Sequence[str]] = None,
        coverage_basis: str = "CLAUSE_SEMANTIC_SUPPORT",
        notes: Sequence[str] = (),
        metadata: Optional[Mapping[str, Any]] = None,
    ) -> Optional[str]:
        all_clause_ids = unique_preserve(x for x in clause_ids if x in self.clauses)
        if not all_clause_ids:
            return None
        group_complete = len(all_clause_ids) <= MAX_CLAUSES_PER_GROUP
        omitted_clause_ids = all_clause_ids[MAX_CLAUSES_PER_GROUP:]
        clause_ids = all_clause_ids[:MAX_CLAUSES_PER_GROUP]
        if not group_complete:
            self.budget_exhausted_target_ids.add(str(pack.get("target_pack_id", "")))
            self.diagnostic(
                "GROUP_CLAUSE_BUDGET_EXHAUSTED",
                "candidate group exceeds the clause budget and is blocked rather than silently truncated",
                severity="WARNING",
                target_pack_id=pack.get("target_pack_id"),
                omitted_clause_ids=omitted_clause_ids,
            )
        group_key = stable_hash(str(pack.get("target_pack_id", "")), strategy, clause_ids, prefix="cgroup:")
        if group_key in self._group_dedup:
            return group_key
        target_groups = [x for x in self.groups if x.get("target_pack_id") == pack.get("target_pack_id")]
        if len(target_groups) >= MAX_GROUPS_PER_TARGET:
            self.budget_exhausted_target_ids.add(str(pack.get("target_pack_id", "")))
            self.diagnostic(
                "TARGET_GROUP_BUDGET_EXHAUSTED",
                "additional candidate group suppressed by the per-target budget",
                severity="WARNING",
                target_pack_id=pack.get("target_pack_id"),
                strategy=strategy,
            )
            return None
        status = CandidateStatus.STATICALLY_ADMISSIBLE.value
        if (not group_complete) or any(self.clauses[x].get("status") != CandidateStatus.STATICALLY_ADMISSIBLE.value for x in clause_ids):
            status = CandidateStatus.BLOCKED.value
        semantic_demand_coverage = unique_preserve(
            demand_id for clause_id in clause_ids for demand_id in self.clauses[clause_id].get("supported_demand_ids", [])
        )
        if coverage_basis == "CLAUSE_SEMANTIC_SUPPORT":
            # Semantic-support groups are authoritative only to the extent that
            # their actual clauses support a compatible demand.  Ignore stale or
            # LLM-supplied explicit coverage lists.
            covered_demand_ids = semantic_demand_coverage
        elif covered_demand_ids is None:
            covered_demand_ids = semantic_demand_coverage
        if covered_completion_slot_ids is None:
            covered_completion_slot_ids = unique_preserve(
                slot_id for clause_id in clause_ids for slot_id in self.clauses[clause_id].get("covered_completion_slot_ids", [])
            )
        pack_demands = set(str(x) for x in pack.get("demand_ids", []) if str(x))
        pack_completion = set(str(x) for x in pack.get("completion_slot_ids", []) if str(x))
        covered_demand_set = set(str(x) for x in (covered_demand_ids or []) if str(x))
        covered_completion_set = set(str(x) for x in (covered_completion_slot_ids or []) if str(x))
        objective_complete = (
            pack_demands <= covered_demand_set
            and pack_completion <= covered_completion_set
        )
        group = {
            "candidate_group_id": group_key,
            "target_pack_id": str(pack.get("target_pack_id", "")),
            "target_function_id": str(pack.get("target_function_id", "")),
            "target_function": str(pack.get("target_function", "")),
            "target_entity_id": str(pack.get("target_entity_id", "")),
            "interface_slot": str(pack.get("interface_slot", "")),
            "alternative_kind": alternative_kind,
            "generation_strategy": strategy,
            "generation_channels": list(pack.get("generation_channels", ["PROOF_DEMAND"])),
            "clause_ids": clause_ids,
            "source_demand_ids": unique_preserve(source_demand_ids),
            "covered_demand_ids": unique_preserve(covered_demand_ids or []),
            "completion_slot_ids": list(pack.get("completion_slot_ids", [])),
            "covered_completion_slot_ids": unique_preserve(covered_completion_slot_ids or []),
            "coverage_basis": coverage_basis,
            "source_family_ids": unique_preserve(source_family_ids),
            "target_num_demands": len(pack.get("demand_ids", [])),
            "status": status,
            "certification_state": CertificationState.UNCERTIFIED.value,
            "hard_constraint_ids": list(pack.get("hard_constraint_ids", [])),
            "notes": list(notes),
            "group_complete": group_complete,
            "objective_complete": bool(objective_complete),
            "objective_counts": {
                "demands": len(pack_demands),
                "completion_slots": len(pack_completion),
                "covered_demands": len(covered_demand_set & pack_demands),
                "covered_completion_slots": len(covered_completion_set & pack_completion),
            },
            "metadata": dict(metadata or {}),
            "omitted_clause_ids": omitted_clause_ids,
        }
        self.groups.append(group)
        self._group_dedup.add(group_key)
        return group_key


def compose_complete_envelope_groups(
    store: CandidateStore,
    packs: Sequence[Mapping[str, Any]],
    ranked_groups: Sequence[Mapping[str, Any]],
) -> List[str]:
    """Build one additive, directly materializable envelope per objective pack.

    Coverage union across alternative groups is insufficient for full
    specification synthesis because no single group may contain all clauses
    needed by the target.  Composition is therefore deliberately conservative:
    it combines only complete, statically admissible groups whose objective
    coverage is disjoint from the already selected objective set.  This avoids
    merging competing alternatives for the same proof/completion obligation.
    """
    pack_map = {str(p.get("target_pack_id", "")): p for p in packs}
    groups_by_pack: Dict[str, List[Mapping[str, Any]]] = {}
    for group in ranked_groups:
        if (
            group.get("status") != CandidateStatus.STATICALLY_ADMISSIBLE.value
            or not group.get("group_complete", True)
        ):
            continue
        groups_by_pack.setdefault(str(group.get("target_pack_id", "")), []).append(group)

    created: List[str] = []
    for pack_id, pack in pack_map.items():
        demand_objectives = set(str(x) for x in pack.get("demand_ids", []) if str(x))
        completion_objectives = set(str(x) for x in pack.get("completion_slot_ids", []) if str(x))
        all_objectives = {("D", x) for x in demand_objectives} | {("C", x) for x in completion_objectives}
        if not all_objectives:
            continue
        candidates = groups_by_pack.get(pack_id, [])
        if any(bool(g.get("objective_complete", False)) for g in candidates):
            continue

        selected: List[Mapping[str, Any]] = []
        covered: set[tuple[str, str]] = set()
        remaining = list(candidates)
        while all_objectives - covered:
            best = None
            best_new: set[tuple[str, str]] = set()
            for group in remaining:
                objective_set = {
                    *(("D", str(x)) for x in group.get("covered_demand_ids", []) if str(x)),
                    *(("C", str(x)) for x in group.get("covered_completion_slot_ids", []) if str(x)),
                } & all_objectives
                new = objective_set - covered
                overlap = objective_set & covered
                if not new or overlap:
                    continue
                if best is None or (
                    len(new),
                    float(group.get("ranking", {}).get("score", 0.0)),
                    -len(group.get("clause_ids", [])),
                    str(group.get("candidate_group_id", "")),
                ) > (
                    len(best_new),
                    float(best.get("ranking", {}).get("score", 0.0)),
                    -len(best.get("clause_ids", [])),
                    str(best.get("candidate_group_id", "")),
                ):
                    best = group
                    best_new = new
            if best is None:
                break
            selected.append(best)
            covered.update(best_new)
            remaining = [g for g in remaining if g is not best]

        if not all_objectives <= covered or len(selected) < 2:
            continue
        clause_ids = unique_preserve(
            cid for group in selected for cid in group.get("clause_ids", []) if cid in store.clauses
        )
        covered_demands = unique_preserve(
            str(x) for group in selected for x in group.get("covered_demand_ids", []) if str(x)
        )
        covered_completion = unique_preserve(
            str(x) for group in selected for x in group.get("covered_completion_slot_ids", []) if str(x)
        )
        group_id = store.add_group(
            pack=pack,
            clause_ids=clause_ids,
            strategy="COMPOSITE_COVERAGE_ENVELOPE",
            source_demand_ids=list(pack.get("demand_ids", [])),
            source_family_ids=list(pack.get("family_ids", [])),
            alternative_kind="COMPLETE_ADDITIVE_ENVELOPE",
            covered_demand_ids=covered_demands,
            covered_completion_slot_ids=covered_completion,
            coverage_basis="COMPOSED_DISJOINT_OBJECTIVE_COVERAGE",
            notes=[
                "Additive composition of complementary admissible groups; all clauses remain uncertified until Stage E."
            ],
            metadata={
                "constituent_group_ids": [str(g.get("candidate_group_id", "")) for g in selected],
                "composition_policy": "DISJOINT_OBJECTIVE_ADDITIVE_V1",
            },
        )
        if group_id:
            created.append(group_id)
    return created


class PureModelLibrary:
    """Deterministic pure return expressions used only for call inlining."""

    def __init__(self, inputs: StageDInputs, semantics: SemanticRefinement):
        self.inputs = inputs
        self.semantics = semantics
        self.models: Dict[str, Dict[str, Any]] = {}
        # Exact scalar summaries for monotone early-exit scans.  They are kept
        # separately because the quantified witness/history facts are useful
        # both for call inlining and for direct function contracts.
        self.scan_models: Dict[str, Dict[str, Any]] = {}
        self.aggregate_models: Dict[str, Dict[str, Any]] = {}
        self._build()
        self._build_aggregate_models()

    def _build(self) -> None:
        for function_id, summary in self.inputs.function_summaries.items():
            function = self.inputs.functions.get(function_id, {})
            name = str(function.get("name") or function.get("function") or "")
            if not name or not self.semantics.effect_closed(function_id):
                continue
            writes = list(summary.get("transitive_write_expressions", []) or summary.get("effect_write_expressions", []) or [])
            if writes:
                continue
            cases = list(summary.get("return_cases", []))
            if not cases:
                continue
            context = self.inputs.types.clone_for_function(function_id)
            scan_model = self._project_early_exit_scan_model(function_id, summary, context)
            expression = clone_ast(scan_model["expression"]) if scan_model is not None else self._cases_to_expression(cases, context)
            if expression is None or any(x.get("node") == "UNSUPPORTED" for x in walk_ast(expression)):
                expression = self._project_two_branch_local_model(function_id, summary, context)
            if expression is None or any(x.get("node") == "UNSUPPORTED" for x in walk_ast(expression)):
                expression = self._project_single_exit_local_model(function_id, summary, context)
            if expression is None or any(x.get("node") == "UNSUPPORTED" for x in walk_ast(expression)):
                continue
            call_names = {
                str(x.get("callee", {}).get("name", ""))
                for x in walk_ast(expression)
                if x.get("node") == "CALL" and isinstance(x.get("callee"), Mapping)
            }
            noncallee_symbols = set(free_symbols(expression)) - call_names
            if not noncallee_symbols <= context.allowed_interface_symbols():
                projected = self._project_two_branch_local_model(function_id, summary, context)
                if projected is None:
                    projected = self._project_single_exit_local_model(function_id, summary, context)
                if projected is None:
                    continue
                expression = projected
                call_names = {
                    str(x.get("callee", {}).get("name", ""))
                    for x in walk_ast(expression)
                    if x.get("node") == "CALL" and isinstance(x.get("callee"), Mapping)
                }
                noncallee_symbols = set(free_symbols(expression)) - call_names
                if not noncallee_symbols <= context.allowed_interface_symbols():
                    continue
            self.models[name] = {
                "function_id": function_id,
                "parameters": [str(x.get("name", "")) for x in function.get("parameters", [])],
                "expression": expression,
                "source_fact_ids": [str(x.get("return_fact_id", "")) for x in cases if x.get("return_fact_id")],
                "confidence": str(summary.get("summary_confidence", "MEDIUM")),
            }
            if scan_model is not None:
                self.scan_models[name] = scan_model
        # Object-like preprocessor aliases may name a function model (for
        # example a precision-selecting API alias).  Reuse the target model
        # without introducing a benchmark-specific rule.
        for alias, target in self.inputs.stage_b.get("program_index", {}).get("preprocessor_aliases", {}).items():
            if str(target) in self.models and str(alias) not in self.models:
                self.models[str(alias)] = copy.deepcopy(self.models[str(target)])
                self.models[str(alias)]["alias_of"] = str(target)

        # Inline simple pure models into other models to a fixed point.  This
        # keeps emitted ACSL free of C calls without using benchmark names.
        for _ in range(MAX_INLINE_DEPTH):
            changed = False
            for name, model in list(self.models.items()):
                function_id = str(model.get("function_id", ""))
                context = self.inputs.types.clone_for_function(function_id)
                updated, used, blocked = inline_calls(model["expression"], self.models, context, max_depth=MAX_INLINE_DEPTH)
                if not blocked and canonical_json(updated) != canonical_json(model["expression"]):
                    model["expression"] = updated
                    model["inlined_model_names"] = unique_preserve(model.get("inlined_model_names", []) + used)
                    changed = True
            if not changed:
                break

        # A model is usable in ACSL only after every internal C call has been
        # eliminated.  Keep the construction fixed point permissive enough to
        # compose wrappers, then fail closed here for unresolved/recursive calls.
        for name, model in list(self.models.items()):
            function_id = str(model.get("function_id", ""))
            context = self.inputs.types.clone_for_function(function_id)
            expression = model.get("expression", {})
            if contains_node(expression, "CALL") or not set(free_symbols(expression)) <= context.allowed_interface_symbols():
                self.models.pop(name, None)

        for name in list(self.scan_models):
            if name not in self.models:
                self.scan_models.pop(name, None)

    def _build_aggregate_models(self) -> None:
        """Recover complete field models for pure aggregate-return functions.

        This is the aggregate analogue of scalar pure-model composition.  It
        understands complete compound literals, local aggregate field assembly,
        and wrappers returning another already-modeled aggregate constructor.
        Only source-proven pure/effect-closed functions are admitted.
        """
        unresolved: Dict[str, Tuple[str, Mapping[str, Any], FunctionTypeContext]] = {}
        for function_id, summary in self.inputs.function_summaries.items():
            function = self.inputs.functions.get(function_id, {})
            name = str(function.get("name") or function.get("function") or "")
            if not name or not self.semantics.effect_closed(function_id):
                continue
            context = self.inputs.types.clone_for_function(function_id)
            aggregate = _ctype_aggregate_name(context.return_type)
            if not aggregate or aggregate not in self.inputs.types.aggregates:
                continue
            external_writes = list(summary.get("abstract_effect_write_expressions", []) or summary.get("effect_write_expressions", []) or [])
            if external_writes:
                continue
            model = self._aggregate_model_once(function_id, summary, context)
            if model is not None:
                self.aggregate_models[name] = model
            else:
                unresolved[name] = (function_id, summary, context)

        # Wrapper composition can depend on source order, so close to a bounded
        # fixed point independent of declaration ordering.
        for _ in range(MAX_INLINE_DEPTH):
            changed = False
            for name, (function_id, summary, context) in list(unresolved.items()):
                model = self._aggregate_model_once(function_id, summary, context)
                if model is not None:
                    self.aggregate_models[name] = model
                    unresolved.pop(name, None)
                    changed = True
            if not changed:
                break

    @staticmethod
    def _fact_order(fact: Mapping[str, Any]) -> int:
        raw = fact.get("raw", {}) or {}
        return int(raw.get("function_local_token_index", raw.get("token_index", 0)) or 0)

    def _aggregate_model_once(
        self,
        function_id: str,
        summary: Mapping[str, Any],
        context: FunctionTypeContext,
    ) -> Optional[Dict[str, Any]]:
        for local in summary.get("local_symbols", []) or []:
            local = str(local)
            if local and context.type_of(local).kind == "UNKNOWN":
                context.add_local(local, unknown_type(local))
        local_names = set(context.symbols) - context.allowed_interface_symbols()
        facts = sorted(
            self.inputs.facts_by_function.get(function_id, []),
            key=lambda x: (self._fact_order(x), int(x.get("original_line", 0) or 0), str(x.get("entity_id", ""))),
        )
        returns = [x for x in facts if str(x.get("fact_type", "")) == "RETURN"]
        if len(returns) != 1:
            return None
        ret = returns[0]
        ret_order = self._fact_order(ret)
        return_text = self.semantics.normalize_expression(ret.get("value") or ret.get("expression") or "")
        fields_text = compound_literal_field_texts(return_text, context.return_type, self.inputs.types)
        if fields_text is not None:
            field_values: Dict[str, Dict[str, Any]] = {}
            for field, rhs_text in fields_text:
                rhs = parse_expression(self.semantics.normalize_expression(rhs_text), context)
                if contains_node(rhs, "UNSUPPORTED"):
                    return None
                field_values[field] = rhs
            return self._finalize_aggregate_model(function_id, context, field_values)

        local_values: Dict[str, Dict[str, Any]] = {}
        pending: Dict[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
        local_fields: Dict[str, Dict[str, Any]] = {}

        def subst(expr: Mapping[str, Any]) -> Dict[str, Any]:
            result = clone_ast(expr)
            for _ in range(8):
                updated = substitute_symbols(result, local_values)
                if canonical_json(updated) == canonical_json(result):
                    return updated
                result = updated
            return result

        for fact in facts:
            order = self._fact_order(fact)
            if order >= ret_order:
                break
            if str(fact.get("fact_type", "")) != "WRITE":
                continue
            controls = list(fact.get("control_context", []) or [])
            if any(str(x.get("control_type", "")).upper() in {"FOR", "WHILE", "DO", "DO_WHILE"} for x in controls):
                return None
            target_text = normalize_declared_lvalue_target(str(fact.get("target", "") or "").strip())
            value = subst(parse_expression(self.semantics.normalize_expression(fact.get("value") or fact.get("expression") or ""), context))
            if contains_node(value, "UNSUPPORTED"):
                return None
            target_ast = parse_expression(target_text, context)
            root = _interface_root(target_ast)
            paths = list(fact.get("path_predicates", []) or [])
            guard: Optional[Dict[str, Any]] = None
            for path in paths:
                current = subst(parse_expression(self.semantics.normalize_expression(path), context))
                guard = current if guard is None else _make_binary("&&", guard, current, bool_type())
            if target_ast.get("node") == "SYMBOL" and root in local_names:
                _assign_symbolic_cell(local_values, pending, root, value, guard)
            elif root in local_names and is_memory_access(_unwrap_paren(target_ast)):
                key = render_expression(_unwrap_paren(target_ast))
                if guard is not None:
                    # Aggregate field assembly under paths is handled by the
                    # scalar/return projection route, not guessed as a total
                    # constructor model.
                    return None
                local_fields[key] = value

        _close_pending_partitions(local_values, pending)
        raw_return_ast = subst(parse_expression(return_text, context))
        if raw_return_ast.get("node") == "SYMBOL":
            root = str(raw_return_ast.get("name", ""))
            # Field-wise aggregate knowledge is useful even when the C type is
            # a union/anonymous-struct view and not every syntactic field name
            # is assigned independently.  Retain every exact field written on
            # the returned object; the model carries an explicit completeness
            # flag and callers may project only the fields actually modeled.
            # This is strictly weaker than inventing values for unmodeled
            # fields, and enables generic constructor-wrapper composition.
            expected_fields = set(
                self.inputs.types.aggregates.get(_ctype_aggregate_name(context.return_type), {})
            )
            field_values: Dict[str, Dict[str, Any]] = {}
            prefix = f"{root}."
            for key, value in local_fields.items():
                if not key.startswith(prefix):
                    continue
                field = key[len(prefix):]
                if field in expected_fields and field and "." not in field and "->" not in field and "[" not in field:
                    field_values[field] = subst(value)
            if field_values:
                return self._finalize_aggregate_model(function_id, context, field_values)
            return None

        # Wrapper/constructor call after local scalar/alias substitution.
        call = _unwrap_paren(raw_return_ast)
        if call.get("node") != "CALL":
            return None
        callee = call.get("callee", {})
        callee_name = str(callee.get("name", "")) if isinstance(callee, Mapping) else ""
        callee_model = self.aggregate_models.get(callee_name)
        if not callee_model:
            return None
        args = [subst(x) for x in call.get("arguments", [])]
        params = list(callee_model.get("parameters", []))
        if len(args) != len(params):
            return None
        mapping = dict(zip(params, args))
        field_values = {
            field: substitute_symbols(expr, mapping)
            for field, expr in callee_model.get("fields", {}).items()
        }
        return self._finalize_aggregate_model(function_id, context, field_values)

    def _finalize_aggregate_model(
        self,
        function_id: str,
        context: FunctionTypeContext,
        field_values: Mapping[str, Mapping[str, Any]],
    ) -> Optional[Dict[str, Any]]:
        finalized: Dict[str, Dict[str, Any]] = {}
        used_all: List[str] = []
        for field, raw in field_values.items():
            expr, used, blocked = inline_calls(raw, self.models, context, max_depth=MAX_INLINE_DEPTH)
            if blocked or contains_node(expr, "CALL") or contains_node(expr, "UNSUPPORTED"):
                return None
            if not set(free_symbols(expr)) <= context.allowed_interface_symbols():
                return None
            finalized[str(field)] = expr
            used_all.extend(used)
        expected = set(self.inputs.types.aggregates.get(_ctype_aggregate_name(context.return_type), {}))
        if not expected or not finalized or not set(finalized) <= expected:
            return None
        function = self.inputs.functions.get(function_id, {})
        return {
            "function_id": function_id,
            "parameters": [str(x.get("name", "")) for x in function.get("parameters", [])],
            "fields": finalized,
            "field_model_complete": set(finalized) == expected,
            "modeled_fields": sorted(finalized),
            "inlined_model_names": unique_preserve(used_all),
        }

    def instantiate_aggregate_call(
        self,
        expression: Mapping[str, Any],
        context: FunctionTypeContext,
    ) -> Optional[Dict[str, Dict[str, Any]]]:
        call = _unwrap_paren(expression)
        if call.get("node") != "CALL":
            return None
        callee = call.get("callee", {})
        callee_name = str(callee.get("name", "")) if isinstance(callee, Mapping) else ""
        model = self.aggregate_models.get(callee_name)
        if not model:
            return None
        args = list(call.get("arguments", []))
        params = list(model.get("parameters", []))
        if len(args) != len(params):
            return None
        mapping = dict(zip(params, args))
        result: Dict[str, Dict[str, Any]] = {}
        for field, raw in model.get("fields", {}).items():
            expr = substitute_symbols(raw, mapping)
            expr, _used, blocked = inline_calls(expr, self.models, context, max_depth=MAX_INLINE_DEPTH)
            if blocked or contains_node(expr, "CALL") or contains_node(expr, "UNSUPPORTED"):
                return None
            result[str(field)] = expr
        return result

    def _project_two_branch_local_model(
        self,
        function_id: str,
        summary: Mapping[str, Any],
        context: FunctionTypeContext,
    ) -> Optional[Dict[str, Any]]:
        """Close a pure two-way helper into one conditional expression.

        This bounded model covers the common pure-helper shape where a few
        unconditional locals are computed from interface inputs and an if/else
        chooses between two return expressions.  The return guards must become
        syntactic complements after local substitution; loops and guarded local
        definitions are rejected rather than symbolically guessed.
        """
        cases = list(summary.get("return_cases", []) or [])
        if len(cases) != 2 or not bool(summary.get("local_control_model_complete", True)):
            return None
        for name in summary.get("local_symbols", []) or []:
            name = str(name)
            if name and context.type_of(name).kind == "UNKNOWN":
                context.add_local(name, unknown_type(name))
        local_names = set(context.symbols) - context.allowed_interface_symbols()
        if not local_names:
            return None
        facts = sorted(
            self.inputs.facts_by_function.get(function_id, []),
            key=lambda x: (
                int((x.get("raw", {}) or {}).get("function_local_token_index", (x.get("raw", {}) or {}).get("token_index", 0)) or 0),
                int(x.get("original_line", 0) or 0),
                str(x.get("entity_id", "")),
            ),
        )
        return_orders = [
            int((x.get("raw", {}) or {}).get("function_local_token_index", (x.get("raw", {}) or {}).get("token_index", 0)) or 0)
            for x in facts if str(x.get("fact_type", "")) == "RETURN"
        ]
        if len(return_orders) != 2:
            return None
        first_return_order = min(return_orders)
        values: Dict[str, Dict[str, Any]] = {}

        def subst(expr: Mapping[str, Any]) -> Dict[str, Any]:
            result = clone_ast(expr)
            for _ in range(8):
                updated = substitute_symbols(result, values)
                if canonical_json(updated) == canonical_json(result):
                    return updated
                result = updated
            return result

        for fact in facts:
            order = int((fact.get("raw", {}) or {}).get("function_local_token_index", (fact.get("raw", {}) or {}).get("token_index", 0)) or 0)
            if order >= first_return_order:
                break
            if str(fact.get("fact_type", "")) != "WRITE":
                continue
            controls = list(fact.get("control_context", []) or [])
            paths = list(fact.get("path_predicates", []) or [])
            one_path = str(fact.get("path_predicate", "") or "").strip()
            if controls or paths or (one_path and one_path not in {"1", "true", "\\true"}):
                continue
            target = str(fact.get("target", "") or "").strip()
            if target not in local_names:
                continue
            if str(fact.get("operator", "=") or "=") != "=":
                return None
            value = subst(parse_expression(
                self.semantics.normalize_expression(fact.get("value") or fact.get("expression") or ""),
                context,
            ))
            if contains_node(value, "UNSUPPORTED"):
                return None
            values[target] = value

        normalized: List[Tuple[Dict[str, Any], Dict[str, Any]]] = []
        for case in sorted(cases, key=lambda x: (int(x.get("original_line", 0) or 0), str(x.get("return_fact_id", "")))):
            value = subst(parse_expression(self.semantics.normalize_expression(case.get("expression", "")), context))
            guard_text = self.semantics.normalize_expression(case.get("path_predicate", "1") or "1")
            guard = subst(parse_expression(guard_text, context))
            if contains_node(value, "UNSUPPORTED") or contains_node(guard, "UNSUPPORTED"):
                return None
            if (set(free_symbols(value)) | set(free_symbols(guard))) & local_names:
                return None
            normalized.append((guard, value))
        if not _guards_are_complements(normalized[0][0], normalized[1][0]):
            return None
        return node(
            "CONDITIONAL",
            node_type(normalized[0][1]),
            condition=normalized[0][0],
            then_expression=normalized[0][1],
            else_expression=normalized[1][1],
        )

    def _project_early_exit_scan_model(
        self,
        function_id: str,
        summary: Mapping[str, Any],
        context: FunctionTypeContext,
    ) -> Optional[Dict[str, Any]]:
        """Build an exact model for one monotone early-exit scan.

        Sound source pattern: one structured loop walks an exact scalar interval
        by a unit step; one IF inside that loop returns a scalar ``hit`` value
        when predicate ``P(i)`` holds; one final fall-through return yields a
        distinct ``miss`` value. Unsupported control/state fails closed.
        """
        if not bool(summary.get("local_control_model_complete", True)) or not bool(summary.get("transitive_control_model_complete", True)):
            return None
        loops = [loop for loop in self.inputs.loops.values() if str(loop.get("function_id", "")) == function_id]
        if len(loops) != 1:
            return None
        loop = loops[0]
        dimensions = list(loop.get("progress_dimensions", []) or [])
        if len(dimensions) != 1:
            return None
        dim = dimensions[0]
        variable = str(dim.get("variable", "") or "")
        initial_text = str(dim.get("initializer_expression", "") or "")
        bound_text = str(dim.get("bound_expression", "") or "")
        direction = str(dim.get("step_direction", "") or "").upper()
        magnitude = str(dim.get("step_magnitude", "1") or "1")
        relation = str(dim.get("guard_relation", dim.get("source_guard_relation", "")) or "")
        if not variable or not initial_text or not bound_text or magnitude not in {"1", "+1"}:
            return None
        if direction not in {"INCREASE", "INCREASING", "DECREASE", "DECREASING"}:
            return None
        if relation not in {"<", "<=", ">", ">="}:
            return None

        cases = sorted(
            list(summary.get("return_cases", []) or []),
            key=lambda x: (int(x.get("original_line", 0) or 0), str(x.get("return_fact_id", ""))),
        )
        if len(cases) != 2:
            return None
        unconditional = [x for x in cases if str(x.get("path_predicate", "1") or "1").strip() in {"1", "true", "\\true"}]
        guarded = [x for x in cases if x not in unconditional]
        if len(unconditional) != 1 or len(guarded) != 1:
            return None
        hit_case, miss_case = guarded[0], unconditional[0]
        loop_start = int(loop.get("original_line", 0) or 0)
        loop_end = int(loop.get("original_end_line", 0) or loop.get("end_line", 0) or 0)
        hit_line = int(hit_case.get("original_line", 0) or 0)
        miss_line = int(miss_case.get("original_line", 0) or 0)
        if not (loop_start <= hit_line <= loop_end and miss_line > loop_end):
            return None

        controls = list(hit_case.get("control_context", []) or [])
        loop_controls = [x for x in controls if str(x.get("control_type", "")).upper() in {"FOR", "WHILE", "DO", "DO_WHILE"}]
        nonloop_controls = [x for x in controls if x not in loop_controls]
        if_controls = [x for x in nonloop_controls if str(x.get("control_type", "")).upper() == "IF" and str(x.get("branch", "")).upper() == "THEN"]
        # A scan witness must be tested on every visited index. Nested/extra
        # branch context could mean some indices skip the predicate entirely.
        if len(loop_controls) != 1 or len(nonloop_controls) != 1 or len(if_controls) != 1:
            return None
        predicate_text = str(if_controls[0].get("predicate") or if_controls[0].get("condition") or "").strip()
        if not predicate_text:
            return None
        source_lines = self.inputs.source_text.splitlines()
        loop_text = "\n".join(source_lines[max(0, loop_start - 1):min(loop_end, len(source_lines))])
        # Tolerate a lexically dead ``break`` immediately following the early
        # return (a pattern found in defensive C), but reject live skip/transfer
        # constructs that would invalidate the exact scan-domain argument.
        transfer_view = re.sub(r"\breturn\b[^;]*;\s*break\s*;", "return;", loop_text, flags=re.S)
        if re.search(r"\b(?:continue|goto|break)\b", transfer_view):
            return None

        predicate = parse_expression(self.semantics.normalize_expression(predicate_text), context)
        if contains_node(predicate, "UNSUPPORTED") or contains_node(predicate, "CALL"):
            return None
        local_names = set(str(x) for x in summary.get("local_symbols", []) or [])
        if (set(free_symbols(predicate)) - {variable}) & local_names:
            return None

        hit = parse_expression(self.semantics.normalize_expression(hit_case.get("expression", "")), context)
        miss = parse_expression(self.semantics.normalize_expression(miss_case.get("expression", "")), context)
        if contains_node(hit, "UNSUPPORTED") or contains_node(miss, "UNSUPPORTED"):
            return None
        if set(free_symbols(hit)) & local_names or set(free_symbols(miss)) & local_names:
            return None
        if canonical_json(hit) == canonical_json(miss):
            return None

        init_ast = parse_expression(self.semantics.normalize_expression(initial_text), context)
        bound_ast = parse_expression(self.semantics.normalize_expression(bound_text), context)
        if any(contains_node(x, "UNSUPPORTED") or contains_node(x, "CALL") for x in (init_ast, bound_ast)):
            return None
        if (set(free_symbols(init_ast)) | set(free_symbols(bound_ast))) & local_names:
            return None

        qname = "__abds_scan_result_k"
        qnode = node("SYMBOL", integer_type("integer", "HIGH"), name=qname)
        pred_k = substitute_symbols(predicate, {variable: qnode})
        if direction.startswith("INCREAS"):
            lower = _make_binary("<=", init_ast, qnode, bool_type())
            upper = _make_binary("<=" if relation == "<=" else "<", qnode, bound_ast, bool_type())
        else:
            lower = _make_binary("<=" if relation == ">=" else "<", bound_ast, qnode, bool_type())
            upper = _make_binary("<=", qnode, init_ast, bool_type())
        domain = _make_binary("&&", lower, upper, bool_type())
        exists_body = _make_binary("&&", domain, pred_k, bool_type())
        exists_hit = node(
            "QUANTIFIER", bool_type(), quantifier="\\exists",
            variable=qname, variable_type=integer_type("integer", "HIGH").to_dict(), body=exists_body,
        )
        no_hit_body = _make_binary("==>", domain, _negate_guard(pred_k), bool_type())
        forall_no_hit = node(
            "QUANTIFIER", bool_type(), quantifier="\\forall",
            variable=qname, variable_type=integer_type("integer", "HIGH").to_dict(), body=no_hit_body,
        )
        expression = node(
            "CONDITIONAL", node_type(hit), condition=exists_hit,
            then_expression=hit, else_expression=miss,
        )
        if not set(free_symbols(expression)) <= context.allowed_interface_symbols() | {qname}:
            return None
        return {
            "expression": expression,
            "exists_hit": exists_hit,
            "forall_no_hit": forall_no_hit,
            "hit_value": hit,
            "miss_value": miss,
            "predicate": predicate,
            "induction_variable": variable,
            "loop_id": str(loop.get("entity_id", "")),
            "source_fact_ids": unique_preserve([
                str(hit_case.get("return_fact_id", "")), str(miss_case.get("return_fact_id", ""))
            ]),
        }


    def _project_single_exit_local_model(
        self,
        function_id: str,
        summary: Mapping[str, Any],
        context: FunctionTypeContext,
    ) -> Optional[Dict[str, Any]]:
        """Close straight-line/branch-join locals in one pure scalar return model.

        Loop-carried local writes are rejected: a single Stage-B body fact does
        not denote the loop fixed point.  Calls may remain temporarily and are
        eliminated by the existing pure-model fixed point below.
        """
        for name in summary.get("local_symbols", []) or []:
            name = str(name)
            if name and context.type_of(name).kind == "UNKNOWN":
                context.add_local(name, unknown_type(name))
        local_names = set(context.symbols) - context.allowed_interface_symbols()
        facts = sorted(
            self.inputs.facts_by_function.get(function_id, []),
            key=lambda x: (
                int((x.get("raw", {}) or {}).get("function_local_token_index", (x.get("raw", {}) or {}).get("token_index", 0)) or 0),
                int(x.get("original_line", 0) or 0),
                str(x.get("entity_id", "")),
            ),
        )
        returns = [x for x in facts if str(x.get("fact_type", "")) == "RETURN"]
        if len(returns) != 1:
            return None
        ret = returns[0]
        ret_order = int((ret.get("raw", {}) or {}).get("function_local_token_index", (ret.get("raw", {}) or {}).get("token_index", 0)) or 0)
        raw_return = self.semantics.normalize_expression(ret.get("value") or ret.get("expression") or "")
        return_ast = parse_expression(raw_return, context)
        returned_locals = set(free_symbols(return_ast)) & local_names
        if returned_locals:
            relevant_writes = [
                fact for fact in facts
                if str(fact.get("fact_type", "")) == "WRITE"
                and str(fact.get("target", "")).strip() in returned_locals
                and int((fact.get("raw", {}) or {}).get("function_local_token_index", (fact.get("raw", {}) or {}).get("token_index", 0)) or 0) < ret_order
            ]
            if len(relevant_writes) > 1:
                guarded = []
                for fact in relevant_writes:
                    paths = list(fact.get("path_predicates", []) or [])
                    if not paths:
                        one = str(fact.get("path_predicate", "") or "").strip()
                        paths = [one] if one and one not in {"1", "true", "\\true"} else []
                    guarded.append(bool(paths))
                # Mixed path-aware/path-free duplicates are not a proof of a
                # straight-line overwrite.  They arise in some frontend views
                # and previously let one branch value become unconditional.
                if any(guarded) and not all(guarded):
                    return None
        values: Dict[str, Dict[str, Any]] = {}
        pending: Dict[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}

        def substitute_local(expr: Mapping[str, Any]) -> Dict[str, Any]:
            result = clone_ast(expr)
            for _ in range(8):
                updated = substitute_symbols(result, values)
                if canonical_json(updated) == canonical_json(result):
                    return updated
                result = updated
            return result

        for fact in facts:
            order = int((fact.get("raw", {}) or {}).get("function_local_token_index", (fact.get("raw", {}) or {}).get("token_index", 0)) or 0)
            if order >= ret_order:
                break
            if str(fact.get("fact_type", "")) != "WRITE":
                continue
            controls = list(fact.get("control_context", []) or [])
            if any(str(x.get("control_type", "")).upper() in {"FOR", "WHILE", "DO", "DO_WHILE"} for x in controls):
                continue
            target_text = str(fact.get("target", "") or "").strip()
            if target_text not in local_names:
                continue
            value_text = self.semantics.normalize_expression(fact.get("value") or fact.get("expression") or "")
            value = substitute_local(parse_expression(value_text, context))
            if contains_node(value, "UNSUPPORTED"):
                continue
            paths = list(fact.get("path_predicates", []) or [])
            if not paths:
                one = str(fact.get("path_predicate", "") or "").strip()
                if one and one not in {"1", "true", "\\true"}:
                    paths = [one]
            guard: Optional[Dict[str, Any]] = None
            path_ok = True
            for path in paths:
                current = substitute_local(parse_expression(self.semantics.normalize_expression(path), context))
                if contains_node(current, "UNSUPPORTED"):
                    path_ok = False
                    break
                guard = current if guard is None else _make_binary("&&", guard, current, bool_type())
            if not path_ok:
                continue
            operator = str(fact.get("operator", "=") or "=")
            if operator in {"+=", "-=", "*=", "/=", "%="}:
                previous = values.get(target_text)
                if previous is None:
                    continue
                value = _make_binary(operator[0], previous, value, node_type(value))
            _assign_symbolic_cell(values, pending, target_text, value, guard)

        _close_pending_partitions(values, pending)
        expression = substitute_local(parse_expression(raw_return, context))
        if contains_node(expression, "UNSUPPORTED"):
            return None
        if set(free_symbols(expression)) & local_names:
            return None
        return expression


    def _cases_to_expression(self, cases: Sequence[Mapping[str, Any]], context: FunctionTypeContext) -> Optional[Dict[str, Any]]:
        normalized = []
        for case in sorted(cases, key=lambda x: (int(x.get("original_line", 0) or 0), str(x.get("return_fact_id", "")))):
            value = parse_expression(self.semantics.normalize_expression(case.get("expression", "")), context)
            path = self.semantics.normalize_expression(case.get("path_predicate", "1") or "1")
            normalized.append((path, value))
        if len(normalized) == 1 and normalized[0][0] in {"1", "true", "\\true"}:
            return normalized[0][1]
        # A final unconditional return permits exact nested conditional lifting.
        if normalized and normalized[-1][0] in {"1", "true", "\\true"}:
            result = normalized[-1][1]
            for path, value in reversed(normalized[:-1]):
                condition = parse_expression(self.semantics.normalize_expression(path), context)
                result = node("CONDITIONAL", node_type(value), condition=condition, then_expression=value, else_expression=result)
            return result
        return None


def _make_binary(operator: str, left: Mapping[str, Any], right: Mapping[str, Any], result_type: Optional[CType] = None) -> Dict[str, Any]:
    if result_type is None:
        result_type = bool_type() if operator in {"==", "!=", "<", "<=", ">", ">=", "&&", "||", "==>"} else node_type(left)
    return node("BINARY", result_type, operator=operator, left=clone_ast(left), right=clone_ast(right))


def _result_node(context: FunctionTypeContext) -> Dict[str, Any]:
    return node("RESULT", context.return_type)


def _semantic_transition_key(item: Mapping[str, Any]) -> Tuple[Any, ...]:
    return (
        str(item.get("source_relation_id", "") or item.get("relation_id", "")),
        str(item.get("fact_type", "")),
        int(item.get("source_order", 0) or 0),
        str(item.get("target", "")),
        str(item.get("value", "") or item.get("expression", "")),
        tuple(str(x) for x in item.get("path_predicates", []) or []),
        str(item.get("origin", "")),
    )


def _unique_semantic_transitions(pack: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    """Collapse duplicate views of the same Stage-B source relation.

    Stage-D completion packets can contain both a completion copy and the
    Stage-C transition copy of one source fact.  Source-order symbolic execution
    must see that write/return once, otherwise branch partitions become falsely
    overlapping and duplicate returns look like distinct control-flow exits.
    """
    chosen: Dict[Tuple[Any, ...], Mapping[str, Any]] = {}
    for item in pack.get("semantic_transitions", []) or []:
        key = _semantic_transition_key(item)
        current = chosen.get(key)
        if current is None or len(item.get("control_context", []) or []) > len(current.get("control_context", []) or []):
            chosen[key] = item
    return sorted(
        chosen.values(),
        key=lambda x: (int(x.get("source_order", 0) or 0), int(x.get("original_line", 0) or 0), str(x.get("transition_id", ""))),
    )


def _direct_return_transitions(pack: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    return [
        x for x in _unique_semantic_transitions(pack)
        if x.get("fact_type") == "RETURN" and x.get("origin") == "DIRECT_BODY_FACT"
    ]


def _all_write_transitions(pack: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    return [x for x in _unique_semantic_transitions(pack) if x.get("fact_type") == "WRITE"]


_SIMPLE_UPDATE_LVALUE = r"[A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*)*"
_PREFIX_UPDATE_RE = re.compile(rf"(?P<op>\+\+|--)\s*(?P<lv>{_SIMPLE_UPDATE_LVALUE})")
_POSTFIX_UPDATE_RE = re.compile(rf"(?P<lv>{_SIMPLE_UPDATE_LVALUE})\s*(?P<op>\+\+|--)")


def _embedded_update_match(text: str) -> Optional[Tuple[re.Match[str], str]]:
    """Return one unambiguous scalar/field ++/-- occurrence.

    The bounded rule intentionally excludes indexed update operands and multiple
    updates in one full expression.  Those cases have sequencing/alias details
    that belong in Stage B or Stage E rather than being guessed here.
    """
    value = str(text or "")
    found: List[Tuple[re.Match[str], str]] = []
    for match in _PREFIX_UPDATE_RE.finditer(value):
        found.append((match, "PREFIX"))
    for match in _POSTFIX_UPDATE_RE.finditer(value):
        # Do not double-count the lvalue that is part of a prefix match.
        if any(not (match.end() <= other.start() or match.start() >= other.end()) for other, _ in found):
            continue
        found.append((match, "POSTFIX"))
    return found[0] if len(found) == 1 else None


def _expand_embedded_write_updates(pack: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    """Expose one embedded prefix/postfix update as source-order WRITE events.

    Examples accepted by this rule include ``stack[++top] = v`` and
    ``*out = stack[top--]``.  Prefix updates are sequenced before the enclosing
    Stage-B write; postfix updates are sequenced after it.  The enclosing text
    is normalized by replacing the update expression with its lvalue.  If more
    than one embedded update is present, or if the updated lvalue is also the
    direct assignment target, the transition is left untouched and therefore
    remains fail-closed at normal Typed-IR admission.
    """
    raw = sorted(
        _all_write_transitions(pack),
        key=lambda x: (
            int(x.get("source_order", 0) or 0),
            int(x.get("original_line", 0) or 0),
            str(x.get("transition_id", "")),
        ),
    )
    result: List[Mapping[str, Any]] = []
    for transition in raw:
        target_text = str(transition.get("target", "") or "")
        value_text = str(transition.get("value", "") or "")
        matches: List[Tuple[str, re.Match[str], str]] = []
        for field, text in (("target", target_text), ("value", value_text)):
            found = _embedded_update_match(text)
            if found is not None:
                matches.append((field, found[0], found[1]))
        if len(matches) != 1:
            item = dict(transition)
            item["_stage_d_order"] = (int(transition.get("source_order", 0) or 0), 1)
            result.append(item)
            continue
        field, match, phase = matches[0]
        lvalue = str(match.group("lv"))
        operator = str(match.group("op"))
        # Avoid attempting to define the semantics of undefined/ambiguous forms
        # such as ``i = i++`` inside this representation layer.
        direct_target = re.sub(r"\s+", "", target_text)
        if direct_target == re.sub(r"\s+", "", lvalue):
            item = dict(transition)
            item["_stage_d_order"] = (int(transition.get("source_order", 0) or 0), 1)
            result.append(item)
            continue
        normalized_text = (target_text if field == "target" else value_text)
        normalized_text = normalized_text[:match.start()] + lvalue + normalized_text[match.end():]
        main = dict(transition)
        main[field] = normalized_text
        main["_stage_d_embedded_update"] = {
            "lvalue": lvalue, "operator": operator, "phase": phase,
            "original_text": str(transition.get(field, "") or ""),
        }
        base_order = int(transition.get("source_order", 0) or 0)
        main["_stage_d_order"] = (base_order, 1)
        synthetic = dict(transition)
        synthetic.update({
            "transition_id": f"{transition.get('transition_id', '')}:stageD:{phase.lower()}:{lvalue}:{operator}",
            "origin": "STAGE_D_EMBEDDED_C_UPDATE_NORMALIZATION",
            "fact_type": "WRITE",
            "target": lvalue,
            "value": "1",
            "operator": "+=" if operator == "++" else "-=",
            "expression": f"{lvalue}{operator}" if phase == "POSTFIX" else f"{operator}{lvalue}",
            "_stage_d_synthetic_update": True,
            "_stage_d_order": (base_order, 0 if phase == "PREFIX" else 2),
        })
        if phase == "PREFIX":
            result.extend([synthetic, main])
        else:
            result.extend([main, synthetic])
    result.sort(key=lambda x: (
        tuple(x.get("_stage_d_order", (int(x.get("source_order", 0) or 0), 1))),
        int(x.get("original_line", 0) or 0),
        str(x.get("transition_id", "")),
    ))
    return result


def _effective_path_predicates(pack: Mapping[str, Any], transition: Mapping[str, Any]) -> List[str]:
    """Recover a fail-closed fall-through guard after earlier guarded returns.

    Stage B direct facts may leave a later fall-through RETURN/WRITE with path=1
    after an early return.  When the local/transitive control model is complete,
    the complement of all earlier guarded direct returns is the exact residual
    execution condition for that later statement.
    """
    explicit = [str(x) for x in transition.get("path_predicates", []) or [] if str(x) not in {"", "1", "true", "\\true"}]
    if explicit:
        return explicit
    summary = pack.get("function_summary", {})
    if not bool(summary.get("local_control_model_complete", True)) or not bool(summary.get("transitive_control_model_complete", True)):
        return []
    order = int(transition.get("source_order", 0) or 0)
    prior: List[str] = []
    for item in pack.get("semantic_transitions", []) or []:
        if item.get("fact_type") != "RETURN" or item.get("origin") != "DIRECT_BODY_FACT":
            continue
        if int(item.get("source_order", 0) or 0) >= order:
            continue
        paths = [str(x) for x in item.get("path_predicates", []) or [] if str(x) not in {"", "1", "true", "\\true"}]
        if paths:
            prior.append("(" + ")&&(".join(paths) + ")")
    if not prior:
        return []
    return ["!(" + "||".join(f"({x})" for x in prior) + ")"]


def _interface_root(ast: Mapping[str, Any]) -> str:
    symbols = free_symbols(ast)
    return symbols[0] if symbols else ""


def _parse_semantic_expression(
    store: CandidateStore,
    text: Any,
    context: FunctionTypeContext,
) -> Dict[str, Any]:
    return parse_expression(store.semantics.normalize_expression(text), context)


def _strip_outer_text_parens(text: str) -> str:
    value = re.sub(r"\s+", "", str(text or ""))
    while len(value) >= 2 and value.startswith("(") and value.endswith(")"):
        depth = 0
        balanced = True
        for index, ch in enumerate(value):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    balanced = False
                    break
            if depth == 0 and index != len(value) - 1:
                balanced = False
                break
        if not balanced or depth != 0:
            break
        value = value[1:-1]
    return value


def _guards_are_complements(left: Mapping[str, Any], right: Mapping[str, Any]) -> bool:
    a = _strip_outer_text_parens(render_expression(left))
    b = _strip_outer_text_parens(render_expression(right))
    return (
        _strip_outer_text_parens(a[1:]) == b if a.startswith("!") else False
    ) or (
        _strip_outer_text_parens(b[1:]) == a if b.startswith("!") else False
    )


def _assign_symbolic_cell(
    values: MutableMapping[str, Dict[str, Any]],
    pending: MutableMapping[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]],
    key: str,
    value: Mapping[str, Any],
    guard: Optional[Mapping[str, Any]],
) -> None:
    """Apply one source-order assignment to a symbolic state cell.

    A guarded first assignment is not guessed to execute on the other path.  It
    is kept pending until either a complementary assignment appears or a prior
    value is known.  This prevents the old D3.1 behavior from silently turning
    path-conditional writes into unconditional postconditions.
    """
    if not key:
        return
    if guard is None:
        values[key] = clone_ast(value)
        pending.pop(key, None)
        return
    if key in values:
        values[key] = node(
            "CONDITIONAL", node_type(value),
            condition=clone_ast(guard),
            then_expression=clone_ast(value),
            else_expression=clone_ast(values[key]),
        )
        return
    alternatives = pending.setdefault(key, [])
    for old_guard, old_value in alternatives:
        if _guards_are_complements(old_guard, guard):
            values[key] = node(
                "CONDITIONAL", node_type(old_value),
                condition=clone_ast(old_guard),
                then_expression=clone_ast(old_value),
                else_expression=clone_ast(value),
            )
            pending.pop(key, None)
            return
    alternatives.append((clone_ast(guard), clone_ast(value)))


def _close_pending_partitions(
    values: MutableMapping[str, Dict[str, Any]],
    pending: MutableMapping[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]],
) -> List[str]:
    """Promote only syntactically proven exhaustive branch partitions."""
    resolved: List[str] = []
    for key in list(pending):
        value = resolve_guard_partition(pending.get(key, []))
        if value is None:
            continue
        values[key] = value
        pending.pop(key, None)
        resolved.append(key)
    return resolved


def _local_field_lookup(
    expression: Mapping[str, Any],
    local_fields: Mapping[str, Mapping[str, Any]],
) -> Optional[Mapping[str, Any]]:
    key = render_expression(expression)
    if key in local_fields:
        return local_fields[key]
    return None


def _symbolic_eval(
    expression: Mapping[str, Any],
    *,
    context: FunctionTypeContext,
    local_values: Mapping[str, Mapping[str, Any]],
    local_fields: Mapping[str, Mapping[str, Any]],
    interface_state: Mapping[str, Mapping[str, Any]],
) -> Dict[str, Any]:
    """Project an expression to function-entry/interface terms.

    Local scalar/aggregate aliases are substituted first.  Local aggregate
    fields use their exact source-order symbolic value when known.  Reads
    through pointer parameters/globals are translated to the symbolic current
    value or ``\\old``.  By-value aggregate parameters are immutable C values and
    therefore remain ordinary interface terms rather than being unnecessarily
    oldified.
    """
    # ``local_values`` entries are normalized at the point of assignment
    # against the *previous* symbolic state.  Repeatedly substituting the same
    # mapping here is therefore both unnecessary and incorrect for C locals
    # that are reassigned from themselves (``w = w/2``): it would expand the
    # stored entry value again and again.  One snapshot substitution preserves
    # source-order value semantics and also prevents later writes to an alias
    # source from retroactively changing an earlier assignment.
    result = substitute_symbols(clone_ast(expression), local_values)

    def local_repl(current: Mapping[str, Any]):
        root = _interface_root(current)
        if root and root not in context.allowed_interface_symbols() and is_memory_access(current):
            replacement = _local_field_lookup(current, local_fields)
            if replacement is not None:
                return replacement
        return None

    result = replace_ast(result, local_repl)

    pointer_parameters = {
        name for name in context.parameter_names
        if context.type_of(name).is_pointer
    }
    globals_ = set(context.env.symbols)

    def interface_repl(current: Mapping[str, Any]):
        # A scalar/aggregate global is mutable interface state just like a
        # dereferenced pointer location.  In a postcondition, an unqualified C
        # global denotes the post-state, so a source read performed before the
        # write must be anchored at function entry (or at the current symbolic
        # state after an earlier modeled write).
        if current.get("node") == "SYMBOL":
            name = str(current.get("name", ""))
            if name in globals_:
                if name in interface_state:
                    return interface_state[name]
                return make_old(current)
            return None
        if not is_memory_access(current):
            return None
        root = _interface_root(current)
        if root not in pointer_parameters and root not in globals_:
            return None
        key = render_expression(current)
        if key in interface_state:
            return interface_state[key]
        return make_old(current)

    def visit_interface(current: Mapping[str, Any]) -> Dict[str, Any]:
        # An existing \old subtree is already anchored at function entry; never
        # descend into it and wrap its memory reads a second time.
        if current.get("node") == "OLD":
            return clone_ast(current)
        replaced = interface_repl(current)
        if replaced is not None:
            return clone_ast(replaced)
        out: Dict[str, Any] = {}
        for key, child in current.items():
            if isinstance(child, Mapping) and "node" in child:
                out[key] = visit_interface(child)
            elif isinstance(child, list):
                out[key] = [visit_interface(x) if isinstance(x, Mapping) and "node" in x else copy.deepcopy(x) for x in child]
            else:
                out[key] = copy.deepcopy(child)
        return out

    return visit_interface(result)


def _stabilize_lvalue(
    expression: Mapping[str, Any],
    *,
    context: FunctionTypeContext,
    local_values: Mapping[str, Mapping[str, Any]],
    local_fields: Mapping[str, Mapping[str, Any]],
    interface_state: Mapping[str, Mapping[str, Any]],
) -> Dict[str, Any]:
    """Freeze the address components of a write at the source write point."""
    current = _unwrap_paren(expression)
    kind = current.get("node")
    if kind == "INDEX":
        return node(
            "INDEX", node_type(current),
            base=_stabilize_lvalue(
                current.get("base", {}), context=context,
                local_values=local_values, local_fields=local_fields,
                interface_state=interface_state,
            ),
            index=_symbolic_eval(
                current.get("index", {}), context=context,
                local_values=local_values, local_fields=local_fields,
                interface_state=interface_state,
            ),
        )
    if kind == "FIELD":
        return node(
            "FIELD", node_type(current),
            base=_stabilize_lvalue(
                current.get("base", {}), context=context,
                local_values=local_values, local_fields=local_fields,
                interface_state=interface_state,
            ),
            field=str(current.get("field", "")),
            access=str(current.get("access", "->")),
        )
    if kind == "UNARY" and current.get("operator") == "*":
        return node(
            "UNARY", node_type(current), operator="*",
            operand=_symbolic_eval(
                current.get("operand", {}), context=context,
                local_values=local_values, local_fields=local_fields,
                interface_state=interface_state,
            ),
        )
    if kind == "SYMBOL" and str(current.get("name", "")) in local_values:
        return clone_ast(local_values[str(current.get("name", ""))])
    return clone_ast(current)


def _numeric_literal_value(expression: Mapping[str, Any]) -> Optional[int]:
    current = _unwrap_paren(expression)
    if current.get("node") != "LITERAL":
        return None
    text = str(current.get("text", "")).strip()
    try:
        # Pure helper predicates in the supported source model use ordinary
        # integral 0/1 return values.  Reject suffixes/non-integers rather than
        # guessing C constant semantics here.
        if not re.fullmatch(r"[+-]?[0-9]+", text):
            return None
        return int(text, 10)
    except (TypeError, ValueError):
        return None


def _simplify_boolean_guard(expression: Mapping[str, Any]) -> Dict[str, Any]:
    """Normalize exact integer predicate models only in Boolean guard context.

    A pure C helper such as ``return p ? 1 : 0`` is often inlined into a branch
    predicate.  In Boolean context, ``p ? 1 : 0`` is exactly ``p`` and
    ``p ? 0 : 1`` is exactly ``!p``.  Applying this only at guard boundaries
    removes C-helper encoding noise without rewriting arithmetic expressions or
    changing metric-facing value relations.
    """
    current = _unwrap_paren(expression)
    kind = current.get("node")
    if kind == "CONDITIONAL":
        then_value = _numeric_literal_value(current.get("then_expression", {}))
        else_value = _numeric_literal_value(current.get("else_expression", {}))
        condition = _simplify_boolean_guard(current.get("condition", {}))
        if then_value == 1 and else_value == 0:
            return condition
        if then_value == 0 and else_value == 1:
            return _negate_guard(condition)
    if kind == "UNARY" and current.get("operator") == "!":
        return node(
            "UNARY", bool_type(), operator="!",
            operand=_simplify_boolean_guard(current.get("operand", {})),
        )
    if kind == "BINARY" and current.get("operator") in {"&&", "||"}:
        return _make_binary(
            str(current.get("operator")),
            _simplify_boolean_guard(current.get("left", {})),
            _simplify_boolean_guard(current.get("right", {})),
            bool_type(),
        )
    return clone_ast(current)


def _path_guard_ast(
    store: CandidateStore,
    pack: Mapping[str, Any],
    transition: Mapping[str, Any],
    *,
    context: FunctionTypeContext,
    models: "PureModelLibrary",
    local_values: Mapping[str, Mapping[str, Any]],
    local_fields: Mapping[str, Mapping[str, Any]],
    interface_state: Mapping[str, Mapping[str, Any]],
) -> Tuple[Optional[Dict[str, Any]], List[str]]:
    condition: Optional[Dict[str, Any]] = None
    blocked: List[str] = []
    for path_text in _effective_path_predicates(pack, transition):
        current = _parse_semantic_expression(store, path_text, context)
        current, _used, blocked_now = inline_calls(
            current, models.models, context, max_depth=MAX_INLINE_DEPTH
        )
        blocked.extend(blocked_now)
        current = _symbolic_eval(
            current, context=context, local_values=local_values,
            local_fields=local_fields, interface_state=interface_state,
        )
        current = _simplify_boolean_guard(current)
        condition = current if condition is None else _make_binary(
            "&&", condition, current, bool_type()
        )
    return condition, unique_preserve(blocked)


def _aggregate_leaf_suffixes(ctype: CType, env: TypeEnvironment, *, max_depth: int = 4) -> List[str]:
    result: List[str] = []

    def visit(current: CType, prefix: str, depth: int) -> None:
        if depth >= max_depth:
            if prefix:
                result.append(prefix)
            return
        aggregate = current
        if aggregate.is_pointer:
            aggregate = aggregate.dereference()
        name = aggregate.aggregate_name
        if not name and aggregate.base.startswith("struct "):
            name = aggregate.base.split(None, 1)[1]
        fields = env.aggregates.get(name, {}) if name else {}
        if not fields:
            if prefix:
                result.append(prefix)
            return
        for field, field_type in sorted(fields.items()):
            child = f"{prefix}.{field}" if prefix else f".{field}"
            visit(field_type, child, depth + 1)

    visit(ctype, "", 0)
    return unique_preserve(result)


def _projected_fields_complete(
    root: str,
    targets: Sequence[Mapping[str, Any]],
    return_type: CType,
    env: TypeEnvironment,
) -> bool:
    leaves = _aggregate_leaf_suffixes(return_type, env)
    if not leaves:
        return bool(targets)
    prefixes: List[str] = []
    for target in targets:
        text = render_expression(target)
        if not text.startswith(root):
            continue
        suffix = text[len(root):]
        if suffix:
            prefixes.append(suffix)
    return bool(prefixes) and all(any(leaf == prefix or leaf.startswith(prefix + ".") for prefix in prefixes) for leaf in leaves)


def _unwrap_paren(expression: Mapping[str, Any]) -> Mapping[str, Any]:
    current = expression
    while current.get("node") == "PAREN":
        current = current.get("expression", {})
    return current


def _comparison_lvalues(expression: Mapping[str, Any]) -> List[str]:
    current = _unwrap_paren(expression)
    if current.get("node") != "BINARY" or current.get("operator") not in {"==", "!=", "<", "<=", ">", ">="}:
        return []
    result: List[str] = []
    for side in (current.get("left", {}), current.get("right", {})):
        value = _unwrap_paren(side)
        if is_lvalue(value) and not contains_node(value, "OLD"):
            result.append(render_expression(value))
    return unique_preserve(result)


def _return_supported_demands(pack: Mapping[str, Any], context: FunctionTypeContext) -> List[str]:
    supported: List[str] = []
    for observation in pack.get("observations", []):
        expression = parse_expression(str(observation.get("demand_predicate", "")), context)
        if contains_node(expression, "RESULT"):
            supported.append(str(observation.get("demand_id", "")))
    return unique_preserve(x for x in supported if x)


def _write_supported_demands(pack: Mapping[str, Any], context: FunctionTypeContext, target: Mapping[str, Any]) -> List[str]:
    target_text = render_expression(_unwrap_paren(target))
    supported: List[str] = []
    for observation in pack.get("observations", []):
        expression = parse_expression(str(observation.get("demand_predicate", "")), context)
        if target_text in _comparison_lvalues(expression):
            supported.append(str(observation.get("demand_id", "")))
    return unique_preserve(x for x in supported if x)


def _completion_subject(text: str) -> str:
    value = re.sub(r"\s+", "", str(text or ""))
    # The Typed IR renderer parenthesizes unary lvalues (``*p`` -> ``(*p)``).
    # Completion identity is semantic, so remove balanced outer wrappers.
    changed = True
    while changed and len(value) >= 2 and value[0] == "(" and value[-1] == ")":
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


def _completion_slots(pack: Mapping[str, Any], role: str, *, subject: str = "") -> List[str]:
    result: List[str] = []
    subject_norm = _completion_subject(subject)
    subject_shape = re.sub(r"\[[^\]]*\]", "[]", subject_norm)
    for requirement in pack.get("completion_requirements", []) or []:
        if str(requirement.get("completion_role", "")) != role:
            continue
        req_subject = _completion_subject(str(requirement.get("subject", "")))
        req_shape = re.sub(r"\[[^\]]*\]", "[]", req_subject)
        if subject and req_subject != subject_norm and req_shape != subject_shape:
            # Preserve member suffixes while abstracting only indices:
            # p->xs[i].dir matches p->xs[0..n-1].dir, but never .pos.
            continue
        slot_id = str(requirement.get("completion_slot_id", ""))
        if slot_id:
            result.append(slot_id)
    return unique_preserve(result)


def _return_completion_slots(pack: Mapping[str, Any]) -> List[str]:
    summary = pack.get("function_summary", {})
    if bool(pack.get("semantic_transitions_truncated", False)):
        return []
    if not bool(summary.get("return_relation_available", False)):
        return []
    # Transitive incompleteness caused solely by source-transparent macros or
    # already-inlined pure internal calls is resolved at candidate construction.
    # The final slot is credited only when the emitted return clause set is
    # statically admissible and explicitly marked complete.
    if not bool(summary.get("local_control_model_complete", True)):
        return []
    return _completion_slots(pack, "RETURN_RELATION", subject="\\result")


def _frame_completion_slots(pack: Mapping[str, Any]) -> List[str]:
    summary = pack.get("function_summary", {})
    if bool(summary.get("unknown_call_effect", False)):
        return []
    if not bool(summary.get("transitive_control_model_complete", True)):
        return []
    return _completion_slots(pack, "FUNCTION_FRAME")


def _loop_frame_completion_slots(pack: Mapping[str, Any]) -> List[str]:
    summary = pack.get("function_summary", {})
    if bool(summary.get("unknown_call_effect", False)):
        return []
    if not bool(summary.get("transitive_control_model_complete", True)):
        return []
    return _completion_slots(pack, "LOOP_FRAME")


def _frame_supported_demands(store: CandidateStore, pack: Mapping[str, Any]) -> List[str]:
    supported: List[str] = []
    for demand_id in pack.get("demand_ids", []):
        demand = store.demand_map.get(str(demand_id), {})
        if str(demand.get("demand_class", "")) == "FRAME_EFFECT" or str(pack.get("interface_slot", "")) == "ASSIGNS":
            supported.append(str(demand_id))
    return unique_preserve(supported)


def _add_function_locals(context: FunctionTypeContext, pack: Mapping[str, Any]) -> None:
    summary = pack.get("function_summary", {})
    for name in summary.get("local_symbols", []) or []:
        name = str(name)
        if name and context.type_of(name).kind == "UNKNOWN":
            context.add_local(name, unknown_type(name))
    for demand in pack.get("observations", []):
        loop_model = demand.get("observation_context", {}).get("loop_model", {})
        induction = str(loop_model.get("induction_variable", ""))
        if induction:
            context.add_local(induction, integer_type("integer", "MEDIUM"))


def _split_top_level_commas(text: str) -> List[str]:
    parts: List[str] = []
    start = 0
    depth = 0
    for index, ch in enumerate(text):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            parts.append(text[start:index].strip()); start = index + 1
    parts.append(text[start:].strip())
    return [x for x in parts if x]


def _designated_initializer_fields(text: str) -> List[Tuple[str, str]]:
    value = str(text or "").strip()
    if not (value.startswith("{") and value.endswith("}")):
        return []
    result: List[Tuple[str, str]] = []
    for item in _split_top_level_commas(value[1:-1].strip()):
        match = re.match(r"\.\s*([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)$", item, re.S)
        if not match:
            return []
        result.append((match.group(1), match.group(2).strip()))
    return result


def _aggregate_local_return_clauses(store: CandidateStore, pack: Mapping[str, Any], context: FunctionTypeContext) -> List[str]:
    returns = sorted(_direct_return_transitions(pack), key=lambda x: int(x.get("source_order", 0) or 0))
    if len(returns) != 1:
        return []
    returned = str(returns[0].get("value") or returns[0].get("expression") or "").strip()
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", returned) or returned in context.allowed_interface_symbols():
        return []
    prior = [
        x for x in pack.get("semantic_transitions", []) or []
        if x.get("fact_type") == "WRITE"
        and str(x.get("target", "")).strip() == returned
        and int(x.get("source_order", 0) or 0) < int(returns[0].get("source_order", 0) or 0)
    ]
    if len(prior) != 1:
        return []
    fields = _designated_initializer_fields(str(prior[0].get("value", "")))
    if not fields:
        return []
    result_ast = _result_node(context)
    clause_ids: List[str] = []
    for field_name, rhs_text in fields:
        rhs = parse_expression(rhs_text, context)
        if contains_node(rhs, "UNSUPPORTED") or contains_node(rhs, "CALL"):
            return []
        field_ast = node("FIELD", context.env.field_type(context.return_type, field_name),
                         base=result_ast, field=field_name, access=".")
        cid = store.add_clause(
            pack=pack, clause_kind="ENSURES",
            expression=_make_binary("==", field_ast, rhs, bool_type()),
            generation_strategy="LOCAL_AGGREGATE_RETURN_ELIMINATION",
            candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
            source_demand_ids=list(pack.get("demand_ids", [])),
            source_family_ids=list(pack.get("family_ids", [])),
            supported_demand_ids=_return_supported_demands(pack, context),
            source_transition_ids=[str(prior[0].get("transition_id", "")), str(returns[0].get("transition_id", ""))],
            source_fact_ids=[str(prior[0].get("source_relation_id", "")), str(returns[0].get("source_relation_id", ""))],
            metadata={"returned_local": returned, "designated_field": field_name, "local_eliminated": True},
            context=context,
        )
        if cid:
            clause_ids.append(cid)
    return clause_ids


def _has_unmodeled_source_updates(pack: Mapping[str, Any]) -> bool:
    """Detect source update operators absent from Stage-C transitions.

    Local symbolic projection is only as trustworthy as the source-order write
    inventory.  If the source visibly contains ++/-- or a compound assignment
    for a target that Stage C did not preserve, do not claim an exact local
    elimination relation.
    """
    source = str(pack.get("source_excerpt", "") or "")
    transitions = [x for x in pack.get("semantic_transitions", []) if x.get("fact_type") == "WRITE"]
    represented = {
        (re.sub(r"\s+", "", str(x.get("target", ""))), str(x.get("operator", "=") or "="))
        for x in transitions
    }
    patterns = [
        (r"([A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*|\[[^\]]+\])*)\s*(\+\+|--)", None),
        (r"(\+\+|--)\s*([A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*|\[[^\]]+\])*)", "prefix"),
        (r"([A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*|\[[^\]]+\])*)\s*(\+=|-=|\*=|/=|%=)", None),
    ]
    for pattern, mode in patterns:
        for match in re.finditer(pattern, source):
            if mode == "prefix":
                operator, target = match.group(1), match.group(2)
            else:
                target, operator = match.group(1), match.group(2)
            target_key = re.sub(r"\s+", "", target)
            # Stage-B WRITE transitions represent ++/-- inconsistently.  Any
            # transition for the exact target is sufficient to show the update
            # was not lost; compound operators require the matching operator.
            if operator in {"++", "--"}:
                if not any(t == target_key for t, _op in represented):
                    return True
            elif (target_key, operator) not in represented:
                return True
    return False



def _loop_carried_symbols(store: CandidateStore, pack: Mapping[str, Any]) -> set[str]:
    """Return source symbols whose value is changed by a loop in the function.

    A single lexical WRITE observed in a loop body is not a fixed-point value.
    Exact function-return projection must therefore not substitute an initializer
    for a loop-carried variable.  This helper is structural and function-local.
    """
    function_id = str(pack.get("target_function_id", ""))
    result: set[str] = set()
    for loop in store.inputs.loops.values():
        if str(loop.get("function_id", "")) != function_id:
            continue
        for dim in loop.get("progress_dimensions", []) or []:
            name = str(dim.get("variable", ""))
            if name:
                result.add(name)
        for update in (loop.get("raw", {}) or {}).get("body_update_expressions", []) or []:
            text = str(update or "").strip()
            parts = _assignment_parts(text)
            if parts:
                # Only an assignment to the variable object itself changes the
                # value that a later ``return var`` observes.  A write through
                # the variable (``p[i]=...``, ``p->x=...``, ``*p=...``) mutates
                # pointee/aggregate storage but does not make the pointer value
                # loop-carried.  Conflating the two suppressed exact wrapper
                # postconditions such as ``\result == dest``.
                lhs = str(parts[0] or "").strip()
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", lhs):
                    result.add(lhs)
                continue
            match = re.match(r"^(?:\+\+|--)?\s*([A-Za-z_][A-Za-z0-9_]*)\s*(?:\+\+|--)?$", text)
            if match:
                result.add(match.group(1))
    return result


def _loop_dependent_local_symbols(
    store: CandidateStore, pack: Mapping[str, Any], loop_carried: set[str]
) -> set[str]:
    """Close simple local-definition dependencies over loop-carried symbols.

    Example: ``i`` is advanced by a loop, ``p = base + i`` after that loop, and
    the function returns ``p``.  Treating ``p`` as an ordinary acyclic local
    would incorrectly freeze ``i`` at its initializer.  This bounded syntactic
    closure catches that dependency without attempting loop symbolic execution.
    """
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    local_names = set(context.symbols) - context.allowed_interface_symbols()
    dependent = set(loop_carried)
    definitions: List[Tuple[str, set[str]]] = []
    for transition in pack.get("semantic_transitions", []) or []:
        if transition.get("fact_type") != "WRITE":
            continue
        target_text = str(transition.get("target", "") or "").strip()
        if target_text not in local_names:
            continue
        value_text = str(transition.get("value", "") or transition.get("expression", "") or "").strip()
        if not value_text:
            continue
        try:
            value = _parse_semantic_expression(store, value_text, context)
            definitions.append((target_text, set(free_symbols(value))))
        except Exception:
            continue
    for _ in range(min(16, max(1, len(definitions) + 1))):
        changed = False
        for target, deps in definitions:
            if target not in dependent and deps & dependent:
                dependent.add(target)
                changed = True
        if not changed:
            break
    return dependent


def _literal_return_domain_clauses(store: CandidateStore, pack: Mapping[str, Any]) -> List[str]:
    """Emit a finite result-domain postcondition when every return is literal.

    This captures enum/status-style functions (e.g. {-1,0,1}) without inventing
    path semantics.  All return expressions must be scalar literal/boolean/null
    constants; otherwise the rule does nothing.
    """
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    if context.return_type.is_void or context.return_type.is_pointer:
        return []
    returns = _direct_return_transitions(pack)
    if not returns:
        return []
    values: Dict[str, Dict[str, Any]] = {}
    for transition in returns:
        raw = store.semantics.normalize_expression(
            transition.get("value") or transition.get("expression") or ""
        )
        ast = _unwrap_paren(parse_expression(raw, context))
        # Unary +/- around a literal is also a closed constant.
        if ast.get("node") == "UNARY" and ast.get("operator") in {"+", "-"}:
            operand = _unwrap_paren(ast.get("operand", {}))
            if operand.get("node") != "LITERAL":
                return []
        elif ast.get("node") not in {"LITERAL", "BOOLEAN_LITERAL"}:
            return []
        values[render_expression(ast)] = ast
    if not values or len(values) > 12:
        return []
    result_node = _result_node(context)
    relation: Optional[Dict[str, Any]] = None
    for ast in values.values():
        equality = _make_binary("==", clone_ast(result_node), clone_ast(ast), bool_type())
        relation = equality if relation is None else _make_binary("||", relation, equality, bool_type())
    if relation is None:
        return []
    cid = store.add_clause(
        pack=pack, clause_kind="ENSURES", expression=relation,
        generation_strategy="FINITE_LITERAL_RETURN_DOMAIN",
        candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
        source_demand_ids=list(pack.get("demand_ids", [])),
        source_family_ids=list(pack.get("family_ids", [])),
        supported_demand_ids=_return_supported_demands(pack, context),
        source_transition_ids=[str(x.get("transition_id", "")) for x in returns],
        source_fact_ids=[str(x.get("source_relation_id", "")) for x in returns],
        metadata={"return_domain_values": sorted(values), "return_relation_set_complete": True},
        context=context,
    )
    return [cid] if cid else []


def _loop_carried_return_bound_clauses(store: CandidateStore, pack: Mapping[str, Any]) -> List[str]:
    """Lift a monotone loop counter returned by the function to a result range.

    The rule accepts only unit-step progress dimensions and only when every
    non-literal return is the same progress variable.  This avoids the unsound
    initializer projection that can otherwise turn ``return n`` after a loop
    into ``ensures result==0``.
    """
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    public = store.inputs.types.clone_for_function(function_id, include_locals=False)
    if context.return_type.is_void:
        return []
    returns = _direct_return_transitions(pack)
    if not returns:
        return []
    raw_returns = [store.semantics.normalize_expression(x.get("value") or x.get("expression") or "") for x in returns]
    for loop in store.inputs.loops.values():
        if str(loop.get("function_id", "")) != function_id:
            continue
        for dim in loop.get("progress_dimensions", []) or []:
            variable = str(dim.get("variable", ""))
            bound_text = str(dim.get("bound_expression", ""))
            direction = str(dim.get("step_direction", "")).upper()
            magnitude = str(dim.get("step_magnitude", "1"))
            relation = str(dim.get("guard_relation", "<"))
            if not variable or not bound_text or magnitude not in {"1", "+1"}:
                continue
            if direction not in {"INCREASE", "INCREASING"} or relation not in {"<", "LT"}:
                continue
            # Other return paths may return literal status values, but at least
            # one direct return must expose the loop-carried variable itself.
            # Otherwise an unrelated scan loop must not create a result range
            # for a function whose result domain is independent of that loop.
            normalized_returns = [_strip_outer_text_parens(text) for text in raw_returns]
            if variable not in normalized_returns:
                continue
            if any(
                not (re.fullmatch(r"[+\-]?\d+[uUlL]*", text.strip()) or _strip_outer_text_parens(text) == variable)
                for text in raw_returns
            ):
                continue
            initial = str(dim.get("initializer_expression", ""))
            if not initial:
                initial = recover_preloop_initializer(
                    str(pack.get("source_excerpt", "") or ""),
                    function_original_line=int((pack.get("function", {}) or {}).get("original_line", 0) or 0),
                    loop_original_line=int(loop.get("original_line", 0) or 0),
                    variable=variable,
                )
            initial = initial or "0"
            lower = _parse_semantic_expression(store, initial, public)
            upper = _preloop_bound_expression(store, pack, loop, bound_text, public)
            if not upper:
                continue
            result_ast = _result_node(public)
            lo = _make_binary("<=", lower, clone_ast(result_ast), bool_type())
            hi = _make_binary("<=", clone_ast(result_ast), upper, bool_type())
            expression = _make_binary("&&", lo, hi, bool_type())
            cid = store.add_clause(
                pack=pack, clause_kind="ENSURES", expression=expression,
                generation_strategy="LOOP_CARRIED_RESULT_RANGE",
                candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
                source_demand_ids=list(pack.get("demand_ids", [])),
                source_family_ids=list(pack.get("family_ids", [])),
                supported_demand_ids=_return_supported_demands(pack, context),
                metadata={
                    "loop_id": loop.get("entity_id", ""),
                    "progress_variable": variable,
                    "bound_expression": bound_text,
                    "return_relation_set_complete": True,
                },
                context=public,
            )
            return [cid] if cid else []
    return []


def _strip_leading_c_pointer_cast(text: str, visible_pointer_names: set[str]) -> str:
    """Strip only an unambiguous leading C pointer-type cast.

    The parenthesized prefix must contain a pointer declarator and only C
    type/declarator tokens.  Arithmetic groupings such as ``(a*b)`` are never
    removed.
    """
    value = str(text or "").strip()
    match = re.match(
        r"^\(\s*(?P<type>(?:(?:const|volatile|restrict|signed|unsigned|short|long)\s+)*(?:(?:struct|union|enum)\s+[A-Za-z_]\w*|[A-Za-z_]\w*)\s*\*+(?:\s*(?:const|volatile|restrict))*\s*)\)\s*(?P<rest>.+)$",
        value,
    )
    if not match:
        return value
    identifiers = set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", match.group("type")))
    if identifiers & set(visible_pointer_names):
        return value
    return match.group("rest").strip()


def _pointer_return_range_clauses(store: CandidateStore, pack: Mapping[str, Any]) -> List[str]:
    """Derive a bounded pointer-result range from source return expressions.

    Non-null returns must be either a public pointer parameter itself or that
    parameter plus one monotone loop counter with a public bound.  This covers a
    broad class of search/scan routines while failing closed for arbitrary pointer
    arithmetic and local aliases.
    """
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    public = store.inputs.types.clone_for_function(function_id, include_locals=False)
    if not context.return_type.is_pointer:
        return []
    pointer_params = {
        str(p.get("name", "")) for p in pack.get("function", {}).get("parameters", [])
        if int(p.get("pointer_depth", 0) or 0) > 0 and str(p.get("name", ""))
    }
    if not pointer_params:
        return []
    dimensions: Dict[str, Tuple[str, Mapping[str, Any]]] = {}
    for loop in store.inputs.loops.values():
        if str(loop.get("function_id", "")) != function_id:
            continue
        for dim in loop.get("progress_dimensions", []) or []:
            var = str(dim.get("variable", ""))
            if var and str(dim.get("step_direction", "")).upper() in {"INCREASE", "INCREASING"} and str(dim.get("step_magnitude", "1")) in {"1", "+1"}:
                dimensions[var] = (str(dim.get("bound_expression", "")), loop)
    ranges: Dict[Tuple[str, str], Tuple[str, str]] = {}
    saw_nonnull = False
    for transition in _direct_return_transitions(pack):
        raw = store.semantics.normalize_expression(transition.get("value") or transition.get("expression") or "")
        text = _strip_leading_c_pointer_cast(raw, pointer_params)
        text = _strip_outer_text_parens(text)
        if text in {"NULL", "0", "\\null"}:
            continue
        saw_nonnull = True
        if text in pointer_params:
            # A bare base is range-compatible when another return establishes a
            # bound for that same base; defer final construction.
            ranges.setdefault((text, ""), (text, ""))
            continue
        matched = False
        for base in pointer_params:
            m = re.fullmatch(rf"{re.escape(base)}\s*\+\s*([A-Za-z_][A-Za-z0-9_]*)", text)
            if not m:
                continue
            index = m.group(1)
            if index not in dimensions or not dimensions[index][0]:
                continue
            ranges[(base, index)] = (base, index)
            matched = True
            break
        if not matched:
            return []
    if not saw_nonnull:
        return []
    bounded = [(base, idx, dimensions[idx]) for (base, idx) in ranges if idx in dimensions]
    if not bounded:
        return []
    result_ast = _result_node(public)
    disjunction: Optional[Dict[str, Any]] = _make_binary(
        "==", clone_ast(result_ast), parse_expression("NULL", public), bool_type()
    )
    for base, idx, (bound_text, loop) in bounded:
        bound = _preloop_bound_expression(store, pack, loop, bound_text, public)
        if not bound:
            continue
        base_ast = parse_expression(base, public)
        ge = _make_binary(">=", clone_ast(result_ast), clone_ast(base_ast), bool_type())
        end = _make_binary("+", clone_ast(base_ast), bound, node_type(base_ast))
        lt = _make_binary("<", clone_ast(result_ast), end, bool_type())
        region = _make_binary("&&", ge, lt, bool_type())
        disjunction = _make_binary("||", disjunction, region, bool_type())
    if disjunction is None:
        return []
    cid = store.add_clause(
        pack=pack, clause_kind="ENSURES", expression=disjunction,
        generation_strategy="BOUNDED_POINTER_RETURN_RANGE",
        candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
        source_demand_ids=list(pack.get("demand_ids", [])),
        source_family_ids=list(pack.get("family_ids", [])),
        supported_demand_ids=_return_supported_demands(pack, context),
        metadata={"bounded_pointer_bases": sorted({x[0] for x in bounded}), "return_relation_set_complete": False},
        context=public,
    )
    return [cid] if cid else []


def _generic_return_summary_clauses(store: CandidateStore, pack: Mapping[str, Any]) -> List[str]:
    return unique_preserve(
        _literal_return_domain_clauses(store, pack)
        + _loop_carried_return_bound_clauses(store, pack)
        + _pointer_return_range_clauses(store, pack)
    )


def _build_local_symbolic_return_clauses(
    store: CandidateStore,
    pack: Mapping[str, Any],
    models: PureModelLibrary,
) -> List[str]:
    """Eliminate function-local temporaries from one direct return.

    This is a bounded SSA-like projection over Stage-C semantic transitions.
    It supports scalar temporaries, whole-aggregate aliases and aggregate-field
    assignments.  Every emitted expression is rechecked in public function
    scope; unresolved paths/calls/locals remain blocked rather than guessed.
    """
    returns = sorted(
        _direct_return_transitions(pack),
        key=lambda x: (int(x.get("source_order", 0) or 0), str(x.get("transition_id", ""))),
    )
    if len(returns) != 1 or _has_unmodeled_source_updates(pack):
        return []
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    interface_context = store.inputs.types.clone_for_function(function_id, include_locals=False)
    _add_function_locals(context, pack)
    local_names = set(context.symbols) - context.allowed_interface_symbols()
    by_value_params = {
        name for name in context.parameter_names
        if not context.type_of(name).is_pointer
    }
    by_value_aggregate_params = {
        name for name in by_value_params if context.type_of(name).kind == "AGGREGATE"
    }
    # C scalar/aggregate parameters passed by value are function-local storage.
    # If the body reassigns one, later source expressions observe that local
    # value, while the public ACSL interface still denotes the caller-supplied
    # input.  Track all non-pointer parameters through the same bounded symbolic
    # state used for ordinary locals; first-use RHS expressions remain public
    # input symbols and therefore naturally encode the pre-call value.
    projection_roots = local_names | by_value_params
    raw_return = store.semantics.normalize_expression(
        returns[0].get("value") or returns[0].get("expression") or ""
    )
    return_ast = parse_expression(raw_return, context)
    returned_local_roots = set(free_symbols(return_ast)) & projection_roots
    if not returned_local_roots:
        return []
    if returned_local_roots & _loop_carried_symbols(store, pack):
        # A lexical loop-body transition is not the final loop fixed point.
        # Leave exact equality to the bounded result-range rule instead.
        return []
    if re.search(r"\bgoto\b", str(pack.get("source_excerpt", "") or "")):
        # A common-exit goto can jump over later source-order assignments.
        # Without an explicit CFG join model, sequential symbolic replay would
        # incorrectly let a later write dominate paths that jumped to the label.
        return []

    local_values: Dict[str, Dict[str, Any]] = {}
    local_pending: Dict[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
    local_fields: Dict[str, Dict[str, Any]] = {}
    local_field_pending: Dict[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
    local_field_targets: Dict[str, Dict[str, Any]] = {}
    interface_state: Dict[str, Dict[str, Any]] = {}
    interface_pending: Dict[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
    unresolved_calls: List[str] = []

    transitions = _unique_semantic_transitions(pack)
    return_order = int(returns[0].get("source_order", 0) or 0)
    for transition in transitions:
        if int(transition.get("source_order", 0) or 0) >= return_order:
            break
        if transition.get("fact_type") != "WRITE":
            continue
        target = _parse_semantic_expression(store, transition.get("target", ""), context)
        raw_value = _parse_semantic_expression(store, transition.get("value", ""), context)
        root = _interface_root(target)
        is_local_root = root in projection_roots
        aggregate_call_fields = (
            models.instantiate_aggregate_call(raw_value, context)
            if is_local_root and target.get("node") == "SYMBOL" else None
        )
        value, _used, blocked = inline_calls(raw_value, models.models, context, max_depth=MAX_INLINE_DEPTH)
        unresolved_calls.extend(blocked)
        value = _symbolic_eval(
            value, context=context, local_values=local_values,
            local_fields=local_fields, interface_state=interface_state,
        )
        guard, guard_blocked = _path_guard_ast(
            store, pack, transition, context=context, models=models,
            local_values=local_values, local_fields=local_fields,
            interface_state=interface_state,
        )
        unresolved_calls.extend(guard_blocked)
        operator = str(transition.get("operator", "=") or "=")

        # Exact aggregate constructor/wrapper assignment to a local/by-value
        # object.  Preserve the modeled fields independently so ``T x=f(...);
        # return x`` can be projected without treating the C call as an ACSL
        # term.  Unmodeled fields remain absent; no whole-object equality is
        # guessed.
        if is_local_root and target.get("node") == "SYMBOL" and aggregate_call_fields is not None and operator == "=":
            for field, raw_field_value in aggregate_call_fields.items():
                field_value = _symbolic_eval(
                    raw_field_value, context=context, local_values=local_values,
                    local_fields=local_fields, interface_state=interface_state,
                )
                field_target = parse_expression(f"{root}.{field}", context)
                key = render_expression(_unwrap_paren(field_target))
                local_field_targets[key] = clone_ast(_unwrap_paren(field_target))
                _assign_symbolic_cell(local_fields, local_field_pending, key, field_value, guard)
            continue

        if blocked or guard_blocked or contains_node(value, "CALL"):
            continue

        if is_local_root and target.get("node") == "SYMBOL":
            key = root
            if operator in {"+=", "-=", "*=", "/=", "%="}:
                previous = local_values.get(key)
                if previous is None:
                    continue
                value = _make_binary(operator[0], previous, value, node_type(target))
            _assign_symbolic_cell(local_values, local_pending, key, value, guard)
            continue

        if is_local_root and is_memory_access(_unwrap_paren(target)):
            key = render_expression(_unwrap_paren(target))
            local_field_targets[key] = clone_ast(_unwrap_paren(target))
            if operator in {"+=", "-=", "*=", "/=", "%="}:
                previous = local_fields.get(key)
                if previous is None:
                    continue
                value = _make_binary(operator[0], previous, value, node_type(target))
            _assign_symbolic_cell(local_fields, local_field_pending, key, value, guard)
            continue

        if root in context.allowed_interface_symbols() and is_memory_access(_unwrap_paren(target)):
            stable_target = _stabilize_lvalue(
                target, context=context, local_values=local_values,
                local_fields=local_fields, interface_state=interface_state,
            )
            key = render_expression(stable_target)
            if operator in {"+=", "-=", "*=", "/=", "%="}:
                previous = interface_state.get(key, make_old(stable_target))
                value = _make_binary(operator[0], previous, value, node_type(stable_target))
            elif key not in interface_state and guard is not None:
                interface_state[key] = make_old(stable_target)
            _assign_symbolic_cell(interface_state, interface_pending, key, value, guard)

    _close_pending_partitions(local_values, local_pending)
    _close_pending_partitions(local_fields, local_field_pending)
    _close_pending_partitions(interface_state, interface_pending)

    return_value = _parse_semantic_expression(store, raw_return, context)
    return_value, used, blocked = inline_calls(return_value, models.models, context, max_depth=MAX_INLINE_DEPTH)
    unresolved_calls.extend(blocked)
    return_value = _symbolic_eval(
        return_value, context=context, local_values=local_values,
        local_fields=local_fields, interface_state=interface_state,
    )
    return_guard, return_guard_blocked = _path_guard_ast(
        store, pack, returns[0], context=context, models=models,
        local_values=local_values, local_fields=local_fields,
        interface_state=interface_state,
    )
    unresolved_calls.extend(return_guard_blocked)
    source_demands = list(pack.get("demand_ids", []))
    source_families = list(pack.get("family_ids", []))

    def emit(expression: Mapping[str, Any], *, metadata: Mapping[str, Any]) -> str:
        final = clone_ast(expression)
        if return_guard is not None:
            final = _make_binary("==>", return_guard, final, bool_type())
        return store.add_clause(
            pack=pack,
            clause_kind="ENSURES",
            expression=final,
            generation_strategy="INTERFACE_CLOSED_LOCAL_STATE_PROJECTION",
            candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
            source_demand_ids=source_demands,
            source_family_ids=source_families,
            supported_demand_ids=_return_supported_demands(pack, context),
            source_transition_ids=[
                str(x.get("transition_id", "")) for x in transitions
                if int(x.get("source_order", 0) or 0) <= return_order
            ],
            source_fact_ids=[
                str(x.get("source_relation_id", "")) for x in transitions
                if int(x.get("source_order", 0) or 0) <= return_order
            ],
            risk_flags=["LOCAL_STATE_PROJECTION_REQUIRES_WP_CERTIFICATION"],
            metadata={
                "local_temporaries_eliminated": sorted(local_names),
                "inlined_model_names": unique_preserve(used),
                "residual_calls": unique_preserve(unresolved_calls),
                **dict(metadata),
            },
            context=interface_context,
        )

    # Aggregate constructor/wrapper calls are represented field-wise because
    # ACSL cannot use a residual C call as a term.  At this point local scalar
    # aliases in the call arguments have already been projected.
    aggregate_fields = models.instantiate_aggregate_call(return_value, context)
    if aggregate_fields is not None:
        clause_ids: List[str] = []
        for field, value in aggregate_fields.items():
            value = _symbolic_eval(
                value, context=context, local_values=local_values,
                local_fields=local_fields, interface_state=interface_state,
            )
            if (
                contains_node(value, "CALL") or contains_node(value, "UNSUPPORTED")
                or (set(free_symbols(value)) - interface_context.allowed_interface_symbols())
            ):
                return []
            result_field = node(
                "FIELD", context.env.field_type(context.return_type, field),
                base=_result_node(interface_context), field=field, access=".",
            )
            cid = emit(
                _make_binary("==", result_field, value, bool_type()),
                metadata={
                    "return_relation_set_complete": True,
                    "projection_kind": "AGGREGATE_CONSTRUCTOR_CALL",
                    "aggregate_field": field,
                },
            )
            if cid:
                clause_ids.append(cid)
        if clause_ids:
            return clause_ids

    # Scalar/local-alias elimination may close the entire result expression.
    raw_return_root = ""
    _raw_return_ast = _unwrap_paren(parse_expression(raw_return, context))
    if _raw_return_ast.get("node") == "SYMBOL":
        raw_return_root = str(_raw_return_ast.get("name", ""))
    defer_whole_aggregate = (
        context.return_type.kind == "AGGREGATE"
        and raw_return_root in projection_roots
        and any(_interface_root(target) == raw_return_root for target in local_field_targets.values())
    )
    if (
        not defer_whole_aggregate
        and not unresolved_calls
        and not contains_node(return_value, "CALL")
        and not contains_node(return_value, "UNSUPPORTED")
        and set(free_symbols(return_value)) <= interface_context.allowed_interface_symbols()
    ):
        cid = emit(
            _make_binary("==", _result_node(interface_context), return_value, bool_type()),
            metadata={"return_relation_set_complete": True, "projection_kind": "SCALAR_OR_WHOLE_VALUE"},
        )
        return [cid] if cid else []

    # Aggregate locals can be projected field-by-field even when the aggregate
    # itself has no literal AST node.  This is the common ``T t; t.x=...; return
    # t`` pattern and generalizes to nested aggregate fields.
    raw_unwrapped = _unwrap_paren(parse_expression(raw_return, context))
    if raw_unwrapped.get("node") != "SYMBOL":
        return []
    root = str(raw_unwrapped.get("name", ""))
    if root not in projection_roots:
        return []
    resolved_targets = [
        target for key, target in local_field_targets.items()
        if key in local_fields and _interface_root(target) == root
    ]
    complete = _projected_fields_complete(root, resolved_targets, interface_context.return_type, context.env)
    clause_ids: List[str] = []
    for target in resolved_targets:
        key = render_expression(target)
        value = local_fields.get(key)
        if value is None:
            continue
        if (
            contains_node(value, "CALL") or contains_node(value, "UNSUPPORTED")
            or (set(free_symbols(value)) - interface_context.allowed_interface_symbols())
        ):
            continue
        result_target = substitute_symbols(target, {root: _result_node(interface_context)})
        cid = emit(
            _make_binary("==", result_target, value, bool_type()),
            metadata={
                "return_relation_set_complete": bool(complete),
                "projection_kind": "AGGREGATE_FIELD",
                "returned_local": root,
                "returned_by_value_parameter": root in by_value_aggregate_params,
                "projected_field": key,
            },
        )
        if cid:
            clause_ids.append(cid)
    return clause_ids


def _build_multi_return_local_projection(
    store: CandidateStore,
    pack: Mapping[str, Any],
    models: PureModelLibrary,
) -> List[str]:
    """Project locals independently at each return point.

    This handles straight-line/branch-local temporaries in functions with early
    returns.  Loop-carried assignments are deliberately ignored, so a return
    depending on a loop fixed point remains a residual Stage-D/Stage-E target.
    """
    returns = sorted(
        _direct_return_transitions(pack),
        key=lambda x: (int(x.get("source_order", 0) or 0), str(x.get("transition_id", ""))),
    )
    if len(returns) <= 1:
        return []
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    interface_context = store.inputs.types.clone_for_function(function_id, include_locals=False)
    _add_function_locals(context, pack)
    if context.return_type.is_void:
        return []
    local_names = set(context.symbols) - context.allowed_interface_symbols()
    transitions = _unique_semantic_transitions(pack)

    projected: List[Tuple[Mapping[str, Any], Dict[str, Any], Optional[Dict[str, Any]], List[str], List[str]]] = []
    for ret in returns:
        ret_order = int(ret.get("source_order", 0) or 0)
        local_values: Dict[str, Dict[str, Any]] = {}
        local_pending: Dict[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
        local_fields: Dict[str, Dict[str, Any]] = {}
        local_field_pending: Dict[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
        interface_state: Dict[str, Dict[str, Any]] = {}
        interface_pending: Dict[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
        unresolved: List[str] = []
        used_models: List[str] = []

        for transition in transitions:
            order = int(transition.get("source_order", 0) or 0)
            if order >= ret_order:
                break
            if transition.get("fact_type") != "WRITE":
                continue
            controls = list(transition.get("control_context", []) or [])
            if any(str(x.get("control_type", "")).upper() in {"FOR", "WHILE", "DO", "DO_WHILE"} for x in controls):
                # One body transition is not a loop fixed point.
                continue
            target = _parse_semantic_expression(store, transition.get("target", ""), context)
            value = _parse_semantic_expression(store, transition.get("value", ""), context)
            value, used, blocked = inline_calls(value, models.models, context, max_depth=MAX_INLINE_DEPTH)
            used_models.extend(used)
            value = _symbolic_eval(
                value, context=context, local_values=local_values,
                local_fields=local_fields, interface_state=interface_state,
            )
            guard, guard_blocked = _path_guard_ast(
                store, pack, transition, context=context, models=models,
                local_values=local_values, local_fields=local_fields,
                interface_state=interface_state,
            )
            if blocked or guard_blocked or contains_node(value, "CALL") or contains_node(value, "UNSUPPORTED"):
                continue
            operator = str(transition.get("operator", "=") or "=")
            root = _interface_root(target)
            if root in local_names and target.get("node") == "SYMBOL":
                if operator in {"+=", "-=", "*=", "/=", "%="}:
                    previous = local_values.get(root)
                    if previous is None:
                        continue
                    value = _make_binary(operator[0], previous, value, node_type(target))
                # A local defined unconditionally after straight-line early
                # returns exists on every path reaching a later return.  Stage
                # B records the earlier exits as a synthesized path guard, but
                # there is no defined value for this local on the exited paths.
                # Preserve its source-time snapshot instead of demanding a
                # total conditional expression for unreachable executions.
                prior_exits = [
                    r for r in returns
                    if int(r.get("source_order", 0) or 0) < order
                ]
                fallthrough_definition = bool(
                    operator == "=" and root not in local_values and root not in local_pending
                    and guard is not None and prior_exits
                    and not transition.get("path_predicates")
                    and not transition.get("control_context")
                    and not pack.get("function_summary", {}).get("loop_ids")
                    and bool(pack.get("function_summary", {}).get("local_control_model_complete", False))
                    and bool(pack.get("function_summary", {}).get("transitive_control_model_complete", False))
                    and not re.search(r"\bgoto\b", str(pack.get("source_excerpt", "") or ""))
                    and all(
                        len(r.get("control_context", []) or []) == 1
                        and str(r["control_context"][0].get("control_type", "")).upper() == "IF"
                        and str(r["control_context"][0].get("branch", "")).upper() == "THEN"
                        for r in prior_exits
                    )
                )
                if fallthrough_definition:
                    local_values[root] = clone_ast(value)
                    continue
                _assign_symbolic_cell(local_values, local_pending, root, value, guard)
                continue
            if root in local_names and is_memory_access(_unwrap_paren(target)):
                key = render_expression(_unwrap_paren(target))
                if operator in {"+=", "-=", "*=", "/=", "%="}:
                    previous = local_fields.get(key)
                    if previous is None:
                        continue
                    value = _make_binary(operator[0], previous, value, node_type(target))
                _assign_symbolic_cell(local_fields, local_field_pending, key, value, guard)
                continue
            if root in context.allowed_interface_symbols() and is_memory_access(_unwrap_paren(target)):
                stable = _stabilize_lvalue(
                    target, context=context, local_values=local_values,
                    local_fields=local_fields, interface_state=interface_state,
                )
                key = render_expression(stable)
                if operator in {"+=", "-=", "*=", "/=", "%="}:
                    previous = interface_state.get(key, make_old(stable))
                    value = _make_binary(operator[0], previous, value, node_type(stable))
                elif key not in interface_state and guard is not None:
                    interface_state[key] = make_old(stable)
                _assign_symbolic_cell(interface_state, interface_pending, key, value, guard)

        _close_pending_partitions(local_values, local_pending)
        _close_pending_partitions(local_fields, local_field_pending)
        _close_pending_partitions(interface_state, interface_pending)
        raw = store.semantics.normalize_expression(ret.get("value") or ret.get("expression") or "")
        value = _parse_semantic_expression(store, raw, context)
        value, used, blocked = inline_calls(value, models.models, context, max_depth=MAX_INLINE_DEPTH)
        used_models.extend(used)
        unresolved.extend(blocked)
        value = _symbolic_eval(
            value, context=context, local_values=local_values,
            local_fields=local_fields, interface_state=interface_state,
        )
        guard, guard_blocked = _path_guard_ast(
            store, pack, ret, context=context, models=models,
            local_values=local_values, local_fields=local_fields,
            interface_state=interface_state,
        )
        # A fall-through return has no explicit Stage-B path predicate, yet it
        # can only be reached when each earlier straight-line `if (P) return`
        # was false.  Reuse the earlier guard at its own source-time snapshot:
        # recomputing P after subsequent writes would change its meaning.
        earlier = [r for r in returns if int(r.get("source_order", 0) or 0) < ret_order]
        explicit_path = [x for x in ret.get("path_predicates", []) or [] if str(x) not in {"", "1", "true", "\\true"}]
        if earlier and not explicit_path:
            # _path_guard_ast can synthesize a complement from source text,
            # evaluated against the *current* interface state.  Discard it:
            # earlier guards must use their own recorded pre-write snapshots.
            guard = None
            guard_blocked = []
            if (
                pack.get("function_summary", {}).get("loop_ids")
                or re.search(r"\bgoto\b", str(pack.get("source_excerpt", "") or ""))
                or len(projected) != len(earlier)
                or any(
                    len(r.get("control_context", []) or []) != 1
                    or str(r["control_context"][0].get("control_type", "")).upper() != "IF"
                    or str(r["control_context"][0].get("branch", "")).upper() != "THEN"
                    or g is None
                    for r, (_pr, _pv, g, _pu, _pb) in zip(earlier, projected)
                )
            ):
                continue
            for _pr, _pv, preceding_guard, _pu, _pb in projected:
                exclusion = _negate_guard(preceding_guard)
                guard = exclusion if guard is None else _make_binary("&&", guard, exclusion, bool_type())
        unresolved.extend(guard_blocked)
        free = set(free_symbols(value)) | (set(free_symbols(guard)) if guard is not None else set())
        if (
            unresolved or contains_node(value, "CALL") or contains_node(value, "UNSUPPORTED")
            or (guard is not None and (contains_node(guard, "CALL") or contains_node(guard, "UNSUPPORTED")))
            or (free - interface_context.allowed_interface_symbols())
        ):
            continue
        projected.append((ret, value, guard, unique_preserve(used_models), unique_preserve(unresolved)))

    if not projected:
        return []
    complete = (
        len(projected) == len(returns)
        and bool(pack.get("function_summary", {}).get("local_control_model_complete", True))
        and bool(pack.get("function_summary", {}).get("transitive_control_model_complete", True))
    )
    clause_ids: List[str] = []
    for ret, value, guard, used, _unresolved in projected:
        equality = _make_binary("==", _result_node(interface_context), value, bool_type())
        expression = _make_binary("==>", guard, equality, bool_type()) if guard is not None else equality
        cid = store.add_clause(
            pack=pack,
            clause_kind="ENSURES",
            expression=expression,
            generation_strategy="MULTI_RETURN_INTERFACE_CLOSURE",
            candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
            source_demand_ids=list(pack.get("demand_ids", [])),
            source_family_ids=list(pack.get("family_ids", [])),
            supported_demand_ids=_return_supported_demands(pack, context),
            source_transition_ids=[str(ret.get("transition_id", ""))],
            source_fact_ids=[str(ret.get("source_relation_id", ""))],
            risk_flags=["LOCAL_STATE_PROJECTION_REQUIRES_WP_CERTIFICATION"],
            metadata={
                "return_relation_set_complete": complete,
                "projection_kind": "PER_RETURN_INTERFACE_CLOSURE",
                "inlined_model_names": used,
                "num_projected_returns": len(projected),
                "num_direct_returns": len(returns),
            },
            context=interface_context,
        )
        if cid:
            clause_ids.append(cid)
    return clause_ids


def _build_compound_literal_return_clauses(
    store: CandidateStore,
    pack: Mapping[str, Any],
    models: PureModelLibrary,
) -> List[str]:
    """Project complete C aggregate compound literals field-by-field."""
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    interface_context = store.inputs.types.clone_for_function(function_id, include_locals=False)
    returns = sorted(_direct_return_transitions(pack), key=lambda x: (int(x.get("source_order", 0) or 0), str(x.get("transition_id", ""))))
    if context.return_type.is_void or not returns:
        return []
    all_fields: List[Tuple[Mapping[str, Any], List[Tuple[str, str]]]] = []
    for transition in returns:
        raw = store.semantics.normalize_expression(transition.get("value") or transition.get("expression") or "")
        fields = compound_literal_field_texts(raw, context.return_type, store.inputs.types)
        if fields is None:
            return []
        all_fields.append((transition, fields))

    clause_ids: List[str] = []
    for transition, fields in all_fields:
        paths = _effective_path_predicates(pack, transition)
        guard: Optional[Dict[str, Any]] = None
        blocked: List[str] = []
        for path in paths:
            current = _parse_semantic_expression(store, path, context)
            current, used_path, blocked_path = inline_calls(current, models.models, context, max_depth=MAX_INLINE_DEPTH)
            blocked.extend(blocked_path)
            guard = current if guard is None else _make_binary("&&", guard, current, bool_type())
        if blocked:
            return []
        for field, rhs_text in fields:
            rhs = _parse_semantic_expression(store, rhs_text, context)
            rhs, used, rhs_blocked = inline_calls(rhs, models.models, context, max_depth=MAX_INLINE_DEPTH)
            if rhs_blocked or contains_node(rhs, "CALL") or contains_node(rhs, "UNSUPPORTED"):
                return []
            if set(free_symbols(rhs)) - interface_context.allowed_interface_symbols():
                return []
            result_field = node(
                "FIELD",
                context.env.field_type(context.return_type, field),
                base=_result_node(interface_context),
                field=field,
                access=".",
            )
            equality = _make_binary("==", result_field, rhs, bool_type())
            expression = _make_binary("==>", guard, equality, bool_type()) if guard is not None else equality
            cid = store.add_clause(
                pack=pack,
                clause_kind="ENSURES",
                expression=expression,
                generation_strategy="AGGREGATE_COMPOUND_LITERAL_PROJECTION",
                candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
                source_demand_ids=list(pack.get("demand_ids", [])),
                source_family_ids=list(pack.get("family_ids", [])),
                supported_demand_ids=_return_supported_demands(pack, context),
                source_transition_ids=[str(transition.get("transition_id", ""))],
                source_fact_ids=[str(transition.get("source_relation_id", ""))],
                metadata={
                    "return_relation_set_complete": True,
                    "aggregate_field": field,
                    "compound_literal_projection": True,
                    "inlined_model_names": unique_preserve(used),
                },
                context=interface_context,
            )
            if cid:
                clause_ids.append(cid)
    return clause_ids



def _build_early_exit_scan_result_clauses(
    store: CandidateStore,
    pack: Mapping[str, Any],
    models: PureModelLibrary,
) -> List[str]:
    """Lift an exact early-exit scan model to public quantified postconditions."""
    name = str(pack.get("target_function", ""))
    scan = models.scan_models.get(name)
    if not scan:
        return []
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    result = _result_node(context)
    hit = clone_ast(scan["hit_value"])
    miss = clone_ast(scan["miss_value"])
    exists_hit = clone_ast(scan["exists_hit"])
    forall_no_hit = clone_ast(scan["forall_no_hit"])
    result_hit = _make_binary("==", result, hit, bool_type())
    result_miss = _make_binary("==", result, miss, bool_type())
    relations = [
        (_make_binary("==>", exists_hit, result_hit, bool_type()), "EXISTS_WITNESS_TO_HIT"),
        (_make_binary("==>", result_hit, exists_hit, bool_type()), "HIT_TO_EXISTS_WITNESS"),
        (_make_binary("==>", forall_no_hit, result_miss, bool_type()), "NO_WITNESS_TO_MISS"),
        (_make_binary("==>", result_miss, forall_no_hit, bool_type()), "MISS_TO_UNIVERSAL_HISTORY"),
    ]
    clauses: List[str] = []
    transitions = _direct_return_transitions(pack)
    for expression, facet in relations:
        cid = store.add_clause(
            pack=pack,
            clause_kind="ENSURES",
            expression=expression,
            generation_strategy="EARLY_EXIT_SCAN_RESULT_RELATION",
            candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
            source_demand_ids=list(pack.get("demand_ids", [])),
            source_family_ids=list(pack.get("family_ids", [])),
            supported_demand_ids=_return_supported_demands(pack, context),
            source_transition_ids=[str(x.get("transition_id", "")) for x in transitions],
            source_fact_ids=list(scan.get("source_fact_ids", [])),
            risk_flags=["QUANTIFIED_POSTCONDITION_REQUIRES_WP_CERTIFICATION"],
            metadata={
                "scan_result_relation": True,
                "scan_relation_facet": facet,
                "scan_loop_id": str(scan.get("loop_id", "")),
                "generalizes_instance_observations": True,
                "return_relation_set_complete": True,
            },
            context=context,
        )
        if cid:
            clauses.append(cid)
    return unique_preserve(clauses)


def _source_line_window(lines: Sequence[str], start_line: int, end_line: int) -> str:
    if start_line < 1 or end_line < start_line:
        return ""
    return "\n".join(lines[start_line - 1:min(end_line, len(lines))])


def _common_exit_labels(
    store: CandidateStore,
    pack: Mapping[str, Any],
    return_local: str,
    final_return_line: int,
    direct_writes: Sequence[Mapping[str, Any]],
) -> Dict[str, int]:
    """Return goto-target labels that lead directly to the final local return.

    A label is accepted only when no later direct write to the returned local
    occurs between the label and the final return.  This prevents an ordinary
    goto-to-computation block from being mistaken for a common exit.
    """
    lines = store.inputs.source_text.splitlines()
    function = pack.get("function", {}) or {}
    start = int(function.get("original_line", 0) or 0)
    end = int(function.get("original_end_line", 0) or 0)
    if start < 1 or end < start:
        return {}
    labels: Dict[str, int] = {}
    goto_targets: set[str] = set()
    for line_no in range(start, min(end, len(lines)) + 1):
        text = lines[line_no - 1]
        label_match = re.match(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(?:/\*.*\*/\s*)?$", text)
        if label_match:
            labels[label_match.group(1)] = line_no
        goto_targets.update(re.findall(r"\bgoto\s+([A-Za-z_][A-Za-z0-9_]*)\s*;", text))
    result: Dict[str, int] = {}
    for label in goto_targets:
        line_no = labels.get(label, 0)
        if not line_no or line_no >= final_return_line:
            continue
        if any(
            str(item.get("target", "")).strip() == return_local
            and line_no < int(item.get("original_line", 0) or 0) < final_return_line
            for item in direct_writes
        ):
            continue
        tail = _source_line_window(lines, line_no, final_return_line)
        if not re.search(rf"\breturn\s+{re.escape(return_local)}\s*;", tail):
            continue
        result[label] = line_no
    return result


def _segment_has_top_level_break(segment: str) -> bool:
    # Ignore comments while tracking lexical brace depth.  A break nested in an
    # IF/loop is not proof that the enclosing switch case itself terminates.
    text = re.sub(r"/\*.*?\*/", "", str(segment or ""), flags=re.S)
    text = re.sub(r"//[^\n]*", "", text)
    depth = 0
    index = 0
    break_re = re.compile(r"\bbreak\s*;")
    while index < len(text):
        match = break_re.match(text, index)
        if match:
            if depth == 0:
                return True
            index = match.end()
            continue
        char = text[index]
        if char == "{":
            depth += 1
        elif char == "}":
            depth = max(0, depth - 1)
        index += 1
    return False


def _common_exit_write_is_terminal(
    store: CandidateStore,
    pack: Mapping[str, Any],
    transition: Mapping[str, Any],
    *,
    next_return_write_line: int,
    final_return_line: int,
    common_labels: Mapping[str, int],
) -> bool:
    line = int(transition.get("original_line", 0) or 0)
    if line <= 0:
        return False
    stop = next_return_write_line - 1 if next_return_write_line > line else final_return_line - 1
    stop = max(line, min(stop, final_return_line - 1))
    lines = store.inputs.source_text.splitlines()
    segment = _source_line_window(lines, line, stop)
    if common_labels:
        for label in re.findall(r"\bgoto\s+([A-Za-z_][A-Za-z0-9_]*)\s*;", segment):
            if label in common_labels:
                return True
    controls = list(transition.get("control_context", []) or [])
    if any(str(x.get("control_type", "")).upper() == "SWITCH" for x in controls):
        # A case-local break fixes the local result value on the path that will
        # reach the final common return.  It is not a function exit, but it is
        # terminal for this returned local's branch value.
        if _segment_has_top_level_break(segment):
            return True
    return False


def _and_guard(left: Optional[Mapping[str, Any]], right: Optional[Mapping[str, Any]]) -> Optional[Dict[str, Any]]:
    if left is None:
        return clone_ast(right) if right is not None else None
    if right is None:
        return clone_ast(left)
    return _make_binary("&&", left, right, bool_type())


def _negate_reach_guard(expression: Mapping[str, Any]) -> Dict[str, Any]:
    """Negate a reachability guard while preserving quantified scan shape.

    Dualizing ``exists k; domain && P(k)`` to
    ``forall k; domain ==> !P(k)`` keeps common-exit fall-through conditions
    both solver-friendly and semantically explicit. Other guards use the
    ordinary conservative negation helper.
    """
    current = _unwrap_paren(expression)
    if current.get("node") == "QUANTIFIER" and str(current.get("quantifier", "")) == "\\exists":
        body = _unwrap_paren(current.get("body", {}))
        if body.get("node") == "BINARY" and str(body.get("operator", "")) == "&&":
            negated_body = _make_binary(
                "==>", body.get("left", {}), _negate_guard(body.get("right", {})), bool_type()
            )
        else:
            negated_body = _negate_guard(body)
        return node(
            "QUANTIFIER", bool_type(), quantifier="\\forall",
            variable=str(current.get("variable", "")),
            variable_type=copy.deepcopy(current.get("variable_type", integer_type("integer", "HIGH").to_dict())),
            body=negated_body,
        )
    return _negate_guard(current)


def _build_common_exit_local_result_clauses(
    store: CandidateStore,
    pack: Mapping[str, Any],
    models: PureModelLibrary,
) -> List[str]:
    """Project a single common-exit local result into path clauses.

    This handles a common C idiom that the ordinary straight-line SSA projector
    deliberately rejects: branch-local assignments to a scalar result variable
    followed by ``goto out`` or switch-case ``break`` and one final
    ``return result``.  Terminal branches are removed from the continuing lane,
    so later assignments cannot overwrite a path that already jumped to the
    common exit.  Unknown calls make only their branch value unavailable; they
    do not contaminate unrelated exact branches.
    """
    source = str(pack.get("source_excerpt", "") or "")
    if not re.search(r"\b(?:goto|switch)\b", source):
        return []
    function_id = str(pack.get("target_function_id", ""))
    summary = pack.get("function_summary", {}) or {}
    if not bool(summary.get("local_control_model_complete", True)) or not bool(summary.get("transitive_control_model_complete", True)):
        return []
    context = store.inputs.types.clone_for_function(function_id)
    for name in summary.get("local_symbols", []) or []:
        name = str(name)
        if name and context.type_of(name).kind == "UNKNOWN":
            context.add_local(name, unknown_type(name))
    local_names = set(context.symbols) - context.allowed_interface_symbols()

    returns = _direct_return_transitions(pack)
    if len(returns) != 1:
        return []
    final_return = returns[0]
    final_return_line = int(final_return.get("original_line", 0) or 0)
    raw_return = _parse_semantic_expression(store, final_return.get("value") or final_return.get("expression") or "", context)
    raw_return = _unwrap_paren(raw_return)
    if raw_return.get("node") != "SYMBOL":
        return []
    return_local = str(raw_return.get("name", ""))
    if return_local not in local_names:
        return []

    direct_writes = [
        item for item in _unique_semantic_transitions(pack)
        if item.get("fact_type") == "WRITE"
        and item.get("origin") == "DIRECT_BODY_FACT"
        and int(item.get("original_line", 0) or 0) < final_return_line
    ]
    return_writes = [x for x in direct_writes if str(x.get("target", "")).strip() == return_local]
    if not return_writes:
        return []
    common_labels = _common_exit_labels(store, pack, return_local, final_return_line, direct_writes)
    if "goto" in source and not common_labels:
        return []

    local_values: Dict[str, Dict[str, Any]] = {}
    local_fields: Dict[str, Dict[str, Any]] = {}
    interface_state: Dict[str, Dict[str, Any]] = {}
    reach_guard: Optional[Dict[str, Any]] = None
    exhausted = False
    complete_possible = True
    clauses: List[str] = []
    all_transition_ids: List[str] = []
    all_fact_ids: List[str] = []
    terminal_values: List[Dict[str, Any]] = []

    return_write_lines = [int(x.get("original_line", 0) or 0) for x in return_writes]
    for transition in direct_writes:
        if exhausted:
            break
        target = str(transition.get("target", "") or "").strip()
        if target not in local_names:
            continue
        line = int(transition.get("original_line", 0) or 0)
        value = _parse_semantic_expression(store, transition.get("value") or transition.get("expression") or "", context)
        value, _used, blocked = inline_calls(value, models.models, context, max_depth=MAX_INLINE_DEPTH)
        value = _symbolic_eval(
            value, context=context, local_values=local_values,
            local_fields=local_fields, interface_state=interface_state,
        )
        value_ok = not blocked and not contains_node(value, "CALL") and not contains_node(value, "UNSUPPORTED")

        guard, guard_blocked = _path_guard_ast(
            store, pack, transition, context=context, models=models,
            local_values=local_values, local_fields=local_fields,
            interface_state=interface_state,
        )
        guard_ok = not guard_blocked and (guard is None or (not contains_node(guard, "CALL") and not contains_node(guard, "UNSUPPORTED")))
        if not guard_ok:
            guard = None

        if target != return_local:
            # Only unconditional, exact local aliases are carried forward.  A
            # guarded alias would require a separate path-state partition.
            if value_ok and guard_ok and guard is None:
                local_values[target] = value
            continue

        next_lines = [x for x in return_write_lines if x > line]
        next_line = min(next_lines) if next_lines else final_return_line
        terminal = _common_exit_write_is_terminal(
            store, pack, transition,
            next_return_write_line=next_line,
            final_return_line=final_return_line,
            common_labels=common_labels,
        )
        if not terminal:
            if value_ok and guard_ok and guard is None:
                local_values[target] = value
            elif value_ok and guard_ok and guard is not None and target in local_values:
                # Exact conditional overwrite on the still-continuing lane.
                local_values[target] = node(
                    "CONDITIONAL", node_type(value), condition=clone_ast(guard),
                    then_expression=clone_ast(value), else_expression=clone_ast(local_values[target]),
                )
            else:
                complete_possible = False
            continue

        if not guard_ok:
            # We cannot prove which source paths leave the continuing lane.
            # Stop rather than treating an unresolved guarded terminal write as
            # an unconditional exit.  Already emitted earlier branch clauses
            # remain sound but the partition is incomplete.
            complete_possible = False
            break
        if not value_ok:
            complete_possible = False

        combined_guard = _and_guard(reach_guard, guard)
        if value_ok:
            equality = _make_binary("==", _result_node(context), value, bool_type())
            expression = equality if combined_guard is None else _make_binary("==>", combined_guard, equality, bool_type())
            cid = store.add_clause(
                pack=pack,
                clause_kind="ENSURES",
                expression=expression,
                generation_strategy="COMMON_EXIT_LOCAL_RESULT_PARTITION",
                candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
                source_demand_ids=list(pack.get("demand_ids", [])),
                source_family_ids=list(pack.get("family_ids", [])),
                supported_demand_ids=_return_supported_demands(pack, context),
                source_transition_ids=[str(transition.get("transition_id", ""))],
                source_fact_ids=[str(transition.get("source_relation_id", ""))],
                metadata={
                    "common_exit_projection": True,
                    "terminal_branch": True,
                    "return_local": return_local,
                    "return_relation_set_complete": False,
                },
                context=context,
            )
            if cid:
                clauses.append(cid)
            terminal_values.append(clone_ast(value))
        all_transition_ids.append(str(transition.get("transition_id", "")))
        all_fact_ids.append(str(transition.get("source_relation_id", "")))

        # Whether or not the branch value was representable, a proven terminal
        # guard removes that path from subsequent source-order assignments.
        if guard is None:
            exhausted = True
            break
        reach_guard = _and_guard(reach_guard, _negate_reach_guard(guard))

    if not exhausted and return_local in local_values:
        final_value = local_values[return_local]
        if not contains_node(final_value, "CALL") and not contains_node(final_value, "UNSUPPORTED"):
            equality = _make_binary("==", _result_node(context), final_value, bool_type())
            expression = equality if reach_guard is None else _make_binary("==>", reach_guard, equality, bool_type())
            cid = store.add_clause(
                pack=pack,
                clause_kind="ENSURES",
                expression=expression,
                generation_strategy="COMMON_EXIT_LOCAL_RESULT_PARTITION",
                candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
                source_demand_ids=list(pack.get("demand_ids", [])),
                source_family_ids=list(pack.get("family_ids", [])),
                supported_demand_ids=_return_supported_demands(pack, context),
                source_transition_ids=unique_preserve(all_transition_ids + [str(final_return.get("transition_id", ""))]),
                source_fact_ids=unique_preserve(all_fact_ids + [str(final_return.get("source_relation_id", ""))]),
                metadata={
                    "common_exit_projection": True,
                    "terminal_branch": False,
                    "fallthrough_branch": True,
                    "return_local": return_local,
                    "return_relation_set_complete": False,
                },
                context=context,
            )
            if cid:
                clauses.append(cid)

            # When every terminal branch has a value distinct from this final
            # fall-through value, the return value itself identifies the
            # continuing lane. Emit the converse relation as an exact facet.
            if (
                complete_possible
                and reach_guard is not None
                and terminal_values
                and all(canonical_json(v) != canonical_json(final_value) for v in terminal_values)
            ):
                result_is_final = _make_binary("==", _result_node(context), final_value, bool_type())
                converse = _make_binary("==>", result_is_final, reach_guard, bool_type())
                converse_id = store.add_clause(
                    pack=pack,
                    clause_kind="ENSURES",
                    expression=converse,
                    generation_strategy="COMMON_EXIT_LOCAL_RESULT_PARTITION",
                    candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
                    source_demand_ids=list(pack.get("demand_ids", [])),
                    source_family_ids=list(pack.get("family_ids", [])),
                    supported_demand_ids=_return_supported_demands(pack, context),
                    source_transition_ids=unique_preserve(all_transition_ids + [str(final_return.get("transition_id", ""))]),
                    source_fact_ids=unique_preserve(all_fact_ids + [str(final_return.get("source_relation_id", ""))]),
                    metadata={
                        "common_exit_projection": True,
                        "fallthrough_value_converse": True,
                        "return_local": return_local,
                        "return_relation_set_complete": False,
                    },
                    context=context,
                )
                if converse_id:
                    clauses.append(converse_id)

    # A common-exit projection is marked complete only when every direct write
    # to the returned local was representable and the remaining lane obtained a
    # final value.  Partial exact branches remain useful but do not suppress the
    # Stage-D residual completion/LLM route.
    if clauses:
        complete = complete_possible and ((not exhausted and return_local in local_values) or exhausted)
        for cid in clauses:
            if cid in store.clauses:
                store.clauses[cid].setdefault("metadata", {})["return_relation_set_complete"] = bool(complete)
    return unique_preserve(clauses)


def _build_return_clauses(store: CandidateStore, pack: Mapping[str, Any], models: PureModelLibrary) -> List[str]:
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    returns = sorted(_direct_return_transitions(pack), key=lambda x: (int(x.get("source_order", 0) or 0), str(x.get("transition_id", ""))))
    if context.return_type.is_void or not returns:
        return []
    source_demands = list(pack.get("demand_ids", []))
    source_families = list(pack.get("family_ids", []))
    clauses: List[str] = _generic_return_summary_clauses(store, pack)
    scan_relations = _build_early_exit_scan_result_clauses(store, pack, models)
    if scan_relations:
        return unique_preserve(clauses + scan_relations)
    common_exit_relations = _build_common_exit_local_result_clauses(store, pack, models)
    if common_exit_relations:
        # The ordinary path-sensitive fallback would re-emit the final C local
        # (``\result == local``), which is intentionally out of interface scope.
        # Complete common-exit partitions cover the return slot; partial ones
        # remain explicitly incomplete and therefore keep the residual fallback
        # route open without adding a known-blocked sibling candidate.
        return unique_preserve(clauses + common_exit_relations)
    # A direct return of a loop-carried local cannot be projected from its
    # lexical initializer.  Preserve only structurally derived range/domain
    # summaries and avoid false equalities such as ``\result == 0``.
    loop_carried = _loop_carried_symbols(store, pack)
    loop_dependent = _loop_dependent_local_symbols(store, pack, loop_carried)
    returned_loop_carried = False
    for transition in returns:
        raw_return = store.semantics.normalize_expression(
            transition.get("value") or transition.get("expression") or ""
        )
        ret_ast = parse_expression(raw_return, context)
        relevant = set(free_symbols(ret_ast))
        for path in _effective_path_predicates(pack, transition):
            try:
                relevant.update(free_symbols(_parse_semantic_expression(store, path, context)))
            except Exception:
                # Unknown path syntax is not a basis for an exact loop-sensitive
                # postcondition; generic range/domain summaries remain available.
                returned_loop_carried = True
                break
        if returned_loop_carried or relevant & loop_dependent:
            returned_loop_carried = True
            break
    if returned_loop_carried:
        return unique_preserve(clauses)

    compound_clauses = _build_compound_literal_return_clauses(store, pack, models)
    if compound_clauses:
        return unique_preserve(clauses + compound_clauses)
    aggregate_clauses = _aggregate_local_return_clauses(store, pack, context)
    if aggregate_clauses:
        for cid in aggregate_clauses:
            if cid in store.clauses:
                store.clauses[cid].setdefault("metadata", {})["return_relation_set_complete"] = True
        return unique_preserve(clauses + aggregate_clauses)
    multi_projected = _build_multi_return_local_projection(store, pack, models)
    if multi_projected:
        return unique_preserve(clauses + multi_projected)
    projected_local = _build_local_symbolic_return_clauses(store, pack, models)
    if projected_local:
        return unique_preserve(clauses + projected_local)
    # Prefer a single exact expression model when one is available.  This
    # naturally generalizes many instance observations (min/max/abs/wrappers).
    model = models.models.get(str(pack.get("target_function", "")))
    if model:
        expression, used, blocked = inline_calls(model["expression"], models.models, context, max_depth=MAX_INLINE_DEPTH)
        equality = _make_binary("==", _result_node(context), expression, bool_type())
        risks = []
        if blocked:
            risks.append("RESIDUAL_C_CALL_IN_RETURN_MODEL")
        clause_id = store.add_clause(
            pack=pack,
            clause_kind="ENSURES",
            expression=equality,
            generation_strategy="SYMBOLIC_RETURN_LIFTING",
            candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
            source_demand_ids=source_demands,
            source_family_ids=source_families,
            supported_demand_ids=_return_supported_demands(pack, context),
            source_transition_ids=[str(x.get("transition_id", "")) for x in returns],
            source_fact_ids=list(model.get("source_fact_ids", [])),
            risk_flags=risks,
            metadata={
                "pure_model_function": str(pack.get("target_function", "")),
                "inlined_model_names": unique_preserve(model.get("inlined_model_names", []) + used),
                "generalizes_instance_observations": True,
                "return_relation_set_complete": True,
                "semantic_refinement": store.semantics.refinement_metadata(function_id),
            },
            context=context,
        )
        clauses.append(clause_id)
        return clauses

    # Wrapper functions with writes often return the value of an internal
    # mutator call.  The direct C-call term is not legal ACSL, but Stage C may
    # carry a transitive, call-free return relation such as ``self``.
    simple_transitive: Dict[str, Tuple[Dict[str, Any], Mapping[str, Any]]] = {}
    for transition in pack.get("semantic_transitions", []):
        if transition.get("fact_type") != "RETURN" or transition.get("origin") != "TRANSITIVE_INTERNAL_CALL":
            continue
        candidate = _parse_semantic_expression(store, transition.get("value") or transition.get("expression") or "", context)
        candidate, used, blocked = inline_calls(candidate, models.models, context, max_depth=MAX_INLINE_DEPTH)
        if blocked or contains_node(candidate, "CALL"):
            continue
        symbols = set(free_symbols(candidate))
        if not symbols <= context.allowed_interface_symbols():
            continue
        simple_transitive[render_expression(candidate)] = (candidate, transition)
    if len(simple_transitive) == 1:
        candidate, transition = next(iter(simple_transitive.values()))
        equality = _make_binary("==", _result_node(context), candidate, bool_type())
        clause_id = store.add_clause(
            pack=pack,
            clause_kind="ENSURES",
            expression=equality,
            generation_strategy="SYMBOLIC_RETURN_LIFTING",
            candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
            source_demand_ids=source_demands,
            source_family_ids=source_families,
            supported_demand_ids=_return_supported_demands(pack, context),
            source_transition_ids=[str(transition.get("transition_id", ""))],
            source_fact_ids=[str(transition.get("source_relation_id", ""))],
            metadata={"transitive_wrapper_return": True, "generalizes_instance_observations": True, "return_relation_set_complete": True},
            context=context,
        )
        clauses.append(clause_id)
        return clauses

    # Path-sensitive clauses are valid candidates when Stage B retained exact
    # path predicates.  They remain separate clauses in one contract group.
    for transition in returns:
        value = _parse_semantic_expression(store, transition.get("value") or transition.get("expression") or "", context)
        value, used, blocked = inline_calls(value, models.models, context, max_depth=MAX_INLINE_DEPTH)
        equality = _make_binary("==", _result_node(context), value, bool_type())
        paths = _effective_path_predicates(pack, transition)
        expression = equality
        if paths:
            condition = None
            for path in paths:
                current = _parse_semantic_expression(store, path, context)
                current, used_path, blocked_path = inline_calls(current, models.models, context, max_depth=MAX_INLINE_DEPTH)
                used.extend(used_path); blocked.extend(blocked_path)
                condition = current if condition is None else _make_binary("&&", condition, current, bool_type())
            expression = _make_binary("==>", condition or parse_expression("1", context), equality, bool_type())
        clause_id = store.add_clause(
            pack=pack,
            clause_kind="ENSURES",
            expression=expression,
            generation_strategy="PATH_SENSITIVE_RETURN_LIFTING",
            candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
            source_demand_ids=source_demands,
            source_family_ids=source_families,
            supported_demand_ids=_return_supported_demands(pack, context),
            source_transition_ids=[str(transition.get("transition_id", ""))],
            source_fact_ids=[str(transition.get("source_relation_id", ""))],
            risk_flags=["RESIDUAL_C_CALL_IN_RETURN_MODEL"] if blocked else [],
            metadata={
                "inlined_model_names": unique_preserve(used),
                "path_sensitive": bool(paths),
                "return_relation_set_complete": bool(pack.get("function_summary", {}).get("local_control_model_complete", True)) and not blocked,
            },
            context=context,
        )
        clauses.append(clause_id)
    return clauses




def _indexed_target_pattern(text: str) -> str:
    value = re.sub(r"\s+", "", str(text or ""))
    return re.sub(r"\[[^\[\]]+\]", "[]", value)


def _later_write_overlaps_loop_target(pack: Mapping[str, Any], loop: Mapping[str, Any], target_text: str) -> bool:
    """Whether a post-loop write can invalidate a quantified exit summary."""
    pattern = _indexed_target_pattern(target_text)
    if not pattern:
        return False
    loop_end = int(loop.get("original_end_line", 0) or loop.get("end_line", 0) or 0)
    for transition in pack.get("semantic_transitions", []) or []:
        if str(transition.get("fact_type", "")).upper() != "WRITE":
            continue
        line = int(transition.get("original_line", 0) or 0)
        if loop_end and line and line <= loop_end:
            continue
        if _indexed_target_pattern(str(transition.get("target", ""))) == pattern:
            return True
    return False


def _loop_iteration_aliases(
    store: CandidateStore,
    pack: Mapping[str, Any],
    loop: Mapping[str, Any],
    context: FunctionTypeContext,
) -> Dict[str, Dict[str, Any]]:
    """Return declaration-initialized scalar aliases recomputed each iteration."""
    declared = _loop_declared_body_locals(loop)
    aliases: Dict[str, Dict[str, Any]] = {}
    for raw_update in (loop.get("raw", {}) or {}).get("body_update_expressions", []) or []:
        parts = _assignment_parts(str(raw_update))
        if not parts or parts[1] != "=" or parts[0] not in declared:
            continue
        value = _parse_semantic_expression(store, parts[2], context)
        for _ in range(8):
            updated = substitute_symbols(value, aliases)
            if canonical_json(updated) == canonical_json(value):
                break
            value = updated
        if contains_node(value, "UNSUPPORTED") or contains_node(value, "CALL"):
            continue
        aliases[parts[0]] = value
    return aliases


def _substitute_iteration_aliases(expression: Mapping[str, Any], aliases: Mapping[str, Mapping[str, Any]]) -> Dict[str, Any]:
    result = clone_ast(expression)
    for _ in range(8):
        updated = substitute_symbols(result, aliases)
        if canonical_json(updated) == canonical_json(result):
            return updated
        result = updated
    return result


def _memory_access_roots(expression: Mapping[str, Any]) -> set[str]:
    roots: set[str] = set()
    for current in walk_ast(expression):
        if is_memory_access(current):
            root = _interface_root(current)
            if root:
                roots.add(root)
    return roots


def _build_loop_exit_write_clauses(
    store: CandidateStore,
    pack: Mapping[str, Any],
) -> List[str]:
    """Lift simple induction-indexed loop writes to function postconditions.

    This turns a prefix invariant pattern into its exit summary, e.g.
    ``for(i=0;i<n;i++) a[i]=i`` -> ``forall k; 0<=k<n ==> a[k]==k``.
    Only unit-step, early-control-free, call-free and memory-independent RHS
    loops are handled deterministically.
    """
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    interface_context = store.inputs.types.clone_for_function(function_id, include_locals=False)
    _add_function_locals(context, pack)
    result: List[str] = []

    for loop_id in pack.get("function_summary", {}).get("loop_ids", []) or []:
        loop = store.inputs.loops.get(str(loop_id), {})
        if not loop:
            continue
        loop_pack = dict(pack)
        loop_pack["loop"] = loop
        if _loop_has_early_control(store, loop_pack):
            continue
        dimensions = list(loop.get("progress_dimensions", []) or [])
        if not dimensions:
            continue
        dimension = dimensions[0]
        variable = str(dimension.get("variable", ""))
        initial = str(dimension.get("initializer_expression", ""))
        bound = str(dimension.get("bound_expression", ""))
        direction = str(dimension.get("step_direction", "")).upper()
        magnitude = str(dimension.get("step_magnitude", "1"))
        if (
            not variable or not initial or not bound
            or magnitude not in {"1", "+1"}
            or direction not in {"INCREASE", "INCREASING", "DECREASE", "DECREASING"}
        ):
            continue
        if context.type_of(variable).kind == "UNKNOWN":
            context.add_local(variable, integer_type("integer", "MEDIUM"))

        qname = "__abds_k"
        qnode = node("SYMBOL", integer_type("integer", "HIGH"), name=qname)
        init_ast = parse_expression(initial, context)
        bound_ast = parse_expression(bound, context)
        mutable_roots = _written_roots(loop)
        iteration_aliases = _loop_iteration_aliases(store, pack, loop, context)

        for update in loop.get("raw", {}).get("body_update_expressions", []) or []:
            parts = _assignment_parts(str(update))
            if not parts or parts[1] != "=":
                continue
            target_text, _, value_text = parts
            target_probe = parse_expression(target_text, context)
            if variable not in set(free_symbols(target_probe)) or not any(x.get("node") == "INDEX" for x in walk_ast(target_probe)):
                continue
            if _later_write_overlaps_loop_target(pack, loop, target_text):
                # A later direct write to the same indexed family invalidates a
                # whole-range function postcondition (e.g. initialize a range,
                # then overwrite element 0).  Keep the loop invariant but do not
                # export a stale final-state summary.
                continue
            target = target_probe
            value = _substitute_iteration_aliases(parse_expression(value_text, context), iteration_aliases)
            if contains_node(target, "UNSUPPORTED") or contains_node(value, "UNSUPPORTED"):
                continue
            if contains_node(value, "CALL"):
                continue
            rhs_symbols = set(free_symbols(value)) - {variable}
            if rhs_symbols & ((mutable_roots - {variable}) - set(iteration_aliases)):
                continue
            target_root = _interface_root(target)
            memory_roots = _memory_access_roots(value)
            if target_root and target_root in memory_roots:
                continue
            pointer_memory_roots = {
                root for root in memory_roots
                if root in context.parameter_names and context.type_of(root).is_pointer
            }
            if pointer_memory_roots:
                if any(
                    _loop_parameter_affine_range(store, pack, loop, root, interface_context, access_mode="READ") is None
                    for root in pointer_memory_roots
                ):
                    continue
                if target_root in context.parameter_names and context.type_of(target_root).is_pointer:
                    if _loop_parameter_affine_range(store, pack, loop, target_root, interface_context, access_mode="WRITE") is None:
                        continue

            target_k = substitute_symbols(target, {variable: qnode})
            value_k = substitute_symbols(value, {variable: qnode})
            # The final function contract may only mention public interface
            # symbols plus the bound logical variable.
            free = (set(free_symbols(target_k)) | set(free_symbols(value_k)) |
                    set(free_symbols(init_ast)) | set(free_symbols(bound_ast)))
            if (free - {qname}) - interface_context.allowed_interface_symbols():
                continue

            equality = _make_binary("==", target_k, value_k, bool_type())
            if direction.startswith("INCREAS"):
                lower = _make_binary("<=", init_ast, qnode, bool_type())
                upper = _make_binary("<", qnode, bound_ast, bool_type())
            else:
                lower = _make_binary("<", bound_ast, qnode, bool_type())
                upper = _make_binary("<=", qnode, init_ast, bool_type())
            domain = _make_binary("&&", lower, upper, bool_type())
            quantified = node(
                "QUANTIFIER",
                bool_type(),
                quantifier="\\forall",
                variable=qname,
                variable_type=integer_type("integer", "HIGH").to_dict(),
                body=_make_binary("==>", domain, equality, bool_type()),
            )
            slots = _completion_slots(pack, "WRITE_RELATION", subject=target_text)
            if not slots:
                continue
            cid = store.add_clause(
                pack=pack,
                clause_kind="ENSURES",
                expression=quantified,
                generation_strategy="INDUCTIVE_LOOP_EXIT_WRITE_SUMMARY",
                candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
                source_demand_ids=list(pack.get("demand_ids", [])),
                source_family_ids=list(pack.get("family_ids", [])),
                covered_completion_slot_ids=slots,
                source_transition_ids=[],
                source_fact_ids=[],
                risk_flags=["LOOP_EXIT_SUMMARY_REQUIRES_WP_CERTIFICATION"],
                metadata={
                    "loop_id": str(loop_id),
                    "source_update": str(update),
                    "induction_variable": variable,
                    "function_exit_summary": True,
                },
                context=interface_context,
            )
            if cid:
                result.append(cid)
    return unique_preserve(result)



def _path_context_terms(
    store: CandidateStore,
    pack: Mapping[str, Any],
    transition: Mapping[str, Any],
) -> Tuple[str, ...]:
    """Return a conservative syntactic path cube for context-sensitive SSA reuse.

    A guarded local definition is reusable at a later statement only when every
    source path predicate that guarded the definition occurs verbatim (after the
    Stage-D expression normalizer and redundant outer-parenthesis stripping) in
    the later statement's path.  This deliberately proves only syntactic path
    implication; logically equivalent but differently written predicates are
    left unresolved rather than guessed.
    """
    terms: List[str] = []
    for raw in _effective_path_predicates(pack, transition):
        value = _strip_outer_text_parens(store.semantics.normalize_expression(raw))
        if value and value not in {"1", "true", "\\true"}:
            terms.append(value)
    return tuple(sorted(set(terms)))


def _contextual_history_value(
    history: Mapping[str, Sequence[Tuple[Tuple[str, ...], Mapping[str, Any], int]]],
    key: str,
    current_path: Sequence[str],
) -> Optional[Dict[str, Any]]:
    """Return the latest definition whose guard is syntactically implied here."""
    current = set(current_path)
    candidates = [
        (order, value)
        for required, value, order in history.get(key, [])
        if set(required) <= current
    ]
    if not candidates:
        return None
    _order, value = max(candidates, key=lambda item: item[0])
    return clone_ast(value)


def _contextual_state(
    base: Mapping[str, Mapping[str, Any]],
    history: Mapping[str, Sequence[Tuple[Tuple[str, ...], Mapping[str, Any], int]]],
    current_path: Sequence[str],
) -> Dict[str, Dict[str, Any]]:
    result = {str(key): clone_ast(value) for key, value in base.items()}
    for key in history:
        value = _contextual_history_value(history, key, current_path)
        if value is not None:
            result[str(key)] = value
    return result


def _record_contextual_definition(
    history: MutableMapping[str, List[Tuple[Tuple[str, ...], Dict[str, Any], int]]],
    key: str,
    path_terms: Sequence[str],
    value: Mapping[str, Any],
    order: int,
) -> None:
    if not key:
        return
    history.setdefault(key, []).append((tuple(path_terms), clone_ast(value), int(order)))


def _negate_guard(expression: Mapping[str, Any]) -> Dict[str, Any]:
    current = _unwrap_paren(expression)
    if current.get("node") == "UNARY" and current.get("operator") == "!":
        return clone_ast(current.get("operand", {}))
    return node("UNARY", bool_type(), operator="!", operand=clone_ast(current))


def _guard_conjunction(guards: Sequence[Mapping[str, Any]]) -> Optional[Dict[str, Any]]:
    result: Optional[Dict[str, Any]] = None
    for guard in guards:
        result = clone_ast(guard) if result is None else _make_binary("&&", result, guard, bool_type())
    return result


def _guard_proves_pointer_nonnull(expression: Optional[Mapping[str, Any]], name: str) -> bool:
    """Recognize a small, sound subset of guards that establish ``name != NULL``.

    This is used only to decide whether a guarded post-state dereference is
    well-defined under an explicitly optional pointer contract.  Unknown Boolean
    structure returns False; no general theorem proving is attempted here.
    """
    if expression is None or not name:
        return False
    current = _unwrap_paren(expression)
    kind = current.get("node")
    if kind == "SYMBOL" and str(current.get("name", "")) == name:
        # C truth test ``if (p)``.
        return True
    if kind == "BINARY":
        op = str(current.get("operator", ""))
        left = _unwrap_paren(current.get("left", {}))
        right = _unwrap_paren(current.get("right", {}))
        if op == "&&":
            return _guard_proves_pointer_nonnull(left, name) or _guard_proves_pointer_nonnull(right, name)
        if op == "!=":
            pairs = ((left, right), (right, left))
            for symbol, null in pairs:
                if symbol.get("node") == "SYMBOL" and str(symbol.get("name", "")) == name and null.get("node") == "NULL":
                    return True
    if kind == "UNARY" and str(current.get("operator", "")) == "!":
        operand = _unwrap_paren(current.get("operand", {}))
        if operand.get("node") == "BINARY" and str(operand.get("operator", "")) == "==":
            return _guard_proves_pointer_nonnull(
                _make_binary("!=", operand.get("left", {}), operand.get("right", {}), bool_type()),
                name,
            )
    return False


def _decompose_conditional_relation(
    target: Mapping[str, Any],
    value: Mapping[str, Any],
    *,
    max_facets: int = 8,
) -> Optional[List[Tuple[Optional[Dict[str, Any]], Dict[str, Any]]]]:
    """Split an exact piecewise state transformer into guarded relation facets.

    The transformation is semantics preserving for the Typed-IR CONDITIONAL
    node.  It is intentionally bounded to avoid exponential portfolio growth.
    ``None`` means the expression exceeded the bound; an empty list means there
    was no conditional structure worth decomposing.
    """
    leaves: List[Tuple[List[Dict[str, Any]], Dict[str, Any]]] = []
    saw_conditional = False

    def visit(current: Mapping[str, Any], guards: List[Dict[str, Any]]) -> bool:
        nonlocal saw_conditional
        node_value = _unwrap_paren(current)
        if node_value.get("node") == "CONDITIONAL":
            saw_conditional = True
            if len(leaves) >= max_facets:
                return False
            condition = clone_ast(node_value.get("condition", {}))
            if contains_node(condition, "CALL") or contains_node(condition, "UNSUPPORTED"):
                return False
            if not visit(node_value.get("then_expression", {}), guards + [condition]):
                return False
            if not visit(node_value.get("else_expression", {}), guards + [_negate_guard(condition)]):
                return False
            return True
        if len(leaves) >= max_facets:
            return False
        leaves.append((list(guards), clone_ast(node_value)))
        return True

    if not visit(value, []):
        return None
    if not saw_conditional:
        return []
    result: List[Tuple[Optional[Dict[str, Any]], Dict[str, Any]]] = []
    for guards, leaf in leaves:
        equality = _make_binary("==", target, leaf, bool_type())
        result.append((_guard_conjunction(guards), equality))
    return result

def _build_write_clauses(store: CandidateStore, pack: Mapping[str, Any], models: PureModelLibrary) -> List[str]:
    """Lift source-order writes with path and write-address stabilization.

    D3.1 tracked values but keyed array writes by the post-state index and wrote
    guarded assignments into the state before applying the guard.  That could
    yield relations such as ``a[i] == v`` after ``a[i]=v; i++`` and could make
    early-return writes appear unconditional.  V3.4 evaluates lvalue addresses,
    RHS expressions and guards in the symbolic state that exists *at the write
    point* and composes guarded updates with the previous value.
    """
    writes = _expand_embedded_write_updates(pack)
    if not writes:
        return []
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    interface_context = store.inputs.types.clone_for_function(function_id, include_locals=False)
    _add_function_locals(context, pack)
    params = set(context.parameter_names)
    globals_ = set(store.inputs.types.symbols)
    local_names = set(context.symbols) - context.allowed_interface_symbols()

    interface_values: Dict[str, Dict[str, Any]] = {}
    interface_pending: Dict[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
    interface_targets: Dict[str, Dict[str, Any]] = {}
    original_subject_by_key: Dict[str, str] = {}
    local_values: Dict[str, Dict[str, Any]] = {}
    local_pending: Dict[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
    local_fields: Dict[str, Dict[str, Any]] = {}
    local_field_pending: Dict[str, List[Tuple[Dict[str, Any], Dict[str, Any]]]] = {}
    interface_aliases: Dict[str, Dict[str, Any]] = {}
    # Path-qualified histories let a local definition be reused only on paths
    # that syntactically imply its defining guard.  They also provide the
    # path-local interface state used while evaluating later RHS/guards, so a
    # write on a disjoint branch cannot contaminate another branch.
    local_history: Dict[str, List[Tuple[Tuple[str, ...], Dict[str, Any], int]]] = defaultdict(list)
    local_field_history: Dict[str, List[Tuple[Tuple[str, ...], Dict[str, Any], int]]] = defaultdict(list)
    interface_history: Dict[str, List[Tuple[Tuple[str, ...], Dict[str, Any], int]]] = defaultdict(list)
    transition_ids_by_target: Dict[str, List[str]] = defaultdict(list)
    source_fact_ids_by_target: Dict[str, List[str]] = defaultdict(list)
    blocked_calls_by_target: Dict[str, List[str]] = defaultdict(list)
    inlined_models_by_target: Dict[str, List[str]] = defaultdict(list)
    # A function-level exact postcondition must not freeze a loop-carried local
    # at its pre-loop initializer.  Track interface cells whose most recent
    # symbolic update still depends on a variable mutated by any loop in this
    # function.  A later unconditional loop-independent write can safely
    # overwrite and clear that dependency (e.g. array initialization followed
    # by one final fixed-index assignment).
    loop_carried_symbols = _loop_carried_symbols(store, pack)
    # Include locals whose current value is transitively defined from a
    # loop-carried fixed point.  These locals must not be substituted with a
    # stale pre-loop definition when building a function-level exact write
    # postcondition.
    loop_dependent_local_symbols = _loop_dependent_local_symbols(
        store, pack, loop_carried_symbols
    )
    loop_dependent_targets: set[str] = set()

    for transition in writes:
        target_text = str(transition.get("target", "") or "").strip()
        value_text = str(transition.get("value", "") or "").strip()
        operator = str(transition.get("operator", "=") or "=")
        source_order = int(transition.get("source_order", 0) or 0)
        path_terms = _path_context_terms(store, pack, transition)
        active_local_values = _contextual_state(local_values, local_history, path_terms)
        active_local_fields = _contextual_state(local_fields, local_field_history, path_terms)
        # Do not use the globally merged conditional state while evaluating a
        # statement on one concrete source path.  Only earlier writes whose
        # guards are syntactically implied by the current path are visible.
        active_interface_values = _contextual_state({}, interface_history, path_terms)

        target = _parse_semantic_expression(store, target_text, context)
        value = _parse_semantic_expression(store, value_text, context)
        # Preserve raw local dependencies before symbolic substitution.  A
        # post-loop write such as ``obj->v = x`` must not become
        # ``obj->v == \old(obj->v)`` merely because ``x`` was initialized from
        # obj->v before being updated in a loop whose fixed point is unknown.
        raw_value_symbols = set(free_symbols(value))
        raw_local_fixed_point_dependency = bool(
            raw_value_symbols & loop_dependent_local_symbols
        )
        if interface_aliases:
            target = substitute_symbols(target, interface_aliases)
            value = substitute_symbols(value, interface_aliases)
        value, used_models, blocked = inline_calls(value, models.models, context, max_depth=MAX_INLINE_DEPTH)
        value = _symbolic_eval(
            value, context=context, local_values=active_local_values,
            local_fields=active_local_fields, interface_state=active_interface_values,
        )
        # Stage-B path predicates describe the control decision at the branch
        # point.  Writes performed later inside that branch must not rewrite the
        # predicate retroactively (e.g. balance -= amount must not change the
        # earlier isValid_balance(balance, amount) test).  Local aliases are
        # still projected, but mutable interface reads in guards are anchored to
        # function entry by passing an empty interface state.
        guard, guard_blocked = _path_guard_ast(
            store, pack, transition, context=context, models=models,
            local_values=active_local_values, local_fields=active_local_fields,
            interface_state={},
        )
        # Preserve the dependency view before local-state substitution.  If a
        # write address, RHS, or control predicate mentions a loop-carried
        # variable, projecting the update to a function-level exact ENSURES is
        # unsound unless a later unconditional write replaces the same cell.
        # Loop-specific invariants/exit summaries handle the iterative relation.
        raw_loop_dependency = bool(
            loop_carried_symbols
            & (set(free_symbols(target)) | set(free_symbols(value)) | (set(free_symbols(guard)) if guard is not None else set()))
        )
        root = _interface_root(target)
        # C parameters that are not pointers are passed by value.  Assigning the
        # parameter itself or one of its aggregate fields therefore mutates only
        # the callee-local copy and must never become a caller-visible ENSURES.
        # Keep those writes in the same symbolic local-state channel used for
        # ordinary locals so an aggregate returned by value can still be
        # projected field-by-field onto \result.
        by_value_params = {
            name for name in params
            if not context.type_of(name).is_pointer
        }
        is_local = (
            root in local_names
            or root in by_value_params
            or (bool(root) and root not in params and root not in globals_)
        )

        # Local scalar/aggregate aliases participate in subsequent symbolic
        # evaluation but never become legal function-contract symbols.
        if is_local and target.get("node") == "SYMBOL":
            key = root
            if operator in {"+=", "-=", "*=", "/=", "%="}:
                previous = local_values.get(key)
                if previous is None:
                    continue
                value = _make_binary(operator[0], previous, value, node_type(target))
            if not blocked and not guard_blocked and not contains_node(value, "CALL"):
                _assign_symbolic_cell(local_values, local_pending, key, value, guard)
                _record_contextual_definition(local_history, key, path_terms, value, source_order)
                rhs_symbols = set(free_symbols(value))
                if (
                    guard is None
                    and node_type(value).kind in {"POINTER", "ARRAY"}
                    and rhs_symbols
                    and rhs_symbols <= (params | globals_)
                ):
                    interface_aliases[root] = value
                elif root in interface_aliases:
                    interface_aliases.pop(root, None)
                if node_type(target).kind == "UNKNOWN" and node_type(value).kind != "UNKNOWN":
                    context.add_local(root, node_type(value))
            continue

        if is_local and is_memory_access(_unwrap_paren(target)):
            key = render_expression(_unwrap_paren(target))
            if operator in {"+=", "-=", "*=", "/=", "%="}:
                previous = active_local_fields.get(key)
                if previous is None:
                    continue
                value = _make_binary(operator[0], previous, value, node_type(target))
            if not blocked and not guard_blocked and not contains_node(value, "CALL"):
                _assign_symbolic_cell(local_fields, local_field_pending, key, value, guard)
                _record_contextual_definition(local_field_history, key, path_terms, value, source_order)
            continue

        if root not in params and root not in globals_:
            store.diagnostic(
                "WRITE_TARGET_OUTSIDE_INTERFACE_SCOPE",
                "write transition target is neither a parameter-rooted lvalue nor a known global",
                severity="WARNING",
                target_pack_id=pack.get("target_pack_id"),
                target=target_text,
            )
            continue

        stable_target = _stabilize_lvalue(
            target, context=context, local_values=active_local_values,
            local_fields=active_local_fields, interface_state=active_interface_values,
        )
        if set(free_symbols(stable_target)) - interface_context.allowed_interface_symbols():
            # Usually a loop-local index.  Loop exit summaries/Stage E handle
            # these; never promote a local address into a function contract.
            continue
        target_key = render_expression(stable_target)
        if not target_key:
            continue
        if raw_loop_dependency or raw_local_fixed_point_dependency:
            loop_dependent_targets.add(target_key)
        elif guard is None:
            # An unconditional loop-independent assignment establishes a fresh
            # exact value for this cell and dominates any earlier iterative
            # approximation of the same stabilized lvalue.
            loop_dependent_targets.discard(target_key)
        if operator in {"+=", "-=", "*=", "/=", "%="}:
            previous = active_interface_values.get(target_key, make_old(stable_target))
            value = _make_binary(operator[0], previous, value, node_type(stable_target))
        if guard is not None and target_key not in interface_values:
            interface_values[target_key] = make_old(stable_target)
        if blocked or guard_blocked or contains_node(value, "CALL"):
            blocked_calls_by_target[target_key].extend(blocked)
            blocked_calls_by_target[target_key].extend(guard_blocked)
            continue
        _assign_symbolic_cell(
            interface_values, interface_pending, target_key, value, guard
        )
        _record_contextual_definition(interface_history, target_key, path_terms, value, source_order)
        interface_targets[target_key] = stable_target
        original_subject_by_key[target_key] = target_text
        transition_ids_by_target[target_key].append(str(transition.get("transition_id", "")))
        source_fact_ids_by_target[target_key].append(str(transition.get("source_relation_id", "")))
        inlined_models_by_target[target_key].extend(str(x) for x in used_models if str(x))

    clauses: List[str] = []
    source_demands = list(pack.get("demand_ids", []))
    source_families = list(pack.get("family_ids", []))
    pointer_param_names = {
        str(p.get("name", ""))
        for p in pack.get("function", {}).get("parameters", [])
        if int(p.get("pointer_depth", 0) or 0) > 0 and str(p.get("name", ""))
    }
    written_pointer_roots = {
        _interface_root(ast)
        for ast in interface_targets.values()
        if _interface_root(ast) in pointer_param_names
    }
    alias_risk = len(written_pointer_roots) > 1
    refinement = store.semantics.refinement_metadata(function_id)

    for target_key in sorted(interface_targets):
        target = interface_targets[target_key]
        final_value = interface_values.get(target_key)
        if final_value is None:
            continue
        if target_key in loop_dependent_targets:
            store.diagnostic(
                "FUNCTION_WRITE_PROJECTION_LOOP_STATE_UNRESOLVED",
                "function-level exact write relation suppressed because the final symbolic cell still depends on loop-carried state",
                severity="INFO",
                target_pack_id=pack.get("target_pack_id"),
                final_lvalue=target_key,
                loop_carried_symbols=sorted(loop_carried_symbols),
            )
            continue
        equality = _make_binary("==", target, final_value, bool_type())
        risks: List[str] = []
        if alias_risk:
            risks.append("ALIAS_SENSITIVE_SYMBOLIC_WRITE_MODEL")
        blocked = unique_preserve(blocked_calls_by_target.get(target_key, []))
        if blocked:
            risks.append("RESIDUAL_C_CALL_IN_WRITE_MODEL")
        if not bool(refinement.get("effect_closed", False)):
            risks.append("UNKNOWN_CALL_EFFECT")
        if not bool(refinement.get("control_closed", False)):
            risks.append("INCOMPLETE_TRANSITIVE_CONTROL_MODEL")
        subject = original_subject_by_key.get(target_key, target_key)
        target_root = _interface_root(target)
        optional_deref_target = (
            target_root in pointer_param_names
            and is_memory_access(_unwrap_paren(target))
            and _source_explicitly_null_tests_parameter(str(pack.get("source_excerpt", "") or ""), target_root)
        )
        # An unconditional equality containing ``*p``/``p[i]`` is not a valid
        # interface claim when the source intentionally accepts p==NULL.  Keep
        # only positive guarded facets whose antecedent establishes non-nullness;
        # the companion conditional REQUIRES emitted by safety closure then
        # supplies actual validity on that path.
        clause_id = "" if optional_deref_target else store.add_clause(
            pack=pack,
            clause_kind="ENSURES",
            expression=equality,
            generation_strategy="STATE_STABLE_PATH_CONDITIONED_WRITE_PROJECTION_V3",
            candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
            source_demand_ids=source_demands,
            source_family_ids=source_families,
            supported_demand_ids=_write_supported_demands(pack, context, target),
            covered_completion_slot_ids=(
                _completion_slots(pack, "WRITE_RELATION", subject=subject)
                if not risks else []
            ),
            source_transition_ids=transition_ids_by_target[target_key],
            source_fact_ids=source_fact_ids_by_target[target_key],
            risk_flags=risks,
            metadata={
                "symbolic_execution": "ENTRY_STABLE_SEQUENTIAL_SOURCE_ORDER_WITH_GUARDS_V3",
                "final_lvalue": target_key,
                "original_completion_subject": subject,
                "write_address_stabilized": True,
                "mutable_global_reads_entry_stabilized": True,
                "embedded_update_operands_normalized": True,
                "path_conditioned_state_merge": True,
                "local_temporaries_eliminated": sorted(set(local_values) | set(local_history)),
                "path_contextual_local_definitions": True,
                "pure_helper_models_inlined": unique_preserve(inlined_models_by_target.get(target_key, [])),
                "interface_closure_policy": "PATH_IMPLIED_LOCAL_SSA_AND_PURE_HELPER_LOWERING_V1",
                "residual_calls": blocked,
                "contract_scope_excludes_function_locals": True,
                "semantic_refinement": refinement,
            },
            context=interface_context,
        )
        if clause_id:
            clauses.append(clause_id)

        # Retain the exact compact state transformer above, but also expose a
        # bounded semantics-equivalent guarded basis.  These smaller facets are
        # easier for WP to certify independently and align with caller-visible
        # path semantics without consulting any oracle representation.
        facets = _decompose_conditional_relation(target, final_value, max_facets=8)
        if facets:
            facet_ids: List[str] = []
            for facet_index, (facet_guard, facet_equality) in enumerate(facets):
                if optional_deref_target and not _guard_proves_pointer_nonnull(facet_guard, target_root):
                    continue
                facet_expression = (
                    _make_binary("==>", facet_guard, facet_equality, bool_type())
                    if facet_guard is not None else facet_equality
                )
                facet_id = store.add_clause(
                    pack=pack,
                    clause_kind="ENSURES",
                    expression=facet_expression,
                    generation_strategy="INTERFACE_CLOSED_PATH_FACET_DECOMPOSITION_V1",
                    candidate_strength=CandidateStrength.EXACT_IMPLEMENTATION_RELATION.value,
                    source_demand_ids=source_demands,
                    source_family_ids=source_families,
                    supported_demand_ids=_write_supported_demands(pack, context, target),
                    covered_completion_slot_ids=(
                        _completion_slots(pack, "WRITE_RELATION", subject=subject)
                        if not risks else []
                    ),
                    source_transition_ids=transition_ids_by_target[target_key],
                    source_fact_ids=source_fact_ids_by_target[target_key],
                    risk_flags=risks,
                    metadata={
                        "facet_of_final_lvalue": target_key,
                        "facet_index": facet_index,
                        "facet_count": len(facets),
                        "decomposition_complete": True,
                        "source_transformer_candidate_id": clause_id,
                        "path_contextual_local_definitions": True,
                        "pure_helper_models_inlined": unique_preserve(inlined_models_by_target.get(target_key, [])),
                        "interface_closure_policy": "PATH_IMPLIED_LOCAL_SSA_AND_PURE_HELPER_LOWERING_V1",
                    },
                    context=interface_context,
                )
                if facet_id:
                    facet_ids.append(facet_id)
            clauses.extend(facet_ids)
    return unique_preserve(clauses)


def _expression_root(text: str) -> str:
    match = re.match(r"\s*\(?\s*\*?\s*([A-Za-z_][A-Za-z0-9_]*)", str(text or ""))
    return match.group(1) if match else ""


def _parse_abstract_range(text: str, context: FunctionTypeContext) -> Optional[Dict[str, Any]]:
    value = re.sub(r"\s+", "", str(text or ""))
    # Stage B may abstract either a whole array or a field family:
    #   a[0..n-1]
    #   p->items[0..p->n-1].field
    # The current Typed IR represents location ranges at the array-object
    # level.  For a field family we therefore conservatively widen to the
    # containing aggregate-array range; this is sound for frame/validity
    # clauses and avoids mis-tokenizing ``0..`` as a floating literal.
    match = re.fullmatch(
        r"(.+?)\[([^\[\]]+)\.\.([^\[\]]+)\](?:(?:\.|->)[A-Za-z_][A-Za-z0-9_]*)*",
        value,
    )
    if not match:
        return None
    base_text, lower, upper = match.groups()
    base = parse_expression(base_text, context)
    if base.get("node") in {"UNSUPPORTED", "CALL"}:
        return None
    lower_ast = parse_expression(lower, context)
    upper_ast = parse_expression(upper, context)
    if contains_node(lower_ast, "UNSUPPORTED") or contains_node(upper_ast, "UNSUPPORTED"):
        return None
    return node(
        "POINTER_RANGE",
        node_type(base),
        base=base,
        lower=lower_ast,
        upper=upper_ast,
    )

def _widen_noninterface_index(
    expression: Mapping[str, Any],
    context: FunctionTypeContext,
    allowed_symbols: set[str],
) -> Optional[Dict[str, Any]]:
    """Conservatively widen a local-indexed memory location to an array range.

    Function frame clauses cannot mention function locals such as ``a`` in
    ``p->v[a]``.  If the indexed base has a statically known C array extent,
    replacing that single element by the containing array range is a sound
    over-approximation for ``assigns`` and keeps the final location in public
    contract scope.
    """
    current = _unwrap_paren(expression)
    kind = current.get("node")
    if kind == "INDEX":
        index = current.get("index", {})
        base = current.get("base", {})
        disallowed = set(free_symbols(index)) - allowed_symbols
        base_type = node_type(base)
        if disallowed and base_type.array_dimensions:
            extent = str(base_type.array_dimensions[0] or "").strip()
            if extent:
                return node(
                    "POINTER_RANGE",
                    base_type,
                    base=clone_ast(base),
                    lower=parse_expression("0", context),
                    upper=parse_expression(f"({extent})-1", context),
                )
        child = _widen_noninterface_index(base, context, allowed_symbols)
        return child
    if kind == "FIELD":
        return _widen_noninterface_index(current.get("base", {}), context, allowed_symbols)
    if kind == "UNARY" and current.get("operator") == "*":
        return _widen_noninterface_index(current.get("operand", {}), context, allowed_symbols)
    return None


def _side_effected_static_array_range(
    text: str,
    body_context: FunctionTypeContext,
    interface_context: FunctionTypeContext,
) -> Optional[Dict[str, Any]]:
    """Widen an indexed write with ++/-- in its index to the whole C array.

    ``assigns`` must not preserve an update operator in a location term.  When
    the indexed base has a source-declared static extent, the containing array
    is a sound frame over-approximation.  Pointer-only bases with no source
    extent remain unresolved rather than inventing a bound.
    """
    value = str(text or "").strip()
    if "++" not in value and "--" not in value:
        return None
    match = re.match(r"^(?P<base>.+?)\[(?P<index>[^\[\]]+)\](?P<suffix>(?:\.|->).+)?$", value)
    if not match or ("++" not in match.group("index") and "--" not in match.group("index")):
        return None
    try:
        base = parse_expression(match.group("base").strip(), body_context)
    except Exception:
        return None
    base_type = node_type(base)
    dimensions = list(base_type.array_dimensions or ())
    if not dimensions:
        return None
    extent = str(dimensions[0] or "").strip()
    if not extent:
        return None
    try:
        lower = parse_expression("0", interface_context)
        upper = parse_expression(f"({extent})-1", interface_context)
    except Exception:
        return None
    if (set(free_symbols(base)) | set(free_symbols(upper))) - interface_context.allowed_interface_symbols():
        return None
    return node("POINTER_RANGE", base_type, base=base, lower=lower, upper=upper)


def _frame_targets_from_evidence(
    store: CandidateStore,
    pack: Mapping[str, Any],
    body_context: FunctionTypeContext,
    interface_context: FunctionTypeContext,
) -> Tuple[List[Dict[str, Any]], List[str]]:
    """Recover a conservative public-scope frame from summaries + direct writes."""
    summary = pack.get("function_summary", {})
    raw_values = list(
        summary.get("transitive_write_expressions", [])
        or summary.get("effect_write_expressions", [])
        or []
    )
    transitions = sorted(
        _all_write_transitions(pack),
        key=lambda x: (
            int(x.get("source_order", 0) or 0),
            int(x.get("original_line", 0) or 0),
            str(x.get("transition_id", "")),
        ),
    )
    raw_values.extend(str(t.get("target", "")) for t in transitions if str(t.get("target", "")))

    params = set(body_context.parameter_names)
    globals_ = set(store.inputs.types.symbols)
    allowed = interface_context.allowed_interface_symbols()
    local_names = (
        set(body_context.symbols) - allowed
    ) | {
        str(x) for x in (summary.get("local_symbols", []) or []) if str(x)
    }
    aliases: Dict[str, Dict[str, Any]] = {}
    targets: Dict[str, Dict[str, Any]] = {}
    unresolved: List[str] = []

    # Seed caller-visible affine loop write regions before processing individual
    # loop-varying lvalues.
    for parameter in pack.get("function", {}).get("parameters", []) or []:
        name = str(parameter.get("name", ""))
        if not name or int(parameter.get("pointer_depth", 0) or 0) <= 0:
            continue
        region = _parameter_access_region(store, pack, name, interface_context, access_mode="WRITE")
        if region is None:
            continue
        rendered_region = render_expression(region)
        if rendered_region:
            targets[rendered_region] = region

    # Learn stable local pointer/array aliases in source order (e.g. xs=p->xs).
    for transition in transitions:
        target_text = str(transition.get("target", "")).strip()
        value_text = str(transition.get("value", "")).strip()
        target = parse_expression(target_text, body_context)
        value = parse_expression(value_text, body_context)
        if aliases:
            target = substitute_symbols(target, aliases)
            value = substitute_symbols(value, aliases)
        root = _interface_root(target)
        if target.get("node") == "SYMBOL" and root not in params and root not in globals_:
            rhs_symbols = set(free_symbols(value))
            if (
                node_type(value).kind in {"POINTER", "ARRAY"}
                and rhs_symbols
                and rhs_symbols <= (params | globals_)
            ):
                aliases[root] = value
            elif root in aliases:
                aliases.pop(root, None)

    for text in raw_values:
        text = str(text or "").strip()
        if not text:
            continue
        original = _parse_abstract_range(text, body_context) or parse_expression(text, body_context)
        original_root = _interface_root(original)
        # Assigning a local alias variable itself (e.g. ``m = m_ptr``) never
        # writes caller-visible state.  Alias substitution is only legal when
        # that local is subsequently dereferenced/indexed.
        if original.get("node") == "SYMBOL" and original_root in local_names:
            continue
        widened_update = _struct_owned_dynamic_range(store, text, interface_context)
        if widened_update is None:
            widened_update = _side_effected_static_array_range(
                text, body_context, interface_context
            )
        parsed = widened_update or original
        if aliases and widened_update is None:
            parsed = substitute_symbols(parsed, aliases)
        symbols = set(free_symbols(parsed))
        root = _interface_root(parsed)

        # Ordinary locals and by-value parameters do not modify caller-visible
        # state.  Aggregate field writes through a by-value parameter (e.g.
        # ``rect.x = ...``) are local C-object mutations and must not become a
        # function frame.  Pointer parameters remain caller-visible memory roots.
        if root in params and not body_context.type_of(root).is_pointer:
            continue
        if root not in params and root not in globals_:
            if not body_context.type_of(root).is_pointer:
                continue

        if symbols <= allowed:
            candidate = parsed
        else:
            candidate = _widen_noninterface_index(parsed, interface_context, allowed)
            if candidate is None or (set(free_symbols(candidate)) - allowed):
                # A memory access through an unresolved local pointer alias may
                # represent externally visible state, so fail closed rather
                # than silently omitting it from the frame.
                if is_memory_access(_unwrap_paren(parsed)) or root not in params | globals_:
                    unresolved.append(text)
                continue
        rendered = render_expression(candidate)
        if rendered:
            targets[rendered] = candidate

    represented_roots = {
        _interface_root(item)
        for item in targets.values()
        if _interface_root(item)
    }
    unresolved = [
        text for text in unresolved
        if _expression_root(text) not in represented_roots
    ]
    return list(targets.values()), unique_preserve(unresolved)


def _build_frame_clause(store: CandidateStore, pack: Mapping[str, Any]) -> Optional[str]:
    function_id = str(pack.get("target_function_id", ""))
    body_context = store.inputs.types.clone_for_function(function_id)
    interface_context = store.inputs.types.clone_for_function(function_id, include_locals=False)
    _add_function_locals(body_context, pack)
    summary = pack.get("function_summary", {})
    refinement = store.semantics.refinement_metadata(function_id)
    unknown_effect = not bool(refinement.get("effect_closed", False))
    control_closed = bool(refinement.get("control_closed", False))
    targets, unresolved = _frame_targets_from_evidence(
        store, pack, body_context, interface_context
    )
    risks: List[str] = []
    completeness = "SOURCE_REFINED_CLOSED_WORLD"
    if unknown_effect:
        completeness = "UNKNOWN"
        risks.append("UNKNOWN_CALL_EFFECT")
    if not control_closed:
        completeness = "PARTIAL"
        risks.append("INCOMPLETE_TRANSITIVE_CONTROL_MODEL")
    if unresolved:
        completeness = "PARTIAL"
        risks.append("UNRESOLVED_LOCAL_POINTER_OR_FRAME_LOCATION")
    return store.add_clause(
        pack=pack,
        clause_kind="ASSIGNS",
        assigns_targets=targets,
        generation_strategy="STATE_STABLE_SOURCE_DERIVED_FRAME_WITH_WIDENING_V2",
        candidate_strength=CandidateStrength.PROVISIONAL_FRAME.value,
        source_demand_ids=list(pack.get("demand_ids", [])),
        source_family_ids=list(pack.get("family_ids", [])),
        supported_demand_ids=_frame_supported_demands(store, pack),
        covered_completion_slot_ids=_completion_slots(pack, "FUNCTION_FRAME") if not risks else [],
        source_fact_ids=[],
        risk_flags=risks,
        metadata={
            "frame_completeness": completeness,
            "unknown_call_effect": unknown_effect,
            "interface_scope_widening": True,
            "side_effected_static_array_index_widening": True,
            "local_alias_assignments_excluded": True,
            "unresolved_frame_locations": unresolved,
            "semantic_refinement": refinement,
        },
        context=interface_context,
    )


def _source_explicitly_null_tests_parameter(source: str, name: str) -> bool:
    """Whether the pointer object itself is explicitly compared with null.

    Do not confuse pointee-value tests such as ``*p == 0`` or ``p->x == 0``
    with pointer-null tests.  The previous lexical matcher admitted the former
    because ``p == 0`` is a substring of ``*p == 0``.  That weakened required
    validity to ``p==NULL || \valid(p)`` even when the function unconditionally
    dereferenced ``p``.
    """
    if not source or not name:
        return False
    escaped = re.escape(name)
    # A direct pointer token must not be immediately dereferenced/field/indexed.
    direct = rf"(?<![A-Za-z0-9_*]){escaped}(?![A-Za-z0-9_])"
    patterns = (
        rf"{direct}\s*(?!->|\[)\s*==\s*(?:NULL|0)\b",
        rf"{direct}\s*(?!->|\[)\s*!=\s*(?:NULL|0)\b",
        rf"(?:NULL|0)\s*==\s*{direct}(?!\s*(?:->|\[))",
        rf"(?:NULL|0)\s*!=\s*{direct}(?!\s*(?:->|\[))",
        rf"!\s*\(?\s*{direct}\s*\)?(?!\s*(?:->|\[))",
    )
    return any(re.search(pattern, source) for pattern in patterns)



def _integer_literal_value(ast: Mapping[str, Any]) -> Optional[int]:
    current = _unwrap_paren(ast)
    if current.get("node") == "CAST":
        child = current.get("expression", {})
        return _integer_literal_value(child) if isinstance(child, Mapping) else None
    if current.get("node") == "UNARY" and str(current.get("operator", "")) in {"+", "-"}:
        child = current.get("operand", {})
        value = _integer_literal_value(child) if isinstance(child, Mapping) else None
        if value is None:
            return None
        return value if str(current.get("operator")) == "+" else -value
    if current.get("node") != "LITERAL":
        return None
    text = str(current.get("text", "") or "").strip()
    text = re.sub(r"(?i)(?:ull|llu|ul|lu|ll|u|l)+$", "", text)
    try:
        return int(text, 0)
    except Exception:
        return None


def _affine_index_form(ast: Mapping[str, Any], variable: str) -> Optional[Tuple[int, int]]:
    """Return ``(coefficient, offset)`` for a bounded integer affine index."""
    current = _unwrap_paren(ast)
    kind = str(current.get("node", ""))
    if kind == "CAST":
        child = current.get("expression", {})
        return _affine_index_form(child, variable) if isinstance(child, Mapping) else None
    if kind == "SYMBOL":
        return (1, 0) if str(current.get("name", "")) == variable else None
    literal = _integer_literal_value(current)
    if literal is not None:
        return (0, literal)
    if kind == "UNARY" and str(current.get("operator", "")) in {"+", "-"}:
        child = current.get("operand", {})
        form = _affine_index_form(child, variable) if isinstance(child, Mapping) else None
        if form is None:
            return None
        return form if str(current.get("operator")) == "+" else (-form[0], -form[1])
    if kind != "BINARY":
        return None
    op = str(current.get("operator", ""))
    left = current.get("left", {})
    right = current.get("right", {})
    if not isinstance(left, Mapping) or not isinstance(right, Mapping):
        return None
    if op in {"+", "-"}:
        a = _affine_index_form(left, variable)
        b = _affine_index_form(right, variable)
        if a is None or b is None:
            return None
        return (a[0] + b[0], a[1] + b[1]) if op == "+" else (a[0] - b[0], a[1] - b[1])
    if op == "*":
        lc = _integer_literal_value(left)
        rc = _integer_literal_value(right)
        if lc is not None:
            form = _affine_index_form(right, variable)
            return None if form is None else (lc * form[0], lc * form[1])
        if rc is not None:
            form = _affine_index_form(left, variable)
            return None if form is None else (rc * form[0], rc * form[1])
    return None


def _affine_value_ast(coefficient: int, variable_ast: Mapping[str, Any], offset: int, context: FunctionTypeContext) -> Dict[str, Any]:
    value = clone_ast(variable_ast)
    if coefficient != 1:
        value = _make_binary("*", parse_expression(str(coefficient), context), value, node_type(value))
    if offset > 0:
        value = _make_binary("+", value, parse_expression(str(offset), context), node_type(value))
    elif offset < 0:
        value = _make_binary("-", value, parse_expression(str(-offset), context), node_type(value))
    return value


def _loop_parameter_affine_range(
    store: CandidateStore,
    pack: Mapping[str, Any],
    loop: Mapping[str, Any],
    parameter: str,
    context: FunctionTypeContext,
    *,
    access_mode: str = "ANY",
) -> Optional[Dict[str, Any]]:
    """Recover one contiguous envelope for unit-step affine pointer indexing."""
    dims = list(loop.get("progress_dimensions", []) or [])
    if len(dims) != 1:
        return None
    info = _loop_range_text(store, pack, loop, dims[0])
    if not info:
        return None
    variable, lower_text, upper_text = info
    index_context = store.inputs.types.clone_for_function(str(pack.get("target_function_id", "")))
    _add_function_locals(index_context, pack)
    forms: List[Tuple[int, int]] = []
    pattern = re.compile(rf"\b{re.escape(parameter)}\s*\[([^\[\]]+)\]")
    for raw_update in (loop.get("raw", {}) or {}).get("body_update_expressions", []) or []:
        parts = _assignment_parts(str(raw_update))
        if not parts:
            continue
        lhs, _op, rhs = parts
        texts: List[str] = []
        if access_mode in {"ANY", "WRITE"}:
            texts.append(lhs)
        if access_mode in {"ANY", "READ"}:
            texts.append(rhs)
        for text in texts:
            for match in pattern.finditer(str(text or "")):
                index_ast = _parse_semantic_expression(store, match.group(1), index_context)
                form = _affine_index_form(index_ast, variable)
                if form is None or form[0] <= 0:
                    return None
                forms.append(form)
    if not forms:
        return None
    coefficients = {x[0] for x in forms}
    if len(coefficients) != 1:
        return None
    coefficient = next(iter(coefficients))
    offsets = [x[1] for x in forms]
    lower_i = _parse_semantic_expression(store, lower_text, context)
    upper_i = _parse_semantic_expression(store, upper_text, context)
    lower = _affine_value_ast(coefficient, lower_i, min(offsets), context)
    upper = _affine_value_ast(coefficient, upper_i, max(offsets), context)
    base = parse_expression(parameter, context)
    if (set(free_symbols(lower)) | set(free_symbols(upper))) - context.allowed_interface_symbols():
        return None
    return node("POINTER_RANGE", node_type(base), base=base, lower=lower, upper=upper)


def _constant_parameter_index_range(
    store: CandidateStore,
    pack: Mapping[str, Any],
    parameter: str,
    context: FunctionTypeContext,
    *,
    access_mode: str = "ANY",
) -> Optional[Dict[str, Any]]:
    summary = pack.get("function_summary", {}) or {}
    values: List[str] = []
    if access_mode in {"ANY", "READ"}:
        values.extend(summary.get("abstract_effect_read_expressions", []) or summary.get("effect_read_expressions", []) or [])
    if access_mode in {"ANY", "WRITE"}:
        values.extend(summary.get("abstract_effect_write_expressions", []) or summary.get("effect_write_expressions", []) or [])
    pattern = re.compile(rf"^\s*{re.escape(parameter)}\s*\[([^\[\]]+)\]\s*$")
    indices: List[int] = []
    for text in values:
        match = pattern.match(str(text or ""))
        if not match:
            continue
        value = _integer_literal_value(_parse_semantic_expression(store, match.group(1), context))
        if value is not None:
            indices.append(value)
    if not indices:
        return None
    unique = sorted(set(indices))
    if unique != list(range(unique[0], unique[-1] + 1)):
        return None
    base = parse_expression(parameter, context)
    return node(
        "POINTER_RANGE", node_type(base), base=base,
        lower=parse_expression(str(unique[0]), context),
        upper=parse_expression(str(unique[-1]), context),
    )


def _parameter_access_region(
    store: CandidateStore,
    pack: Mapping[str, Any],
    parameter: str,
    context: FunctionTypeContext,
    *,
    access_mode: str = "ANY",
) -> Optional[Dict[str, Any]]:
    function_id = str(pack.get("target_function_id", ""))
    loop_regions: List[Dict[str, Any]] = []
    for loop in store.inputs.loops.values():
        if str(loop.get("function_id", "")) != function_id:
            continue
        region = _loop_parameter_affine_range(store, pack, loop, parameter, context, access_mode=access_mode)
        if region is not None:
            loop_regions.append(region)
    if len(loop_regions) == 1:
        return loop_regions[0]
    if not loop_regions:
        return _constant_parameter_index_range(store, pack, parameter, context, access_mode=access_mode)
    return None


def _public_loop_range_for_index(
    store: CandidateStore,
    pack: Mapping[str, Any],
    parameter: str,
    access_texts: Sequence[str],
    context: FunctionTypeContext,
) -> Optional[Dict[str, Any]]:
    """Return a public pointer range required by direct loop-indexed access.

    The range is inferred only for ``p[i]`` where ``i`` is a monotone unit-step
    loop dimension with a recoverable initializer and bound.  More complicated
    affine indices remain for proof-guided refinement.
    """
    function_id = str(pack.get("target_function_id", ""))
    affine = _parameter_access_region(store, pack, parameter, context, access_mode="ANY")
    if affine is not None:
        return affine
    direct_indices: set[str] = set()
    for text in access_texts:
        for match in re.finditer(rf"\b{re.escape(parameter)}\s*\[\s*([A-Za-z_][A-Za-z0-9_]*)\s*\]", str(text or "")):
            direct_indices.add(match.group(1))
    if not direct_indices:
        return None
    for loop in store.inputs.loops.values():
        if str(loop.get("function_id", "")) != function_id:
            continue
        for dim in loop.get("progress_dimensions", []) or []:
            variable = str(dim.get("variable", ""))
            if variable not in direct_indices:
                continue
            if str(dim.get("step_direction", "")).upper() not in {"INCREASE", "INCREASING"}:
                continue
            if str(dim.get("step_magnitude", "1")) not in {"1", "+1"}:
                continue
            if str(dim.get("guard_relation", "<")) not in {"<", "LT"}:
                continue
            bound_text = str(dim.get("bound_expression", ""))
            if not bound_text:
                continue
            initial = str(dim.get("initializer_expression", ""))
            if not initial:
                initial = recover_preloop_initializer(
                    str(pack.get("source_excerpt", "") or ""),
                    function_original_line=int((pack.get("function", {}) or {}).get("original_line", 0) or 0),
                    loop_original_line=int(loop.get("original_line", 0) or 0),
                    variable=variable,
                )
            initial = initial or "0"
            lower = _parse_semantic_expression(store, initial, context)
            bound = _preloop_bound_expression(store, pack, loop, bound_text, context)
            if not bound:
                continue
            upper = _make_binary("-", bound, parse_expression("1", context), node_type(bound))
            base = parse_expression(parameter, context)
            return node("POINTER_RANGE", node_type(base), base=base, lower=lower, upper=upper)
    return None


def _nested_pointer_validity_clauses(store: CandidateStore, pack: Mapping[str, Any]) -> List[str]:
    """Require validity of pointer-valued fields that are actually dereferenced."""
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id, include_locals=False)
    texts = list(_transition_expression_texts(pack))
    summary = pack.get("function_summary", {})
    texts += list(summary.get("transitive_read_expressions", []) or [])
    texts += list(summary.get("transitive_write_expressions", []) or [])
    expressions: Dict[str, Dict[str, Any]] = {}
    for text in texts:
        raw = str(text or "")
        # *p->q, *(p->q), p->q->r all require the intermediate pointer p->q.
        candidates = re.findall(r"\*\s*\(?\s*([A-Za-z_][A-Za-z0-9_]*(?:->\s*[A-Za-z_][A-Za-z0-9_]*)+)\s*\)?", raw)
        candidates += re.findall(r"([A-Za-z_][A-Za-z0-9_]*(?:->\s*[A-Za-z_][A-Za-z0-9_]*)+)\s*->\s*[A-Za-z_][A-Za-z0-9_]*", raw)
        for candidate in candidates:
            candidate = re.sub(r"\s+", "", candidate)
            ast = parse_expression(candidate, context)
            if node_type(ast).is_pointer and not contains_node(ast, "UNSUPPORTED"):
                expressions[render_expression(ast)] = ast
    result: List[str] = []
    for rendered, ast in expressions.items():
        pred = node("ACSL_PREDICATE", bool_type(), name="\\valid", arguments=[ast])
        cid = store.add_clause(
            pack=pack, clause_kind="REQUIRES", expression=pred,
            generation_strategy="NESTED_POINTER_DEREFERENCE_SAFETY",
            candidate_strength=CandidateStrength.SUPPORT_PRECONDITION.value,
            source_demand_ids=[], source_family_ids=list(pack.get("family_ids", [])),
            risk_flags=["CALLER_ESTABLISHMENT_REQUIRED"],
            metadata={"nested_pointer": rendered}, context=context,
        )
        if cid:
            result.append(cid)
    return unique_preserve(result)



def _aggregate_fields_for_root(context: FunctionTypeContext, root: str) -> Mapping[str, CType]:
    ctype = context.type_of(root)
    aggregate = ctype.dereference() if ctype.is_pointer else ctype
    name = aggregate.aggregate_name
    if not name and aggregate.base.startswith("struct "):
        name = aggregate.base.split(None, 1)[1]
    if not name and aggregate.base.startswith("union "):
        name = aggregate.base.split(None, 1)[1]
    return context.env.aggregates.get(name, {}) if name else {}


def _struct_index_capacity_model(
    store: CandidateStore,
    context: FunctionTypeContext,
    root: str,
    index_field: str,
) -> Optional[Tuple[str, str, str]]:
    """Recover (array_field, capacity_field, static_extent) for one state index.

    The model is accepted only when the program itself supplies both witnesses:
    an indexed aggregate access ``x->a[x->i]`` and a modulo-normalizing update
    ``x->i = (...) % x->n``.  Matching is field-structural rather than tied to
    any identifier spelling, so the rule applies to generic ring/circular state.
    """
    fields = _aggregate_fields_for_root(context, root)
    if not fields or index_field not in fields:
        return None
    source = str(store.inputs.source_text or "")
    idx = re.escape(index_field)
    access_re = re.compile(
        rf"(?P<obj>[A-Za-z_][A-Za-z0-9_]*)\s*->\s*(?P<array>[A-Za-z_][A-Za-z0-9_]*)\s*"
        rf"\[\s*(?P=obj)\s*->\s*{idx}\s*\]"
    )
    arrays = {m.group("array") for m in access_re.finditer(source) if m.group("array") in fields}
    if len(arrays) != 1:
        return None
    array_field = next(iter(arrays))
    array_type = fields.get(array_field)
    dims = list(array_type.array_dimensions or ()) if array_type is not None else []
    if not dims or not str(dims[0]).strip():
        return None
    extent = str(dims[0]).strip()

    update_re = re.compile(
        rf"(?P<obj>[A-Za-z_][A-Za-z0-9_]*)\s*->\s*{idx}\s*=\s*[^;]*?%\s*"
        rf"\(?\s*(?P=obj)\s*->\s*(?P<cap>[A-Za-z_][A-Za-z0-9_]*)\s*\)?"
    )
    capacities = {m.group("cap") for m in update_re.finditer(source) if m.group("cap") in fields}
    if len(capacities) != 1:
        return None
    return array_field, next(iter(capacities)), extent


def _struct_owned_dynamic_range(
    store: CandidateStore,
    text: str,
    context: FunctionTypeContext,
) -> Optional[Dict[str, Any]]:
    compact = re.sub(r"\s+", "", str(text or ""))
    match = re.fullmatch(
        r"(?P<root>[A-Za-z_][A-Za-z0-9_]*)->(?P<array>[A-Za-z_][A-Za-z0-9_]*)"
        r"\[(?P=root)->(?P<index>[A-Za-z_][A-Za-z0-9_]*)\]",
        compact,
    )
    if not match:
        return None
    root, array_field, index_field = match.group("root"), match.group("array"), match.group("index")
    model = _struct_index_capacity_model(store, context, root, index_field)
    if not model or model[0] != array_field:
        return None
    _array, capacity_field, _extent = model
    base = parse_expression(f"{root}->{array_field}", context)
    cap = parse_expression(f"{root}->{capacity_field}", context)
    upper = _make_binary("-", cap, parse_expression("1", context), node_type(cap))
    return node(
        "POINTER_RANGE", node_type(base), base=base,
        lower=parse_expression("0", context), upper=upper,
    )


def _struct_state_range_clauses(
    store: CandidateStore,
    pack: Mapping[str, Any],
    *,
    clause_kind: str = "REQUIRES",
) -> List[str]:
    """Lift source-proven modulo-normalized aggregate indices to interface bounds."""
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(
        function_id, include_locals=(clause_kind.startswith("LOOP_"))
    )
    summary = pack.get("function_summary", {})
    texts = unique_preserve(
        list(summary.get("transitive_read_expressions", []) or [])
        + list(summary.get("transitive_write_expressions", []) or [])
        + list(summary.get("read_expressions", []) or [])
        + list(summary.get("write_expressions", []) or [])
    )
    pairs: set[Tuple[str, str]] = set()
    for text in texts:
        for m in re.finditer(
            r"\b([A-Za-z_][A-Za-z0-9_]*)\s*->\s*([A-Za-z_][A-Za-z0-9_]*)",
            str(text or ""),
        ):
            root, field = m.group(1), m.group(2)
            if _struct_index_capacity_model(store, context, root, field):
                pairs.add((root, field))
    result: List[str] = []
    emitted: set[str] = set()
    for root, index_field in sorted(pairs):
        model = _struct_index_capacity_model(store, context, root, index_field)
        if not model:
            continue
        array_field, capacity_field, extent_text = model
        idx = parse_expression(f"{root}->{index_field}", context)
        cap = parse_expression(f"{root}->{capacity_field}", context)
        zero = parse_expression("0", context)
        expressions: List[Tuple[str, Dict[str, Any]]] = [
            ("INDEX_LOWER", _make_binary(">=", clone_ast(idx), clone_ast(zero), bool_type())),
            ("INDEX_UPPER", _make_binary("<", clone_ast(idx), clone_ast(cap), bool_type())),
        ]
        if clause_kind == "REQUIRES":
            extent = _parse_semantic_expression(store, extent_text, context)
            expressions = [
                ("CAPACITY_POSITIVE", _make_binary(">", clone_ast(cap), clone_ast(zero), bool_type())),
                ("CAPACITY_EXTENT", _make_binary("<=", clone_ast(cap), extent, bool_type())),
            ] + expressions
            base = parse_expression(f"{root}->{array_field}", context)
            upper = _make_binary("-", clone_ast(cap), parse_expression("1", context), node_type(cap))
            region = node("POINTER_RANGE", node_type(base), base=base, lower=clone_ast(zero), upper=upper)
            expressions.append(("ARRAY_REGION", node("ACSL_PREDICATE", bool_type(), name="\\valid", arguments=[region])))
        for role, expression in expressions:
            rendered = render_expression(expression)
            if rendered in emitted:
                continue
            emitted.add(rendered)
            cid = store.add_clause(
                pack=pack, clause_kind=clause_kind, expression=expression,
                generation_strategy="MODULO_NORMALIZED_STATE_RANGE",
                candidate_strength=(
                    CandidateStrength.SUPPORT_PRECONDITION.value
                    if clause_kind == "REQUIRES" else CandidateStrength.STRUCTURAL_INVARIANT.value
                ),
                source_demand_ids=([] if clause_kind == "REQUIRES" else list(pack.get("demand_ids", []))),
                source_family_ids=list(pack.get("family_ids", [])),
                covered_completion_slot_ids=(
                    _completion_slots(pack, "POINTER_MEMORY_SAFETY", subject=root)
                    if clause_kind == "REQUIRES" else _completion_slots(pack, "LOOP_CONTROL_INVARIANT", subject=f"{root}->{index_field}")
                ),
                risk_flags=["CALLER_ESTABLISHMENT_REQUIRED"] if clause_kind == "REQUIRES" else ["LOOP_INVARIANT_REQUIRES_WP_CERTIFICATION"],
                metadata={
                    "root": root, "index_field": index_field, "capacity_field": capacity_field,
                    "array_field": array_field, "static_extent": extent_text, "range_role": role,
                    "source_pattern": "MODULO_NORMALIZED_AGGREGATE_INDEX",
                },
                context=context,
            )
            if cid:
                result.append(cid)
    return unique_preserve(result)


def _loop_alias_parameter_range(
    store: CandidateStore,
    pack: Mapping[str, Any],
    parameter: str,
    context: FunctionTypeContext,
) -> Optional[Tuple[Dict[str, Any], Dict[str, Any]]]:
    """Recover a caller-visible region written through a progressing local alias.

    Returns ``(range, zero_iteration_guard)``.  The pattern requires a pre-loop
    unconditional alias assignment, unit pointer increment, a monotone loop
    counter and a Stage-B instantiated internal-call write through the alias.
    """
    function_id = str(pack.get("target_function_id", ""))
    for loop in store.inputs.loops.values():
        if str(loop.get("function_id", "")) != function_id:
            continue
        dims = list(loop.get("progress_dimensions", []) or [])
        if not dims:
            continue
        info = _loop_range_text(store, pack, loop, dims[0])
        if not info:
            continue
        _counter, lower_text, upper_text = info
        updates = [re.sub(r"\s+", "", str(x or "")) for x in (loop.get("raw", {}) or {}).get("body_update_expressions", []) or []]
        call_writes, _ = _loop_instantiated_call_writes(store, {**dict(pack), "loop": loop})
        aliases: set[str] = set()
        for write in call_writes:
            m = re.fullmatch(r"\*\s*([A-Za-z_][A-Za-z0-9_]*)", re.sub(r"\s+", "", write))
            if m:
                aliases.add(m.group(1))
        if not aliases:
            continue
        loop_line = int(loop.get("original_line", 0) or 0)
        for alias in sorted(aliases):
            if f"{alias}++" not in updates and f"++{alias}" not in updates:
                continue
            candidates = [
                t for t in _function_write_facts(store, pack)
                if re.sub(r"\s+", "", str(t.get("target", ""))) == alias
                and _strip_outer_text_parens(store.semantics.normalize_expression(str(t.get("value", "")))) == parameter
                and not t.get("path_predicates") and not t.get("control_context")
                and (not loop_line or not int(t.get("original_line", 0) or 0) or int(t.get("original_line", 0) or 0) < loop_line)
            ]
            if not candidates:
                continue
            base = parse_expression(parameter, context)
            lower = _parse_semantic_expression(store, lower_text, context)
            upper = _parse_semantic_expression(store, upper_text, context)
            region = node("POINTER_RANGE", node_type(base), base=base, lower=lower, upper=upper)
            bound_ast = _preloop_bound_expression(
                store, pack, loop, str(dims[0].get("bound_expression", "")), context
            )
            if not bound_ast:
                continue
            zero_iterations = _make_binary("<=", clone_ast(bound_ast), clone_ast(lower), bool_type())
            return region, zero_iterations
    return None


def _structured_index_safety_clauses(store: CandidateStore, pack: Mapping[str, Any]) -> List[str]:
    """Derive representation-safe bounds for struct-owned indexed arrays.

    Pattern: a static array member ``p->a[p->i]`` is indexed and the function
    also uses a sibling field ``p->n`` as a modulo divisor.  ``n`` is then a
    source-witnessed dynamic capacity candidate.  The emitted hypotheses
    ``0<n<=extent`` and ``0<=i<n`` are sufficient C-safety conditions and are
    independent of member names or benchmark-specific ADT knowledge.
    """
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id, include_locals=False)
    summary = pack.get("function_summary", {})
    access_texts = unique_preserve(
        list(summary.get("transitive_read_expressions", []) or [])
        + list(summary.get("transitive_write_expressions", []) or [])
        + list(summary.get("read_expressions", []) or [])
        + list(summary.get("write_expressions", []) or [])
    )
    source = str(pack.get("source_excerpt", "") or "")
    result: List[str] = []
    seen: set[str] = set()
    for text in access_texts:
        # Parse only a direct member-array/member-index pair.
        match = re.search(
            r"(?P<root>[A-Za-z_][A-Za-z0-9_]*)->(?P<array>[A-Za-z_][A-Za-z0-9_]*)\s*\[\s*"
            r"(?P=root)->(?P<index>[A-Za-z_][A-Za-z0-9_]*)\s*\]",
            str(text or ""),
        )
        if not match:
            continue
        root, array_name, index_name = match.group("root"), match.group("array"), match.group("index")
        array_ast = parse_expression(f"{root}->{array_name}", context)
        dims = list(node_type(array_ast).array_dimensions or ())
        if not dims or not str(dims[0]).strip():
            continue
        extent_text = str(dims[0]).strip()
        # Candidate dynamic capacities are sibling fields used as a modulus.
        capacity_matches = re.findall(
            rf"%\s*\(?\s*{re.escape(root)}->([A-Za-z_][A-Za-z0-9_]*)\s*\)?",
            source,
        )
        if len(set(capacity_matches)) != 1:
            continue
        capacity_name = capacity_matches[0]
        index_ast = parse_expression(f"{root}->{index_name}", context)
        capacity_ast = parse_expression(f"{root}->{capacity_name}", context)
        extent_ast = _parse_semantic_expression(store, extent_text, context)
        zero = parse_expression("0", context)
        clauses = [
            _make_binary(">", clone_ast(capacity_ast), clone_ast(zero), bool_type()),
            _make_binary("<=", clone_ast(capacity_ast), clone_ast(extent_ast), bool_type()),
            _make_binary(">=", clone_ast(index_ast), clone_ast(zero), bool_type()),
            _make_binary("<", clone_ast(index_ast), clone_ast(capacity_ast), bool_type()),
        ]
        # The subobject region is redundant under \valid(root) for a real C
        # struct object, but it is a useful explicit memory-footprint contract.
        upper = _make_binary("-", clone_ast(capacity_ast), parse_expression("1", context), node_type(capacity_ast))
        region = node("POINTER_RANGE", node_type(array_ast), base=array_ast, lower=clone_ast(zero), upper=upper)
        clauses.append(node("ACSL_PREDICATE", bool_type(), name="\\valid", arguments=[region]))
        for expression in clauses:
            key = render_expression(expression)
            if not key or key in seen:
                continue
            seen.add(key)
            cid = store.add_clause(
                pack=pack, clause_kind="REQUIRES", expression=expression,
                generation_strategy="STRUCT_OWNED_INDEX_SAFETY",
                candidate_strength=CandidateStrength.SUPPORT_PRECONDITION.value,
                source_demand_ids=[], source_family_ids=list(pack.get("family_ids", [])),
                risk_flags=["CALLER_ESTABLISHMENT_REQUIRED"],
                metadata={
                    "root": root, "array_member": array_name, "index_member": index_name,
                    "capacity_member": capacity_name, "static_extent": extent_text,
                }, context=context,
            )
            if cid:
                result.append(cid)
    return unique_preserve(result)


def _pointer_validity_clauses(store: CandidateStore, pack: Mapping[str, Any]) -> List[str]:
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    summary = pack.get("function_summary", {})
    reads = unique_preserve(
        list(summary.get("abstract_effect_read_expressions", []) or [])
        + list(summary.get("effect_read_expressions", []) or [])
        + list(summary.get("transitive_read_expressions", []) or [])
        + list(summary.get("read_expressions", []) or [])
    )
    writes = unique_preserve(
        list(summary.get("abstract_effect_write_expressions", []) or [])
        + list(summary.get("effect_write_expressions", []) or [])
        + list(summary.get("transitive_write_expressions", []) or [])
        + list(summary.get("write_expressions", []) or [])
    )
    clauses: List[str] = []
    for parameter in pack.get("function", {}).get("parameters", []):
        name = str(parameter.get("name", ""))
        if not name or int(parameter.get("pointer_depth", 0) or 0) <= 0:
            continue
        read_matches = [x for x in reads if _expression_root(str(x)) == name]
        write_matches = [x for x in writes if _expression_root(str(x)) == name]
        source_excerpt = str(pack.get("source_excerpt", "") or "")
        # Compact Stage-B summaries may omit reads that occur only in a loop
        # guard.  Source syntax is used only to witness that a dereference/index
        # exists; bounds still come from structured Stage-B loop evidence.
        source_has_index_access = bool(re.search(rf"\b{re.escape(name)}\s*\[", source_excerpt))
        source_has_field_access = bool(re.search(rf"\b{re.escape(name)}\s*->", source_excerpt))
        source_has_deref = bool(re.search(rf"\*\s*\(?\s*{re.escape(name)}\b", source_excerpt))
        source_has_write = bool(re.search(
            rf"(?:\b{re.escape(name)}\s*\[[^\]]+\]|\*\s*\(?\s*{re.escape(name)}\b|"
            rf"\b{re.escape(name)}\s*->[A-Za-z_][A-Za-z0-9_]*(?:\s*\[[^\]]+\])?)\s*"
            rf"(?:(?<![=!<>])=(?!=)|\+=|-=|\*=|/=|%=|\+\+|--)",
            source_excerpt,
        ))
        if source_has_write and not write_matches:
            write_matches = [name]
        elif (source_has_index_access or source_has_field_access or source_has_deref) and not read_matches and not write_matches:
            read_matches = [name]
        alias_range_info = _loop_alias_parameter_range(store, pack, name, context)
        if alias_range_info is not None and not write_matches:
            # The parameter is written through a loop-progressing local alias
            # (possibly only inside an internal callee).  Classify the public
            # region as writable even when the compact function summary records
            # only the local alias itself.
            write_matches = [f"*alias({name})"]
        if not read_matches and not write_matches:
            continue
        range_term = alias_range_info[0] if alias_range_info is not None else None
        if range_term is None:
            range_term = _parameter_access_region(store, pack, name, context, access_mode="ANY")
        for text in ([] if range_term is not None else write_matches + read_matches):
            range_term = _parse_abstract_range(str(text), context)
            if range_term:
                break
        if range_term is None:
            range_term = _public_loop_range_for_index(
                store, pack, name, write_matches + read_matches + [source_excerpt], context
            )
        argument = range_term or parse_expression(name, context)
        predicate_name = "\\valid" if write_matches else "\\valid_read"
        validity = node("ACSL_PREDICATE", bool_type(), name=predicate_name, arguments=[argument])
        null_tested = _source_explicitly_null_tests_parameter(source_excerpt, name)
        if alias_range_info is not None:
            # If the controlling range is empty, the progressing alias is never
            # dereferenced and a null base is admissible.  Otherwise the whole
            # caller-visible write region must be valid.
            expression = _make_binary("||", clone_ast(alias_range_info[1]), validity, bool_type())
        elif null_tested:
            # Preserve explicitly optional pointers.  For a direct ``*p`` or
            # field access the single-cell region is the parameter itself, so
            # ``p==NULL || \valid[_read](p)`` is fully source-grounded.  A
            # recovered POINTER_RANGE is used when bounded indexing is present.
            null_eq = _make_binary(
                "==", parse_expression(name, context), parse_expression("NULL", context), bool_type()
            )
            expression = _make_binary("||", null_eq, validity, bool_type())
        else:
            expression = validity
        clause_id = store.add_clause(
            pack=pack,
            clause_kind="REQUIRES",
            expression=expression,
            generation_strategy="POINTER_VALIDITY_ABDUCTION",
            candidate_strength=CandidateStrength.SUPPORT_PRECONDITION.value,
            source_demand_ids=list(pack.get("demand_ids", [])),
            source_family_ids=list(pack.get("family_ids", [])),
            covered_completion_slot_ids=_completion_slots(pack, "POINTER_MEMORY_SAFETY", subject=name),
            risk_flags=["CALLER_ESTABLISHMENT_REQUIRED"],
            metadata={
                "parameter": name,
                "access_mode": "WRITE" if write_matches else "READ",
                "range_inferred_from_loop": bool(range_term),
                "loop_alias_region": bool(alias_range_info),
                "conditional_on_null": bool(null_tested),
            },
            context=context,
        )
        clauses.append(clause_id)
        # A field-rooted range (``p->a[lo..hi]``) also depends on the
        # containing object ``p`` being valid.  Keep that obligation separate
        # instead of assuming subobject validity subsumes base dereference.
        if range_term is not None:
            range_base = range_term.get("base", {}) if isinstance(range_term, Mapping) else {}
            if isinstance(range_base, Mapping) and range_base.get("node") == "FIELD":
                base_pred = node(
                    "ACSL_PREDICATE", bool_type(), name="\\valid",
                    arguments=[parse_expression(name, context)],
                )
                base_id = store.add_clause(
                    pack=pack, clause_kind="REQUIRES", expression=base_pred,
                    generation_strategy="CONTAINING_OBJECT_VALIDITY_ABDUCTION",
                    candidate_strength=CandidateStrength.SUPPORT_PRECONDITION.value,
                    source_demand_ids=list(pack.get("demand_ids", [])),
                    source_family_ids=list(pack.get("family_ids", [])),
                    covered_completion_slot_ids=_completion_slots(pack, "POINTER_MEMORY_SAFETY", subject=name),
                    risk_flags=["CALLER_ESTABLISHMENT_REQUIRED"],
                    metadata={"parameter": name, "access_mode": "STRUCT_FIELD_BASE"},
                    context=context,
                )
                if base_id:
                    clauses.append(base_id)
    return unique_preserve(clauses)


def _transition_expression_texts(pack: Mapping[str, Any]) -> List[str]:
    values: List[str] = []
    for transition in pack.get("semantic_transitions", []) or []:
        for key in ("value", "target", "value_expression", "expression", "return_expression", "path_predicate", "target_expression"):
            value = transition.get(key)
            if isinstance(value, str) and value.strip():
                values.append(value.strip())
        raw = transition.get("raw", {})
        if isinstance(raw, Mapping):
            for key in ("value_expression", "expression", "path_predicate"):
                value = raw.get(key)
                if isinstance(value, str) and value.strip():
                    values.append(value.strip())
    summary = pack.get("function_summary", {})
    for case in summary.get("return_cases", []) or []:
        for key in ("expression", "path_predicate"):
            value = case.get(key)
            if isinstance(value, str) and value.strip():
                values.append(value.strip())
    return unique_preserve(values)


def _loop_transform_separation_clauses(store: CandidateStore, pack: Mapping[str, Any]) -> List[str]:
    """Require non-overlap only for bounded loop read/write transform regions."""
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id, include_locals=False)
    pointer_params = [
        str(x.get("name", "")) for x in pack.get("function", {}).get("parameters", []) or []
        if str(x.get("name", "")) and int(x.get("pointer_depth", 0) or 0) > 0
    ]
    result: List[str] = []
    seen: set[str] = set()
    for loop in store.inputs.loops.values():
        if str(loop.get("function_id", "")) != function_id:
            continue
        write_roots: set[str] = set()
        read_roots: set[str] = set()
        for raw_update in (loop.get("raw", {}) or {}).get("body_update_expressions", []) or []:
            parts = _assignment_parts(str(raw_update))
            if not parts:
                continue
            lhs, _op, rhs = parts
            for name in pointer_params:
                if re.search(rf"\b{re.escape(name)}\s*\[", lhs):
                    write_roots.add(name)
                if re.search(rf"\b{re.escape(name)}\s*\[", rhs):
                    read_roots.add(name)
        for writer in sorted(write_roots):
            w_region = _loop_parameter_affine_range(store, pack, loop, writer, context, access_mode="WRITE")
            if w_region is None:
                continue
            for reader in sorted(read_roots - {writer}):
                r_region = _loop_parameter_affine_range(store, pack, loop, reader, context, access_mode="READ")
                if r_region is None:
                    continue
                predicate = node("ACSL_PREDICATE", bool_type(), name="\\separated", arguments=[w_region, r_region])
                key = render_expression(predicate)
                if not key or key in seen:
                    continue
                seen.add(key)
                cid = store.add_clause(
                    pack=pack, clause_kind="REQUIRES", expression=predicate,
                    generation_strategy="LOOP_TRANSFORM_REGION_SEPARATION",
                    candidate_strength=CandidateStrength.SUPPORT_PRECONDITION.value,
                    source_demand_ids=[], source_family_ids=list(pack.get("family_ids", [])),
                    covered_completion_slot_ids=[], risk_flags=["CALLER_ESTABLISHMENT_REQUIRED"],
                    metadata={
                        "writer_parameter": writer, "reader_parameter": reader,
                        "loop_id": str(loop.get("entity_id", "") or loop.get("loop_id", "")),
                        "basis": "AFFINE_LOOP_READ_WRITE_DEPENDENCY",
                    }, context=context,
                )
                if cid:
                    result.append(cid)
    return unique_preserve(result)


def _definedness_precondition_clauses(store: CandidateStore, pack: Mapping[str, Any], models: Optional[PureModelLibrary] = None) -> List[str]:
    """Abduce only C-definedness conditions directly witnessed by expressions.

    V3.4 intentionally does *not* invent ADT representation invariants.  It
    currently covers non-zero divisors/moduli whose denominator is expressible
    at the public function interface.  More semantic/domain assumptions are left
    to Stage E proof-guided closure.
    """
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id, include_locals=False)
    body_context = store.inputs.types.clone_for_function(function_id)
    _add_function_locals(body_context, pack)
    clauses: List[str] = []
    seen: set[str] = set()
    for text in _transition_expression_texts(pack):
        normalized, meta = store.semantics.normalize_with_metadata(text)
        if meta.get("unexpanded_macros"):
            continue
        expression = parse_expression(normalized, body_context)
        if models is not None:
            expression, _used_models, _blocked_models = inline_calls(
                expression, models.models, body_context, max_depth=MAX_INLINE_DEPTH
            )
        for current in walk_ast(expression):
            if current.get("node") != "BINARY" or current.get("operator") not in {"/", "%"}:
                continue
            denominator = clone_ast(current.get("right", {}))
            if denominator.get("node") == "LITERAL":
                literal = str(denominator.get("text", "")).strip().lower().rstrip("ul")
                try:
                    if int(literal, 0) != 0:
                        continue
                except ValueError:
                    pass
            check = static_expression_checks(denominator, context, clause_kind="REQUIRES")
            if not check.get("passed", False) or contains_node(denominator, "CALL"):
                continue
            # Canonicalize a leading unary sign for non-zero obligations:
            # ``-d != 0`` and ``+d != 0`` are exactly ``d != 0``.  This keeps
            # helper-composed arithmetic from producing duplicate support
            # preconditions without changing the semantic requirement.
            while denominator.get("node") == "UNARY" and denominator.get("operator") in {"+", "-"}:
                denominator = clone_ast(denominator.get("operand", {}))
            rendered = render_expression(denominator)
            if not rendered or rendered in seen:
                continue
            seen.add(rendered)
            condition = _make_binary("!=", denominator, parse_expression("0", context), bool_type())
            cid = store.add_clause(
                pack=pack,
                clause_kind="REQUIRES",
                expression=condition,
                generation_strategy="C_DEFINEDNESS_PRECONDITION_ABDUCTION",
                candidate_strength=CandidateStrength.SUPPORT_PRECONDITION.value,
                source_demand_ids=[],
                source_family_ids=list(pack.get("family_ids", [])),
                covered_completion_slot_ids=[],
                risk_flags=["CALLER_ESTABLISHMENT_REQUIRED"],
                metadata={
                    "definedness_kind": "NONZERO_DIVISOR",
                    "source_expression": text,
                    "semantic_normalization": meta,
                },
                context=context,
            )
            if cid:
                clauses.append(cid)
    return unique_preserve(clauses)


def _preloop_bound_expression(
    store: CandidateStore,
    pack: Mapping[str, Any],
    loop: Mapping[str, Any],
    bound_text: str,
    public_context: FunctionTypeContext,
) -> Dict[str, Any]:
    """Resolve a loop bound through an unconditional write before loop entry."""
    normalized_bound = store.semantics.normalize_expression(bound_text)
    loop_line = int(loop.get("original_line", 0) or 0)
    best: Optional[Mapping[str, Any]] = None
    for transition in pack.get("semantic_transitions", []) or []:
        if str(transition.get("fact_type", "")).upper() != "WRITE":
            continue
        target = store.semantics.normalize_expression(str(transition.get("target", "")))
        if _strip_outer_text_parens(target) != _strip_outer_text_parens(normalized_bound):
            continue
        if transition.get("path_predicates") or transition.get("control_context"):
            continue
        line = int(transition.get("original_line", 0) or 0)
        if loop_line and line and line >= loop_line:
            continue
        if best is None or int(transition.get("source_order", 0) or 0) > int(best.get("source_order", 0) or 0):
            best = transition
    candidate = str(best.get("value", "")) if best is not None else normalized_bound
    candidate = store.semantics.normalize_expression(candidate)
    ast = parse_expression(candidate, public_context)
    check = static_expression_checks(ast, public_context, clause_kind="REQUIRES")
    return ast if check.get("passed", False) and not contains_node(ast, "CALL") else {}


def _static_access_bound_preconditions(store: CandidateStore, pack: Mapping[str, Any]) -> List[str]:
    """Derive interface bounds from fixed-size arrays indexed by scan variables.

    This is a C memory-safety condition, not an ADT invariant.  Only monotone
    loops with a zero/nonnegative constant initializer and a statically known
    array extent are considered.  If the loop bound is assigned from a public
    expression before loop entry, that expression is substituted first.
    """
    function_id = str(pack.get("target_function_id", ""))
    public_context = store.inputs.types.clone_for_function(function_id, include_locals=False)
    full_context = store.inputs.types.clone_for_function(function_id)
    _add_function_locals(full_context, pack)
    result: List[str] = []
    seen: set[str] = set()
    for loop in store.inputs.loops.values():
        if str(loop.get("function_id", "")) != function_id:
            continue
        dimensions = list(loop.get("progress_dimensions", []) or [])
        if not dimensions:
            continue
        dim = dimensions[0]
        variable = str(dim.get("variable", ""))
        bound_text = str(dim.get("bound_expression", ""))
        initial = str(dim.get("initializer_expression", ""))
        direction = str(dim.get("step_direction", "")).upper()
        relation = str(dim.get("guard_relation", loop.get("relation", "<")))
        magnitude = str(dim.get("step_magnitude", "1"))
        if not variable or not bound_text or direction not in {"INCREASE", "INCREASING"} or magnitude not in {"1", "+1"}:
            continue
        try:
            initial_value = int(_strip_outer_text_parens(initial), 0)
        except Exception:
            continue
        if initial_value < 0:
            continue
        if full_context.type_of(variable).kind == "UNKNOWN":
            full_context.add_local(variable, integer_type("integer", "MEDIUM"))
        bound_ast = _preloop_bound_expression(store, pack, loop, bound_text, public_context)
        if not bound_ast:
            continue
        for update in loop.get("raw", {}).get("body_update_expressions", []) or []:
            parts = _assignment_parts(str(update))
            if not parts:
                continue
            target = _parse_semantic_expression(store, parts[0], full_context)
            for current in walk_ast(target):
                if current.get("node") != "INDEX":
                    continue
                index = current.get("index", {})
                if render_expression(index).replace(" ", "") != variable:
                    continue
                base_type = node_type(current.get("base", {}))
                dims = list(base_type.array_dimensions or [])
                if not dims:
                    continue
                extent_text = str(dims[0]).strip()
                if not extent_text:
                    continue
                extent_ast = parse_expression(store.semantics.normalize_expression(extent_text), public_context)
                extent_check = static_expression_checks(extent_ast, public_context, clause_kind="REQUIRES")
                if not extent_check.get("passed", False) or contains_node(extent_ast, "CALL"):
                    continue
                op = "<" if relation in {"<=", "LE"} else "<="
                condition = _make_binary(op, clone_ast(bound_ast), extent_ast, bool_type())
                key = render_expression(condition)
                if key in seen:
                    continue
                seen.add(key)
                cid = store.add_clause(
                    pack=pack,
                    clause_kind="REQUIRES",
                    expression=condition,
                    generation_strategy="STATIC_ARRAY_ACCESS_BOUND_ABDUCTION",
                    candidate_strength=CandidateStrength.SUPPORT_PRECONDITION.value,
                    source_demand_ids=[],
                    source_family_ids=list(pack.get("family_ids", [])),
                    risk_flags=["CALLER_ESTABLISHMENT_REQUIRED"],
                    metadata={
                        "definedness_kind": "STATIC_ARRAY_LOOP_BOUND",
                        "loop_id": loop.get("entity_id", ""),
                        "induction_variable": variable,
                        "array_extent": extent_text,
                        "bound_source": bound_text,
                    },
                    context=public_context,
                )
                if cid:
                    result.append(cid)
    return unique_preserve(result)


def _field_paths(expression: Mapping[str, Any]) -> List[Dict[str, Any]]:
    paths: List[Dict[str, Any]] = []
    for current in walk_ast(expression):
        if current.get("node") == "FIELD":
            rendered = render_expression(current)
            if rendered not in {render_expression(x) for x in paths}:
                paths.append(clone_ast(current))
    return paths


def _candidate_bound_field(expression: Mapping[str, Any]) -> Optional[Dict[str, Any]]:
    # Prefer the RHS of ``X < bound``; otherwise use the left-most positive
    # field in an arithmetic consequent.  This is structural, not name based.
    current = expression
    if current.get("node") == "BINARY" and current.get("operator") == "==>":
        current = current.get("right", {})
    if current.get("node") == "BINARY" and current.get("operator") in {"<", "<="}:
        right = current.get("right", {})
        if right.get("node") == "FIELD":
            return clone_ast(right)
    fields = _field_paths(current)
    return fields[0] if fields else None


def _build_precondition_groups(store: CandidateStore, pack: Mapping[str, Any], models: PureModelLibrary) -> None:
    context = store.inputs.types.clone_for_function(str(pack.get("target_function_id", "")))
    validity = unique_preserve(
        _pointer_validity_clauses(store, pack)
        + _nested_pointer_validity_clauses(store, pack)
        + _structured_index_safety_clauses(store, pack)
        + _loop_transform_separation_clauses(store, pack)
        + _definedness_precondition_clauses(store, pack, models)
        + _static_access_bound_preconditions(store, pack)
    )
    direct: List[str] = []
    inferred_atoms: Dict[str, Dict[str, Any]] = {}
    for observation in pack.get("observations", []):
        demand_id = str(observation.get("demand_id", ""))
        text = str(observation.get("demand_predicate", ""))
        expression = parse_expression(text, context)
        direct.append(store.add_clause(
            pack=pack,
            clause_kind="REQUIRES",
            expression=expression,
            generation_strategy="BOUNDARY_OBLIGATION_ABDUCTION",
            candidate_strength=CandidateStrength.SUFFICIENT_ABDUCTIVE_HYPOTHESIS.value,
            source_demand_ids=[demand_id],
            source_family_ids=list(pack.get("family_ids", [])),
            supported_demand_ids=[demand_id],
            risk_flags=["CALLER_ESTABLISHMENT_REQUIRED", "BOUNDARY_OBLIGATION_NOT_MINIMIZED"],
            metadata={"demand_semantics": observation.get("demand_semantics", "")},
            context=context,
        ))
        bound = _candidate_bound_field(expression)
        if bound is None:
            continue
        fields = _field_paths(expression)
        zero = parse_expression("0", context)
        bound_positive = _make_binary(">", bound, zero, bool_type())
        inferred_atoms[render_expression(bound_positive)] = bound_positive
        for field in fields:
            if render_expression(field) == render_expression(bound):
                continue
            atom = _make_binary("<", field, bound, bool_type())
            inferred_atoms[render_expression(atom)] = atom

    store.add_group(
        pack=pack,
        clause_ids=validity + direct,
        strategy="COMPOSITE_ABDUCTION",
        source_demand_ids=list(pack.get("demand_ids", [])),
        source_family_ids=list(pack.get("family_ids", [])),
        alternative_kind="DIRECT_BOUNDARY_OBLIGATION",
        covered_demand_ids=list(pack.get("demand_ids", [])),
        coverage_basis="DIRECT_BOUNDARY_OBLIGATIONS",
        notes=["Entry-visible demand obligations are retained as a sufficient but unminimized alternative."],
    )

    inferred_clause_ids: List[str] = []
    for expression in list(inferred_atoms.values())[:MAX_ABDUCTION_ATOMS]:
        inferred_clause_ids.append(store.add_clause(
            pack=pack,
            clause_kind="REQUIRES",
            expression=expression,
            generation_strategy="ARITHMETIC_RANGE_ABDUCTION",
            candidate_strength=CandidateStrength.SUFFICIENT_ABDUCTIVE_HYPOTHESIS.value,
            source_demand_ids=list(pack.get("demand_ids", [])),
            source_family_ids=list(pack.get("family_ids", [])),
            risk_flags=["CALLER_ESTABLISHMENT_REQUIRED", "HEURISTIC_SUFFICIENCY_REQUIRES_WP"],
            metadata={"abduction_basis": "FIELD_ARITHMETIC_AND_COMPARISON_STRUCTURE"},
            context=context,
        ))
    if inferred_clause_ids:
        store.add_group(
            pack=pack,
            clause_ids=validity + inferred_clause_ids,
            strategy="COMPOSITE_ABDUCTION",
            source_demand_ids=list(pack.get("demand_ids", [])),
            source_family_ids=list(pack.get("family_ids", [])),
            alternative_kind="STRUCTURAL_RANGE_HYPOTHESIS",
            covered_demand_ids=list(pack.get("demand_ids", [])),
            coverage_basis="BOUNDED_ABDUCTIVE_GROUP_HYPOTHESIS",
            notes=["Bounded structural abduction; Stage E must check caller establishment and proof impact."],
        )



def _loop_body_text(store: CandidateStore, pack: Mapping[str, Any]) -> str:
    loop = pack.get("loop", {})
    start = int(loop.get("original_line", 0) or 0)
    end = int(loop.get("original_end_line", 0) or loop.get("end_line", 0) or 0)
    lines = store.inputs.source_text.splitlines()
    if start < 1 or end < start or start > len(lines):
        return ""
    return "\n".join(lines[start - 1:min(end, len(lines))])


def _loop_has_early_control(store: CandidateStore, pack: Mapping[str, Any]) -> bool:
    text = _loop_body_text(store, pack)
    # Early-exit/control transfers make prefix-write summaries path sensitive.
    return bool(re.search(r"\b(?:break|continue|goto|return)\b", text))


def _assignment_parts(text: str) -> Optional[Tuple[str, str, str]]:
    value = str(text or "").strip().rstrip(";")
    depth = 0
    for index, char in enumerate(value):
        if char in "([{": depth += 1
        elif char in ")]}": depth = max(0, depth - 1)
        elif char == "=" and depth == 0:
            before = value[index - 1] if index else ""
            after = value[index + 1] if index + 1 < len(value) else ""
            if before in "=!<>" or after == "=":
                continue
            operator = "="
            start = index
            if before in "+-*/%" and index > 0:
                operator = before + "="
                start = index - 1
            return normalize_declared_lvalue_target(value[:start].strip()), operator, value[index + 1:].strip()
    return None


def _written_roots(loop: Mapping[str, Any]) -> set[str]:
    roots: set[str] = set()
    for update in loop.get("raw", {}).get("body_update_expressions", []) or []:
        parts = _assignment_parts(str(update))
        if not parts:
            continue
        root = _expression_root(parts[0])
        if root:
            roots.add(root)
    return roots


def _loop_nontransparent_calls(store: CandidateStore, pack: Mapping[str, Any]) -> List[str]:
    """Return calls inside this loop whose effects are not source-proven transparent.

    This is intentionally local to the loop body: function-level unknown calls
    outside the loop must not poison a loop frame, while calls inside the loop
    must remain fail-closed unless they are transparent macros.  Internal call
    effect rebasing is deferred to Stage E unless Stage B gives an exact local
    call-effect location for this loop.
    """
    text = _loop_body_text(store, pack)
    names = re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(", text)
    control = {"if", "for", "while", "switch", "sizeof", "return"}
    _exact_writes, resolved_callees = _loop_instantiated_call_writes(store, pack)
    resolved = set(resolved_callees)
    result: List[str] = []
    for name in names:
        if name in control:
            continue
        if name in resolved:
            continue
        if store.semantics.normalizer.is_effect_transparent(name):
            continue
        # The loop header's syntactic ``for (...)`` has already been removed by
        # the control-word filter.  Any remaining named invocation is opaque at
        # loop-frame scope unless exact per-loop call effects are available.
        result.append(name)
    return unique_preserve(result)



def _loop_declared_body_locals(loop: Mapping[str, Any]) -> set[str]:
    result: set[str] = set()
    for update in (loop.get("raw", {}) or {}).get("body_update_expressions", []) or []:
        text = str(update or "").strip()
        # A declaration initializer exported by Stage B, e.g. ``int n=0``.
        if "=" not in text:
            continue
        lhs = text.split("=", 1)[0].strip()
        if re.search(r"\s", lhs) and not any(token in lhs for token in ("->", ".", "[", "]")):
            name = normalize_declared_lvalue_target(lhs)
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
                result.add(name)
    return result


def _loop_range_text(store: CandidateStore, pack: Mapping[str, Any], loop: Mapping[str, Any], dim: Mapping[str, Any]) -> Optional[Tuple[str, str, str]]:
    variable = str(dim.get("variable", ""))
    bound = str(dim.get("bound_expression", ""))
    direction = str(dim.get("step_direction", "")).upper()
    magnitude = str(dim.get("step_magnitude", "1"))
    relation = str(dim.get("guard_relation", "<"))
    if not variable or not bound or direction not in {"INCREASE", "INCREASING"} or magnitude not in {"1", "+1"}:
        return None
    initial = str(dim.get("initializer_expression", ""))
    if not initial:
        initial = recover_preloop_initializer(
            str(pack.get("source_excerpt", "") or ""),
            function_original_line=int((pack.get("function", {}) or {}).get("original_line", 0) or 0),
            loop_original_line=int(loop.get("original_line", 0) or 0),
            variable=variable,
        )
    initial = initial or "0"
    if relation in {"<", "LT"}:
        upper = f"({bound})-1"
    elif relation in {"<=", "LE"}:
        upper = bound
    else:
        return None
    return variable, initial, upper


def _widen_loop_indexed_target(
    store: CandidateStore,
    pack: Mapping[str, Any],
    text: str,
    context: FunctionTypeContext,
) -> Optional[Dict[str, Any]]:
    """Replace a loop-varying index by the full structurally bounded range."""
    loop = pack.get("loop", {})
    parsed = _parse_semantic_expression(store, str(text or ""), context)
    if contains_node(parsed, "UNSUPPORTED"):
        return None
    ranges: Dict[str, Tuple[Dict[str, Any], Dict[str, Any]]] = {}
    for dim in loop.get("progress_dimensions", []) or []:
        info = _loop_range_text(store, pack, loop, dim)
        if not info:
            continue
        variable, lower_text, upper_text = info
        ranges[variable] = (
            _parse_semantic_expression(store, lower_text, context),
            _parse_semantic_expression(store, upper_text, context),
        )
    if not ranges:
        return None
    changed = False

    def visit(current: Mapping[str, Any]) -> Dict[str, Any]:
        nonlocal changed
        node_copy = clone_ast(current)
        if node_copy.get("node") == "INDEX":
            index_ast = node_copy.get("index", {})
            index_text = re.sub(r"\s+", "", render_expression(index_ast))
            if index_text in ranges:
                lower, upper = ranges[index_text]
                node_copy["index"] = node(
                    "RANGE", integer_type("integer", "MEDIUM"),
                    lower=clone_ast(lower), upper=clone_ast(upper),
                )
                changed = True
            else:
                for variable, (lower_i, upper_i) in ranges.items():
                    form = _affine_index_form(index_ast, variable)
                    if form is None or form[0] <= 0:
                        continue
                    node_copy["index"] = node(
                        "RANGE", integer_type("integer", "MEDIUM"),
                        lower=_affine_value_ast(form[0], lower_i, form[1], context),
                        upper=_affine_value_ast(form[0], upper_i, form[1], context),
                    )
                    changed = True
                    break
        for key, child in list(node_copy.items()):
            if isinstance(child, Mapping) and "node" in child:
                node_copy[key] = visit(child)
            elif isinstance(child, list):
                node_copy[key] = [
                    visit(item) if isinstance(item, Mapping) and "node" in item else item
                    for item in child
                ]
        return node_copy

    widened = visit(parsed)
    return widened if changed else None


def _widen_static_array_index(target: Mapping[str, Any], context: FunctionTypeContext) -> Dict[str, Any]:
    """Over-approximate one indexed static array location by its full extent."""
    current = clone_ast(target)
    if current.get("node") == "INDEX":
        base = current.get("base", {})
        dims = list(node_type(base).array_dimensions or ())
        if dims and str(dims[0]).strip() and current.get("index", {}).get("node") != "RANGE":
            extent = str(dims[0]).strip()
            current["index"] = node(
                "RANGE", integer_type("integer", "MEDIUM"),
                lower=parse_expression("0", context),
                upper=parse_expression(f"({extent})-1", context),
            )
            return current
    for key, child in list(current.items()):
        if isinstance(child, Mapping) and "node" in child:
            current[key] = _widen_static_array_index(child, context)
    return current


def _function_write_facts(store: CandidateStore, pack: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    """Return deduplicated function-local WRITE evidence for any target pack."""
    function_id = str(pack.get("target_function_id", ""))
    result: List[Mapping[str, Any]] = []
    seen: set[tuple[str, str, int]] = set()
    for item in list(pack.get("semantic_transitions", []) or []) + list(store.inputs.facts_by_function.get(function_id, []) or []):
        if str(item.get("fact_type", "")).upper() != "WRITE":
            continue
        target = str(item.get("target", ""))
        value = str(item.get("value", ""))
        order = int(item.get("source_order", item.get("raw", {}).get("function_local_token_index", 0)) or 0)
        key = (target, value, order)
        if key in seen:
            continue
        seen.add(key)
        result.append(item)
    return result


def _preloop_pointer_alias_range(store: CandidateStore, pack: Mapping[str, Any], loop: Mapping[str, Any], target_text: str, context: FunctionTypeContext) -> Optional[Dict[str, Any]]:
    """Widen ``*p`` when p=base before a coupled unit-step scan loop."""
    match = re.fullmatch(r"\*\s*([A-Za-z_][A-Za-z0-9_]*)", re.sub(r"\s+", "", str(target_text or "")))
    if not match:
        return None
    pointer = match.group(1)
    updates = [str(x or "").replace(" ", "") for x in (loop.get("raw", {}) or {}).get("body_update_expressions", []) or []]
    if f"{pointer}++" not in updates and f"++{pointer}" not in updates:
        return None
    dims = list(loop.get("progress_dimensions", []) or [])
    if not dims:
        return None
    info = _loop_range_text(store, pack, loop, dims[0])
    if not info:
        return None
    _counter, lower_text, upper_text = info
    loop_line = int(loop.get("original_line", 0) or 0)
    aliases = []
    for transition in _function_write_facts(store, pack):
        if str(transition.get("fact_type", "")).upper() != "WRITE":
            continue
        if re.sub(r"\s+", "", str(transition.get("target", ""))) != pointer:
            continue
        if transition.get("path_predicates") or transition.get("control_context"):
            continue
        line = int(transition.get("original_line", 0) or 0)
        if loop_line and line and line >= loop_line:
            continue
        aliases.append(transition)
    if not aliases:
        return None
    latest = max(aliases, key=lambda x: int(x.get("source_order", 0) or 0))
    base_text = str(latest.get("value", ""))
    base = _parse_semantic_expression(store, base_text, context)
    allowed = context.allowed_interface_symbols()
    if contains_node(base, "CALL") or contains_node(base, "UNSUPPORTED") or (set(free_symbols(base)) - allowed):
        return None
    lower = _parse_semantic_expression(store, lower_text, context)
    upper = _parse_semantic_expression(store, upper_text, context)
    return node("POINTER_RANGE", node_type(base), base=base, lower=lower, upper=upper)


def _loop_instantiated_call_writes(store: CandidateStore, pack: Mapping[str, Any]) -> Tuple[List[str], List[str]]:
    """Return exact Stage-B instantiated writes for internal calls in this loop."""
    loop = pack.get("loop", {})
    start = int(loop.get("original_line", 0) or 0)
    end = int(loop.get("original_end_line", 0) or loop.get("end_line", 0) or 0)
    function_id = str(pack.get("target_function_id", ""))
    writes: List[str] = []
    resolved: List[str] = []
    for effect in (store.inputs.stage_b.get("forward_evidence", {}) or {}).get("call_effects", []) or []:
        if str(effect.get("caller_id", "")) != function_id:
            continue
        line = int(effect.get("original_line", 0) or 0)
        if start and end and line and not (start <= line <= end):
            continue
        if str(effect.get("effect_status", "")) != "INTERNAL_INSTANTIATED":
            continue
        if not bool(effect.get("effect_instantiation_complete", False)):
            continue
        writes.extend(str(x) for x in effect.get("write_expressions", []) or [] if str(x))
        if effect.get("callee"):
            resolved.append(str(effect.get("callee")))
    return unique_preserve(writes), unique_preserve(resolved)


def _loop_assign_targets(store: CandidateStore, pack: Mapping[str, Any], context: FunctionTypeContext) -> List[Dict[str, Any]]:
    """Build a loop-local frame including bounded regions and exact call effects."""
    loop = pack.get("loop", {})
    declared_inside = _loop_declared_body_locals(loop)
    values: List[str] = []
    for update in (loop.get("raw", {}) or {}).get("body_update_expressions", []) or []:
        parts = _assignment_parts(str(update))
        if parts:
            root = _expression_root(parts[0])
            if root and root in declared_inside:
                continue
            values.append(parts[0])
            continue
        text = str(update or "").strip()
        match = re.match(r"^(?:\+\+|--)?\s*([A-Za-z_][A-Za-z0-9_]*)\s*(?:\+\+|--)?$", text)
        if match and match.group(1) not in declared_inside:
            values.append(match.group(1))
    for dimension in loop.get("progress_dimensions", []) or []:
        variable = str(dimension.get("variable", ""))
        if variable:
            values.append(variable)
            if context.type_of(variable).kind == "UNKNOWN":
                context.add_local(variable, integer_type("integer", "MEDIUM"))
    call_writes, _resolved = _loop_instantiated_call_writes(store, pack)
    values.extend(call_writes)

    targets: Dict[str, Dict[str, Any]] = {}
    affine_pointer_roots: set[str] = set()
    for parameter in pack.get("function", {}).get("parameters", []) or []:
        name = str(parameter.get("name", ""))
        if not name or int(parameter.get("pointer_depth", 0) or 0) <= 0:
            continue
        region = _loop_parameter_affine_range(store, pack, loop, name, context, access_mode="WRITE")
        if region is None:
            continue
        rendered_region = render_expression(region)
        if rendered_region:
            targets[rendered_region] = region
            affine_pointer_roots.add(name)
    for text in values:
        text = str(text or "").strip()
        if not text:
            continue
        text_root = _expression_root(text)
        if text_root in affine_pointer_roots and re.search(r"\[[^\]]+\]", text):
            continue
        widened = _struct_owned_dynamic_range(store, text, context)
        if widened is None:
            widened = _widen_loop_indexed_target(store, pack, text, context)
        if widened is None:
            widened = _preloop_pointer_alias_range(store, pack, loop, text, context)
        parsed = widened or _parse_abstract_range(text, context) or _parse_semantic_expression(store, text, context)
        # For a static C array accessed at one dynamic index, the full declared
        # array is a sound frame over-approximation and avoids a loop-variant
        # lvalue in ``loop assigns``.
        parsed = _widen_static_array_index(parsed, context)
        rendered = render_expression(parsed)
        if rendered:
            targets[rendered] = parsed
    return list(targets.values())


def _build_loop_assigns(store: CandidateStore, pack: Mapping[str, Any]) -> None:
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    _add_function_locals(context, pack)
    targets = _loop_assign_targets(store, pack, context)
    opaque_calls = _loop_nontransparent_calls(store, pack)
    risks: List[str] = []
    if opaque_calls:
        risks.append("UNRESOLVED_LOOP_CALL_EFFECT")
    cid = store.add_clause(
        pack=pack,
        clause_kind="LOOP_ASSIGNS",
        assigns_targets=targets,
        generation_strategy="LOOP_REGION_AND_CALL_EFFECT_FRAME_V3",
        candidate_strength=CandidateStrength.LOOP_FRAME.value,
        source_demand_ids=list(pack.get("demand_ids", [])),
        source_family_ids=list(pack.get("family_ids", [])),
        supported_demand_ids=[],
        covered_completion_slot_ids=_loop_frame_completion_slots(pack) if not risks else [],
        risk_flags=risks,
        metadata={
            "frame_scope": "LOOP_REGION_AND_TRANSITIVE_EFFECTS_V3",
            "opaque_calls_in_loop": opaque_calls,
            "function_level_writes_excluded": True,
            "exact_internal_call_effects_included": True,
        },
        context=context,
    )
    clauses = [cid] if cid else []
    store.add_group(
        pack=pack,
        clause_ids=clauses,
        strategy="LOOP_REGION_AND_CALL_EFFECT_FRAME_V3",
        source_demand_ids=list(pack.get("demand_ids", [])),
        source_family_ids=list(pack.get("family_ids", [])),
        alternative_kind="LOOP_FRAME_CANDIDATE",
        notes=["Frame is derived only from loop-local effects; opaque calls keep completion fail-closed."],
    )


def _simple_loop_aliases(body: str, induction: str) -> Dict[str, str]:
    aliases: Dict[str, str] = {}
    # Only single declarator initializations before the early-control test are
    # considered.  This covers common index aliases without becoming a C parser.
    for match in re.finditer(
        r"(?:^|[;{}])\s*(?:const\s+)?(?:unsigned\s+|signed\s+)?(?:long\s+|short\s+)?[A-Za-z_][A-Za-z0-9_\s\*]*\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([^;{}]+)\s*;",
        body,
    ):
        name, expr = match.group(1), match.group(2).strip()
        if name == induction:
            continue
        if re.search(r"\b(?:return|break|continue|goto)\b", expr):
            continue
        aliases[name] = expr
    return aliases


def _substitute_text_identifier(text: str, name: str, replacement: str) -> str:
    return re.sub(rf"\b{re.escape(name)}\b", f"({replacement})", str(text or ""))


def _build_scan_history_invariants(
    store: CandidateStore,
    pack: Mapping[str, Any],
    context: FunctionTypeContext,
    dimensions: Sequence[Mapping[str, Any]],
    models: PureModelLibrary,
) -> List[str]:
    """Infer continuation-history invariants for monotone early-exit scans.

    General pattern: a unit-step scan tests ``P(i)`` and breaks/returns when P
    holds.  Reaching the next iteration proves ``!P(k)`` for every previously
    scanned k.  No benchmark names or abstract-container knowledge are used.
    """
    if not dimensions:
        return []
    dim = dimensions[0]
    variable = str(dim.get("variable", ""))
    initial = str(dim.get("initializer_expression", ""))
    if variable and not initial:
        initial = recover_preloop_initializer(
            str(pack.get("source_excerpt", "") or ""),
            function_original_line=int((pack.get("function", {}) or {}).get("original_line", 0) or 0),
            loop_original_line=int((pack.get("loop", {}) or {}).get("original_line", 0) or 0),
            variable=variable,
        )
    direction = str(dim.get("step_direction", "")).upper()
    magnitude = str(dim.get("step_magnitude", "1"))
    if not variable or not initial or magnitude not in {"1", "+1"}:
        return []
    if direction not in {"INCREASE", "INCREASING", "DECREASE", "DECREASING"}:
        return []
    body = _loop_body_text(store, pack)
    # Restrict to a simple early break/return conditioned by one if predicate.
    matches = list(re.finditer(r"\bif\s*\((.*?)\)\s*(?:\{\s*)?(break\s*;|return\b[^;]*;)", body, flags=re.S))
    if len(matches) != 1:
        return []
    predicate_text = matches[0].group(1).strip()
    if not predicate_text:
        return []
    aliases = _simple_loop_aliases(body[: matches[0].start()], variable)
    for name, expr in aliases.items():
        predicate_text = _substitute_text_identifier(predicate_text, name, expr)
    normalized, meta = store.semantics.normalize_with_metadata(predicate_text)
    if meta.get("unexpanded_macros"):
        return []
    predicate = parse_expression(normalized, context)
    predicate, inlined, blocked = inline_calls(
        predicate, models.models, context, max_depth=MAX_INLINE_DEPTH
    )
    predicate = _simplify_boolean_guard(predicate)
    checks = static_expression_checks(predicate, context, clause_kind="LOOP_INVARIANT")
    if blocked or contains_node(predicate, "CALL") or checks.get("unsupported_nodes"):
        return []
    # If the loop writes memory read by the stopping predicate, the historic
    # predicate is not stable without a stronger state model.
    predicate_roots = {_expression_root(render_expression(x)) for x in walk_ast(predicate) if is_memory_access(x)}
    if predicate_roots & _written_roots(pack.get("loop", {})):
        return []
    # The scan history only holds while every non-induction value read by the
    # predicate is stable.  Internal calls with unresolved effects must not
    # turn a past observation into a present-state invariant.
    if any(name not in models.models for name in _loop_nontransparent_calls(store, pack)):
        return []
    qname = "__abds_scan_k"
    qnode = node("SYMBOL", integer_type("integer", "HIGH"), name=qname)
    pred_k = substitute_symbols(predicate, {variable: qnode})
    neg = node("UNARY", bool_type(), operator="!", operand=pred_k)
    ivar = parse_expression(variable, context)
    init_ast = _parse_semantic_expression(store, initial, context)
    init_ast, init_models, init_blocked = inline_calls(
        init_ast, models.models, context, max_depth=MAX_INLINE_DEPTH
    )
    if init_blocked or contains_node(init_ast, "CALL") or contains_node(init_ast, "UNSUPPORTED"):
        return []
    mutable = _written_roots(pack.get("loop", {})) - {variable}
    if (set(free_symbols(predicate)) | set(free_symbols(init_ast))) & mutable:
        return []
    if direction.startswith("INCREAS"):
        lower = _make_binary("<=", init_ast, qnode, bool_type())
        upper = _make_binary("<", qnode, ivar, bool_type())
    else:
        lower = _make_binary("<", ivar, qnode, bool_type())
        upper = _make_binary("<=", qnode, init_ast, bool_type())
    domain = _make_binary("&&", lower, upper, bool_type())
    implication = _make_binary("==>", domain, neg, bool_type())
    quantified = node(
        "QUANTIFIER", bool_type(), quantifier="\\forall",
        variable=qname, variable_type=integer_type("integer", "HIGH").to_dict(), body=implication,
    )
    cid = store.add_clause(
        pack=pack,
        clause_kind="LOOP_INVARIANT",
        expression=quantified,
        generation_strategy="CONTROL_EXCLUSION_SCAN_HISTORY",
        candidate_strength=CandidateStrength.PREFIX_RELATIONAL_INVARIANT.value,
        source_demand_ids=list(pack.get("demand_ids", [])),
        source_family_ids=list(pack.get("family_ids", [])),
        covered_completion_slot_ids=[],
        risk_flags=["QUANTIFIED_INVARIANT_REQUIRES_WP_CERTIFICATION"],
        metadata={
            "scan_history": True,
            "early_control": matches[0].group(2).split()[0],
            "source_predicate": predicate_text,
            "induction_variable": variable,
            "semantic_normalization": meta,
            "pure_helper_models_inlined": unique_preserve(inlined + init_models),
        },
        context=context,
    )
    return [cid] if cid else []


def _literal_domain_values(expression_text: str) -> Optional[List[str]]:
    """Return a small finite literal domain assigned by a simple expression.

    Supported forms are one scalar literal or a ternary whose two result arms
    are scalar literals.  This intentionally excludes arithmetic expressions:
    the generated loop invariant is a finite-state fact, not a value analysis.
    """
    text = str(expression_text or "").strip()
    if not text:
        return None

    def clean_literal(value: str) -> Optional[str]:
        value = value.strip()
        while len(value) >= 2 and value[0] == "(" and value[-1] == ")":
            inner = value[1:-1].strip()
            if not inner:
                break
            value = inner
        # Optional scalar cast immediately before a literal.
        value = re.sub(
            r"^\(\s*(?:(?:unsigned|signed|short|long|const|volatile)\s+)*"
            r"[A-Za-z_][A-Za-z0-9_]*(?:\s+\w+)?\s*\)\s*",
            "", value,
        ).strip()
        if re.fullmatch(r"[-+]?(?:0[xX][0-9A-Fa-f]+|[0-9]+)(?:[uUlL]+)?", value):
            return value
        if value in {"true", "false"}:
            return "1" if value == "true" else "0"
        return None

    literal = clean_literal(text)
    if literal is not None:
        return [literal]

    # Split one top-level conditional expression. Nested ternaries are left
    # unsupported to keep the proof basis small and fail-closed.
    depth = 0
    qpos = -1
    cpos = -1
    for index, char in enumerate(text):
        if char in "([{" :
            depth += 1
        elif char in ")]}":
            depth = max(0, depth - 1)
        elif char == "?" and depth == 0 and qpos < 0:
            qpos = index
        elif char == ":" and depth == 0 and qpos >= 0:
            cpos = index
            break
    if qpos < 0 or cpos < 0:
        return None
    left = clean_literal(text[qpos + 1:cpos])
    right = clean_literal(text[cpos + 1:])
    if left is None or right is None:
        return None
    return unique_preserve([left, right])


def _build_finite_local_domain_invariants(
    store: CandidateStore,
    pack: Mapping[str, Any],
    context: FunctionTypeContext,
) -> List[str]:
    """Infer finite-state loop invariants from closed literal assignments.

    If a scalar local is initialized before a loop to a value in S and every
    assignment to that local inside the loop also chooses a value in the same
    small finite set S (including ternary literal assignments), then
    ``v in S`` is inductive.  This captures boolean/carry/status state machines
    without benchmark-specific names or path guessing.
    """
    loop = pack.get("loop", {}) or {}
    body_updates = [str(x) for x in (loop.get("raw", {}) or {}).get("body_update_expressions", []) or []]
    if not body_updates:
        return []
    function_id = str(pack.get("target_function_id", ""))
    public = store.inputs.types.clone_for_function(function_id, include_locals=False)
    local_names = set(context.symbols) - public.allowed_interface_symbols()
    induction_names = {
        str(dim.get("variable", ""))
        for dim in loop.get("progress_dimensions", []) or []
        if str(dim.get("variable", ""))
    }
    assignments: Dict[str, List[List[str]]] = defaultdict(list)
    unsupported_write: set[str] = set()
    for update in body_updates:
        parts = _assignment_parts(update)
        if not parts:
            # ++/-- on a candidate local makes the domain open-ended.
            m = re.match(r"^(?:\+\+|--)?\s*([A-Za-z_][A-Za-z0-9_]*)\s*(?:\+\+|--)?$", update.strip())
            if m:
                unsupported_write.add(m.group(1))
            continue
        target, operator, rhs = parts
        target = str(target).strip()
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", target):
            continue
        if target not in local_names or target in induction_names or operator != "=":
            if target in local_names:
                unsupported_write.add(target)
            continue
        domain = _literal_domain_values(rhs)
        if not domain:
            unsupported_write.add(target)
            continue
        assignments[target].append(domain)

    result: List[str] = []
    for variable, domains in sorted(assignments.items()):
        if variable in unsupported_write or not domains:
            continue
        initial = recover_preloop_initializer(
            str(pack.get("source_excerpt", "") or ""),
            function_original_line=int((pack.get("function", {}) or {}).get("original_line", 0) or 0),
            loop_original_line=int(loop.get("original_line", 0) or 0),
            variable=variable,
        )
        initial_domain = _literal_domain_values(initial)
        if not initial_domain:
            continue
        values = unique_preserve(initial_domain + [v for domain in domains for v in domain])
        if len(values) < 2 or len(values) > 4:
            continue
        variable_ast = parse_expression(variable, context)
        if contains_node(variable_ast, "UNSUPPORTED"):
            continue
        alternatives: List[Dict[str, Any]] = []
        for value in values:
            literal_ast = _parse_semantic_expression(store, value, context)
            alternatives.append(_make_binary("==", variable_ast, literal_ast, bool_type()))
        expression = alternatives[0]
        for alternative in alternatives[1:]:
            expression = _make_binary("||", expression, alternative, bool_type())
        cid = store.add_clause(
            pack=pack,
            clause_kind="LOOP_INVARIANT",
            expression=expression,
            generation_strategy="FINITE_LOCAL_STATE_DOMAIN",
            candidate_strength=CandidateStrength.STRUCTURAL_INVARIANT.value,
            source_demand_ids=list(pack.get("demand_ids", [])),
            source_family_ids=list(pack.get("family_ids", [])),
            covered_completion_slot_ids=[],
            risk_flags=["FINITE_STATE_INVARIANT_REQUIRES_WP_CERTIFICATION"],
            metadata={
                "finite_state_variable": variable,
                "finite_state_values": values,
                "source_assignment_count": len(domains),
                "source_closed_domain": True,
            },
            context=context,
        )
        if cid:
            result.append(cid)
    return result


def _ctype_is_unsigned_integer(value: CType) -> bool:
    if getattr(value, "kind", "") != "INTEGER":
        return False
    text = " ".join(
        str(getattr(value, attr, "") or "")
        for attr in ("spelling", "base", "signedness")
    ).lower()
    return (
        "unsigned" in text
        or bool(re.search(r"\buint(?:8|16|32|64)?_t\b", text))
        or bool(re.search(r"\bu(?:8|16|32|64)\b", text))
    )


def _literal_numeric_value(ast: Mapping[str, Any]) -> Optional[float]:
    if ast.get("node") != "LITERAL":
        return None
    text = str(ast.get("text", "") or "").strip()
    text = re.sub(r"(?i)(?:ull|llu|ul|lu|ll|u|l|f)+$", "", text)
    try:
        if re.fullmatch(r"[-+]?0[xX][0-9A-Fa-f]+", text):
            return float(int(text, 0))
        return float(text)
    except Exception:
        return None


def _ast_provably_nonnegative(ast: Mapping[str, Any]) -> bool:
    """Conservative sign abstraction used only for floating wrapper summaries."""
    if _ctype_is_unsigned_integer(node_type(ast)):
        return True
    kind = str(ast.get("node", ""))
    literal = _literal_numeric_value(ast)
    if literal is not None:
        return literal >= 0.0
    if kind in {"PAREN", "CAST", "OLD"}:
        child = ast.get("expression")
        return isinstance(child, Mapping) and _ast_provably_nonnegative(child)
    if kind == "UNARY":
        operator = str(ast.get("operator", ""))
        operand = ast.get("operand")
        return operator == "+" and isinstance(operand, Mapping) and _ast_provably_nonnegative(operand)
    if kind == "BINARY":
        operator = str(ast.get("operator", ""))
        left = ast.get("left")
        right = ast.get("right")
        if not isinstance(left, Mapping) or not isinstance(right, Mapping):
            return False
        if operator in {"+", "*"}:
            return _ast_provably_nonnegative(left) and _ast_provably_nonnegative(right)
        if operator == "/":
            denominator = _literal_numeric_value(right)
            return _ast_provably_nonnegative(left) and denominator is not None and denominator > 0.0
        if operator == "%":
            denominator = _literal_numeric_value(right)
            return _ast_provably_nonnegative(left) and denominator is not None and denominator > 0.0
    if kind == "CONDITIONAL":
        yes = ast.get("then") or ast.get("true_expression")
        no = ast.get("else") or ast.get("false_expression")
        return isinstance(yes, Mapping) and isinstance(no, Mapping) and _ast_provably_nonnegative(yes) and _ast_provably_nonnegative(no)
    return False


def _build_floating_nonnegative_return_summary(
    store: CandidateStore,
    pack: Mapping[str, Any],
) -> List[str]:
    """Lift a nonnegative summary through simple floating wrappers.

    Exact C-call terms are illegal in ACSL contracts.  For wrappers such as a
    casted/scaled unsigned clock/counter result, however, nonnegativity follows
    from the C return types and positive arithmetic even when the exact helper
    call cannot be rendered in ACSL.  This provides a sound interface summary
    without inventing external function semantics.
    """
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    if getattr(context.return_type, "kind", "") != "FLOAT":
        return []
    returns = _direct_return_transitions(pack)
    if not returns:
        return []
    parsed: List[Dict[str, Any]] = []
    for transition in returns:
        text = str(transition.get("value") or transition.get("expression") or "").strip()
        if not text:
            return []
        expression = _parse_semantic_expression(store, text, context)
        if contains_node(expression, "UNSUPPORTED") or not _ast_provably_nonnegative(expression):
            return []
        parsed.append(expression)
    zero = parse_expression("0.0", context)
    predicate = _make_binary(">=", _result_node(context), zero, bool_type())
    cid = store.add_clause(
        pack=pack,
        clause_kind="ENSURES",
        expression=predicate,
        generation_strategy="FLOATING_WRAPPER_NONNEGATIVE_SUMMARY",
        candidate_strength=CandidateStrength.SUFFICIENT_ABDUCTIVE_HYPOTHESIS.value,
        source_demand_ids=list(pack.get("demand_ids", [])),
        source_family_ids=list(pack.get("family_ids", [])),
        supported_demand_ids=_return_supported_demands(pack, context),
        covered_completion_slot_ids=[],
        risk_flags=["ARITHMETIC_SIGN_SUMMARY_REQUIRES_WP_CERTIFICATION"],
        metadata={
            "sign_summary": "NONNEGATIVE",
            "return_expression_count": len(parsed),
            "external_call_semantics_assumed": False,
            "type_and_positive_arithmetic_only": True,
        },
        context=context,
    )
    return [cid] if cid else []


def _build_loop_invariants(store: CandidateStore, pack: Mapping[str, Any], models: PureModelLibrary) -> None:
    function_id = str(pack.get("target_function_id", ""))
    context = store.inputs.types.clone_for_function(function_id)
    _add_function_locals(context, pack)
    loop = pack.get("loop", {})
    dimensions = list(loop.get("progress_dimensions", []) or [])
    clause_ids: List[str] = []

    # 1) Monotonic control envelope: var >= init for increasing dimensions,
    #    var <= init for decreasing dimensions.  This is independent of the
    #    loop guard and therefore also holds at the final guard check.
    for dimension in dimensions[:MAX_STRUCTURAL_INVARIANTS_PER_LOOP]:
        variable = str(dimension.get("variable", ""))
        initial = str(dimension.get("initializer_expression", ""))
        if variable and not initial:
            initial = recover_preloop_initializer(
                str(pack.get("source_excerpt", "") or ""),
                function_original_line=int((pack.get("function", {}) or {}).get("original_line", 0) or 0),
                loop_original_line=int((loop or {}).get("original_line", 0) or 0),
                variable=variable,
            )
        direction = str(dimension.get("step_direction", "")).upper()
        if not variable or not initial or direction not in {"INCREASE", "INCREASING", "DECREASE", "DECREASING"}:
            continue
        if context.type_of(variable).kind == "UNKNOWN":
            context.add_local(variable, integer_type("integer", "MEDIUM"))
        left = parse_expression(variable, context)
        right = parse_expression(initial, context)
        operator = ">=" if direction.startswith("INCREAS") else "<="
        expression = _make_binary(operator, left, right, bool_type())
        cid = store.add_clause(
            pack=pack, clause_kind="LOOP_INVARIANT", expression=expression,
            generation_strategy="STRUCTURAL_MONOTONIC_LOOP_INVARIANT",
            candidate_strength=CandidateStrength.STRUCTURAL_INVARIANT.value,
            source_demand_ids=list(pack.get("demand_ids", [])),
            source_family_ids=list(pack.get("family_ids", [])),
            covered_completion_slot_ids=_completion_slots(pack, "LOOP_CONTROL_INVARIANT", subject=variable),
            risk_flags=["LOOP_INVARIANT_REQUIRES_WP_CERTIFICATION"],
            metadata={"progress_dimension": dict(dimension), "invariant_basis": "MONOTONIC_INITIAL_VALUE"},
            context=context,
        )
        if cid:
            clause_ids.append(cid)

        # Two-sided control envelope.  For ``i < B`` and unit increment, the
        # invariant ``i <= B`` is inductive (including the final failed guard).
        bound_text = str(dimension.get("bound_expression", ""))
        relation = str(dimension.get("guard_relation", "<"))
        magnitude = str(dimension.get("step_magnitude", "1"))
        if bound_text and magnitude in {"1", "+1"}:
            bound_ast = _parse_semantic_expression(store, bound_text, context)
            if direction.startswith("INCREAS") and relation in {"<", "LT"}:
                upper_expr = _make_binary("<=", clone_ast(left), bound_ast, bool_type())
            elif direction.startswith("INCREAS") and relation in {"<=", "LE"}:
                plus_one = _make_binary("+", bound_ast, parse_expression("1", context), node_type(bound_ast))
                upper_expr = _make_binary("<=", clone_ast(left), plus_one, bool_type())
            elif direction.startswith("DECREAS") and relation in {">", "GT"}:
                upper_expr = _make_binary(">=", clone_ast(left), bound_ast, bool_type())
            elif direction.startswith("DECREAS") and relation in {">=", "GE"}:
                minus_one = _make_binary("-", bound_ast, parse_expression("1", context), node_type(bound_ast))
                upper_expr = _make_binary(">=", clone_ast(left), minus_one, bool_type())
            else:
                upper_expr = None
            if upper_expr is not None:
                upper_id = store.add_clause(
                    pack=pack, clause_kind="LOOP_INVARIANT", expression=upper_expr,
                    generation_strategy="STRUCTURAL_LOOP_GUARD_ENVELOPE",
                    candidate_strength=CandidateStrength.STRUCTURAL_INVARIANT.value,
                    source_demand_ids=list(pack.get("demand_ids", [])),
                    source_family_ids=list(pack.get("family_ids", [])),
                    covered_completion_slot_ids=_completion_slots(pack, "LOOP_CONTROL_INVARIANT", subject=variable),
                    risk_flags=["LOOP_INVARIANT_REQUIRES_WP_CERTIFICATION"],
                    metadata={"progress_dimension": dict(dimension), "invariant_basis": "GUARD_BOUND_ENVELOPE"},
                    context=context,
                )
                if upper_id:
                    clause_ids.append(upper_id)

    # Coupled pointer/counter progression: p=base, i=init, then p++ and i++.
    # This is a common generic iterator relation and is inferred only when both
    # updates occur in the same loop and the pointer has one unconditional
    # pre-loop assignment from public state.
    if dimensions:
        dim = dimensions[0]
        info = _loop_range_text(store, pack, loop, dim)
        if info:
            counter, initial_text, _upper_text = info
            updates = [str(x or "").replace(" ", "") for x in (loop.get("raw", {}) or {}).get("body_update_expressions", []) or []]
            for pointer in sorted(set(context.symbols) - context.allowed_interface_symbols()):
                if not context.type_of(pointer).is_pointer:
                    continue
                if f"{pointer}++" not in updates and f"++{pointer}" not in updates:
                    continue
                loop_line = int(loop.get("original_line", 0) or 0)
                prior = [
                    t for t in _function_write_facts(store, pack)
                    if str(t.get("fact_type", "")).upper() == "WRITE"
                    and re.sub(r"\s+", "", str(t.get("target", ""))) == pointer
                    and not t.get("path_predicates") and not t.get("control_context")
                    and (not loop_line or not int(t.get("original_line", 0) or 0) or int(t.get("original_line", 0) or 0) < loop_line)
                ]
                if not prior:
                    continue
                latest = max(prior, key=lambda x: int(x.get("source_order", 0) or 0))
                base = _parse_semantic_expression(store, str(latest.get("value", "")), context)
                if contains_node(base, "CALL") or contains_node(base, "UNSUPPORTED"):
                    continue
                if set(free_symbols(base)) - context.allowed_interface_symbols():
                    continue
                p_ast = parse_expression(pointer, context)
                c_ast = parse_expression(counter, context)
                init_ast = _parse_semantic_expression(store, initial_text, context)
                offset = _make_binary("-", c_ast, init_ast, node_type(c_ast))
                expected = _make_binary("+", base, offset, node_type(base))
                relation_ast = _make_binary("==", p_ast, expected, bool_type())
                rid = store.add_clause(
                    pack=pack, clause_kind="LOOP_INVARIANT", expression=relation_ast,
                    generation_strategy="COUPLED_POINTER_COUNTER_INVARIANT",
                    candidate_strength=CandidateStrength.STRUCTURAL_INVARIANT.value,
                    source_demand_ids=list(pack.get("demand_ids", [])),
                    source_family_ids=list(pack.get("family_ids", [])),
                    risk_flags=["LOOP_INVARIANT_REQUIRES_WP_CERTIFICATION"],
                    metadata={"pointer": pointer, "counter": counter, "base": render_expression(base)},
                    context=context,
                )
                if rid:
                    clause_ids.append(rid)

    # 1b) Aggregate-state ranges preserved by modulo-normalized updates.
    # These relations are derived from source-global structural witnesses and
    # are useful when the loop body reaches the state only through an internal
    # helper call.
    for cid in _struct_state_range_clauses(store, pack, clause_kind="LOOP_INVARIANT"):
        if cid:
            clause_ids.append(cid)

    # 2) Inductive prefix summaries for simple array/member initialization
    #    loops.  These are deliberately disabled for early-control loops and
    #    memory-dependent RHS expressions where aliasing would make the lifted
    #    relation non-local.
    if dimensions and not _loop_has_early_control(store, pack):
        dimension = dimensions[0]
        variable = str(dimension.get("variable", ""))
        initial = str(dimension.get("initializer_expression", ""))
        if variable and not initial:
            initial = recover_preloop_initializer(
                str(pack.get("source_excerpt", "") or ""),
                function_original_line=int((pack.get("function", {}) or {}).get("original_line", 0) or 0),
                loop_original_line=int((loop or {}).get("original_line", 0) or 0),
                variable=variable,
            )
        direction = str(dimension.get("step_direction", "")).upper()
        magnitude = str(dimension.get("step_magnitude", "1"))
        updates = list(loop.get("raw", {}).get("body_update_expressions", []) or [])
        mutable_roots = _written_roots(loop)
        iteration_aliases = _loop_iteration_aliases(store, pack, loop, context)
        if variable and initial and magnitude in {"1", "+1"} and direction in {"INCREASE", "INCREASING", "DECREASE", "DECREASING"}:
            if context.type_of(variable).kind == "UNKNOWN":
                context.add_local(variable, integer_type("integer", "MEDIUM"))
            ivar = parse_expression(variable, context)
            init_ast = parse_expression(initial, context)
            qname = "__abds_k"
            qnode = node("SYMBOL", integer_type("integer", "HIGH"), name=qname)
            emitted = 0
            for update in updates:
                if emitted >= MAX_PREFIX_INVARIANTS_PER_LOOP:
                    break
                parts = _assignment_parts(str(update))
                if not parts or parts[1] != "=":
                    continue
                target_text, _, value_text = parts
                target = parse_expression(target_text, context)
                if variable not in set(free_symbols(target)) or not any(x.get("node") == "INDEX" for x in walk_ast(target)):
                    continue
                value = _substitute_iteration_aliases(parse_expression(value_text, context), iteration_aliases)
                if contains_node(value, "CALL") or contains_node(value, "UNSUPPORTED"):
                    continue
                rhs_symbols = set(free_symbols(value)) - {variable}
                if rhs_symbols & ((mutable_roots - {variable}) - set(iteration_aliases)):
                    continue
                target_root = _interface_root(target)
                memory_roots = _memory_access_roots(value)
                if target_root and target_root in memory_roots:
                    continue
                pointer_memory_roots = {
                    root for root in memory_roots
                    if root in context.parameter_names and context.type_of(root).is_pointer
                }
                if pointer_memory_roots:
                    interface_context = store.inputs.types.clone_for_function(function_id, include_locals=False)
                    if any(
                        _loop_parameter_affine_range(store, pack, loop, root, interface_context, access_mode="READ") is None
                        for root in pointer_memory_roots
                    ):
                        continue
                    if target_root in context.parameter_names and context.type_of(target_root).is_pointer:
                        if _loop_parameter_affine_range(store, pack, loop, target_root, interface_context, access_mode="WRITE") is None:
                            continue
                target_k = substitute_symbols(target, {variable: qnode})
                value_k = substitute_symbols(value, {variable: qnode})
                equality = _make_binary("==", target_k, value_k, bool_type())
                if direction.startswith("INCREAS"):
                    lower = _make_binary("<=", init_ast, qnode, bool_type())
                    upper = _make_binary("<", qnode, ivar, bool_type())
                else:
                    lower = _make_binary("<", ivar, qnode, bool_type())
                    upper = _make_binary("<=", qnode, init_ast, bool_type())
                domain = _make_binary("&&", lower, upper, bool_type())
                implication = _make_binary("==>", domain, equality, bool_type())
                quantified = node(
                    "QUANTIFIER", bool_type(), quantifier="\\forall",
                    variable=qname, variable_type=integer_type("integer", "HIGH").to_dict(), body=implication,
                )
                cid = store.add_clause(
                    pack=pack, clause_kind="LOOP_INVARIANT", expression=quantified,
                    generation_strategy="INDUCTIVE_PREFIX_WRITE_SUMMARY",
                    candidate_strength=CandidateStrength.PREFIX_RELATIONAL_INVARIANT.value,
                    source_demand_ids=list(pack.get("demand_ids", [])),
                    source_family_ids=list(pack.get("family_ids", [])),
                    covered_completion_slot_ids=_completion_slots(pack, "LOOP_WRITE_INVARIANT", subject=target_text),
                    risk_flags=["QUANTIFIED_INVARIANT_REQUIRES_WP_CERTIFICATION"],
                    metadata={"source_update": str(update), "induction_variable": variable, "prefix_summary": True},
                    context=context,
                )
                if cid:
                    clause_ids.append(cid)
                    emitted += 1

    # 3) Closed finite-state locals (boolean/carry/status variables).
    clause_ids.extend(_build_finite_local_domain_invariants(store, pack, context))

    # 4) Monotone early-exit scans: continuation proves that every
    #    previously visited position falsified the exit predicate.
    clause_ids.extend(_build_scan_history_invariants(store, pack, context, dimensions, models))

    clause_ids = [
        cid for cid in unique_preserve(clause_ids)
        if cid in store.clauses
        and store.clauses[cid].get("status") == CandidateStatus.STATICALLY_ADMISSIBLE.value
    ]
    store.add_group(
        pack=pack,
        clause_ids=clause_ids,
        strategy="STRUCTURAL_AND_PREFIX_LOOP_INVARIANTS",
        source_demand_ids=list(pack.get("demand_ids", [])),
        source_family_ids=list(pack.get("family_ids", [])),
        alternative_kind="LOOP_INVARIANT_SET",
        notes=["Structural and prefix relational invariants remain uncertified until Stage E."],
    )

def _build_loop_variant(store: CandidateStore, pack: Mapping[str, Any]) -> None:
    context = store.inputs.types.clone_for_function(str(pack.get("target_function_id", "")))
    _add_function_locals(context, pack)
    clause_ids: List[str] = []
    observations = list(pack.get("observations", []))
    for observation in observations:
        loop_model = observation.get("observation_context", {}).get("loop_model", {})
        text = str(loop_model.get("variant_candidate") or observation.get("demand_predicate") or "")
        if not text:
            continue
        expression = parse_expression(text, context)
        clause_ids.append(store.add_clause(
            pack=pack,
            clause_kind="LOOP_VARIANT",
            expression=expression,
            generation_strategy="STRUCTURAL_LOOP_VARIANT",
            candidate_strength=CandidateStrength.STRUCTURAL_VARIANT.value,
            source_demand_ids=[str(observation.get("demand_id", ""))],
            source_family_ids=list(pack.get("family_ids", [])),
            supported_demand_ids=[str(observation.get("demand_id", ""))],
            covered_completion_slot_ids=_completion_slots(pack, "LOOP_TERMINATION"),
            source_fact_ids=[str(loop_model.get("update_fact_id", ""))],
            risk_flags=["TERMINATION_REQUIRES_WP_CERTIFICATION"],
            metadata={"loop_model": dict(loop_model)},
            context=context,
        ))

    # Semantic-completion route when no Stage-C termination demand existed.
    if not observations:
        for dimension in list(pack.get("loop", {}).get("progress_dimensions", []) or [])[:1]:
            variable = str(dimension.get("variable", ""))
            bound = str(dimension.get("bound_expression", ""))
            direction = str(dimension.get("step_direction", "")).upper()
            if not variable or not bound or direction not in {"INCREASE", "INCREASING", "DECREASE", "DECREASING"}:
                continue
            if context.type_of(variable).kind == "UNKNOWN":
                context.add_local(variable, integer_type("integer", "MEDIUM"))
            left_text, right_text = (bound, variable) if direction.startswith("INCREAS") else (variable, bound)
            expression = _make_binary("-", parse_expression(left_text, context), parse_expression(right_text, context))
            clause_ids.append(store.add_clause(
                pack=pack, clause_kind="LOOP_VARIANT", expression=expression,
                generation_strategy="STRUCTURAL_LOOP_VARIANT",
                candidate_strength=CandidateStrength.STRUCTURAL_VARIANT.value,
                source_demand_ids=[], source_family_ids=[], supported_demand_ids=[],
                covered_completion_slot_ids=_completion_slots(pack, "LOOP_TERMINATION", subject=variable),
                risk_flags=["TERMINATION_REQUIRES_WP_CERTIFICATION"],
                metadata={"progress_dimension": dict(dimension), "semantic_completion": True},
                context=context,
            ))
    clause_ids = unique_preserve(x for x in clause_ids if x)
    store.add_group(
        pack=pack,
        clause_ids=clause_ids,
        strategy="STRUCTURAL_LOOP_VARIANT",
        source_demand_ids=list(pack.get("demand_ids", [])),
        source_family_ids=list(pack.get("family_ids", [])),
        alternative_kind="LOOP_VARIANT",
        covered_demand_ids=list(pack.get("demand_ids", [])) if observations else [],
        coverage_basis="STRUCTURAL_LOOP_MODEL",
    )

def generate_candidates(inputs: StageDInputs, packs: Sequence[Mapping[str, Any]]) -> CandidateStore:
    store = CandidateStore(inputs)
    models = PureModelLibrary(inputs, store.semantics)
    for pack in packs:
        slot = str(pack.get("interface_slot", ""))
        if pack.get("semantic_transitions_truncated"):
            store.diagnostic(
                "TARGET_TRANSITIONS_TRUNCATED",
                "target pack exceeded the semantic transition budget and is blocked from exact lifting",
                severity="WARNING",
                target_pack_id=pack.get("target_pack_id"),
            )
        if slot == "ENSURES":
            support_preconditions = unique_preserve(
                _pointer_validity_clauses(store, pack)
                + _nested_pointer_validity_clauses(store, pack)
                + _structured_index_safety_clauses(store, pack)
                + _struct_state_range_clauses(store, pack, clause_kind="REQUIRES")
                + _loop_transform_separation_clauses(store, pack)
                + _definedness_precondition_clauses(store, pack, models)
                + _static_access_bound_preconditions(store, pack)
            )
            return_clauses = _build_return_clauses(store, pack, models)
            sign_summary_clauses = _build_floating_nonnegative_return_summary(store, pack)
            write_clauses = _build_write_clauses(store, pack, models)
            loop_exit_clauses = _build_loop_exit_write_clauses(store, pack)
            frame_clause = _build_frame_clause(store, pack)
            generated_primary = unique_preserve(
                support_preconditions
                + write_clauses
                + loop_exit_clauses
                + return_clauses
                + sign_summary_clauses
                + ([frame_clause] if frame_clause else [])
            )
            # One unsupported relation must not poison independently useful
            # semantic clauses.  Keep blocked candidates in the report for
            # diagnostics, but construct the implementation group only from
            # statically admissible clauses; residual objectives then become
            # explicit fallback/composition work.
            primary = [
                clause_id for clause_id in generated_primary
                if clause_id in store.clauses
                and store.clauses[clause_id].get("status") == CandidateStatus.STATICALLY_ADMISSIBLE.value
            ]
            completion_coverage = unique_preserve(
                slot_id
                for clause_id in primary
                for slot_id in store.clauses[clause_id].get("covered_completion_slot_ids", [])
            )
            if (
                return_clauses
                and _return_completion_slots(pack)
                and all(
                    clause_id in store.clauses
                    and store.clauses[clause_id].get("status") == CandidateStatus.STATICALLY_ADMISSIBLE.value
                    and bool(store.clauses[clause_id].get("metadata", {}).get("return_relation_set_complete", True))
                    for clause_id in return_clauses
                )
            ):
                completion_coverage = unique_preserve(
                    completion_coverage + _return_completion_slots(pack)
                )
            store.add_group(
                pack=pack,
                clause_ids=primary,
                strategy="IMPLEMENTATION_SEMANTIC_LIFTING",
                source_demand_ids=list(pack.get("demand_ids", [])),
                source_family_ids=list(pack.get("family_ids", [])),
                alternative_kind="PRIMARY_IMPLEMENTATION_MODEL",
                covered_completion_slot_ids=completion_coverage,
                notes=[
                    "All clauses are unverified until Stage E local-validity and proof-impact certification.",
                    "Blocked sibling clauses are retained as diagnostics but excluded from this admissible subgroup.",
                ],
            )
            if not return_clauses and not write_clauses:
                store.diagnostic(
                    "NO_IMPLEMENTATION_SUPPORTED_POSTCONDITION",
                    "no call-free return or write relation could be lifted for this target",
                    severity="WARNING",
                    target_pack_id=pack.get("target_pack_id"),
                    target_function=pack.get("target_function"),
                )
        elif slot == "REQUIRES":
            _build_precondition_groups(store, pack, models)
        elif slot == "LOOP_INVARIANT":
            _build_loop_invariants(store, pack, models)
        elif slot == "LOOP_ASSIGNS":
            _build_loop_assigns(store, pack)
        elif slot == "LOOP_VARIANT":
            _build_loop_variant(store, pack)
        elif slot == "ASSIGNS":
            frame = _build_frame_clause(store, pack)
            if frame:
                store.add_group(
                    pack=pack,
                    clause_ids=[frame],
                    strategy="SOURCE_DERIVED_FRAME",
                    source_demand_ids=list(pack.get("demand_ids", [])),
                    source_family_ids=list(pack.get("family_ids", [])),
                    alternative_kind="FRAME_CANDIDATE",
                )
        else:
            store.diagnostic(
                "UNSUPPORTED_INTERFACE_SLOT",
                "Stage D.3 fails closed for this interface slot",
                severity="WARNING",
                target_pack_id=pack.get("target_pack_id"),
                interface_slot=slot,
            )
    return store

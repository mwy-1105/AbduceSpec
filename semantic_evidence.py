"""Forward semantic evidence extraction for AbduceSpec Stage B.3.

The extractor is deliberately conservative: evidence is provenance-labelled and
never substitutes for Frama-C/WP.  Stage B.3 adds stable source-local evidence
identity, exact contract-clause ordinals, structured switch/case return models,
and transitive control-model completeness for interprocedural evidence.
"""
from __future__ import annotations

from bisect import bisect_right
from collections import defaultdict
import re
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

from c_lexer import Token, normalize_tokens, split_top_level, stable_id
from expression_utils import (
    identifier_set,
    malformed_expression_reason,
    normalize_actual_map,
    replace_local_indices_with_wildcard,
    substitute_identifiers,
)
from program_index import ProgramIndexer
from source_map import build_line_anchor, normalize_property_text
from stage_b_schema import Confidence, Diagnostic, EvidenceFact
from type_environment import TypeEnvironment

_ASSIGNMENT_OPERATORS = {"=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="}
_COMPARISON_NEGATION = {"<": ">=", "<=": ">", ">": "<=", ">=": "<", "==": "!=", "!=": "=="}
_TYPE_WORDS = {
    "auto", "char", "const", "double", "enum", "extern", "float", "inline",
    "int", "long", "register", "restrict", "short", "signed", "static",
    "struct", "typedef", "union", "unsigned", "void", "volatile", "_Atomic",
    "_Bool", "_Complex", "_Thread_local", "typeof", "__typeof__",
}
_FUNCTION_CONTRACT_TYPES = {
    "REQUIRES", "ENSURES", "ASSIGNS", "ASSUMES", "EXITS", "BEHAVIOR",
    "COMPLETE_BEHAVIORS", "DISJOINT_BEHAVIORS", "DECREASES",
}
_LOOP_CONTRACT_TYPES = {"LOOP_INVARIANT", "LOOP_ASSIGNS", "LOOP_VARIANT"}

# Standard C abrupt-termination functions.  These calls do not return to the
# caller, so they are control-complete even when their library bodies are not
# present in the translation unit.  Unknown external calls remain fail-closed.
_ABRUPT_TERMINATION_ARITY = {
    "exit": 1,
    "_Exit": 1,
    "quick_exit": 1,
    "abort": 0,
}


class SemanticEvidenceExtractor:
    def __init__(
        self,
        indexer: ProgramIndexer,
        *,
        max_evidence_per_function: int = 20000,
        max_interprocedural_iterations: int = 64,
    ):
        self.indexer = indexer
        self.tokens = indexer.tokens
        self.all_tokens = indexer.all_tokens
        self.source = indexer.source
        self.source_map = indexer.source_map
        self.max_evidence_per_function = max_evidence_per_function
        self.max_interprocedural_iterations = max_interprocedural_iterations
        self.facts: List[Dict[str, Any]] = []
        self.annotations: List[Dict[str, Any]] = []
        self.function_summaries: List[Dict[str, Any]] = []
        self.observable_exit_summaries: List[Dict[str, Any]] = []
        self.call_effects: List[Dict[str, Any]] = []
        self.diagnostics: List[Diagnostic] = []
        self.type_environment = TypeEnvironment(indexer)
        self._known_type_identifiers: Set[str] = set(self.type_environment.typedef_names) | set(_TYPE_WORDS)
        type_records: List[Mapping[str, Any]] = []
        type_records.extend(self.type_environment.global_symbols.values())
        for symbols in self.type_environment.function_symbols.values():
            type_records.extend(symbols.values())
        for fields in self.type_environment.struct_fields.values():
            type_records.extend(fields.values())
        for record in type_records:
            for identifier in re.findall(r"[A-Za-z_]\w*", str(record.get("base_type", ""))):
                self._known_type_identifiers.add(identifier)
        self._guard_regions: List[Dict[str, Any]] = []
        self._guard_regions_by_function: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
        self._facts_by_function: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
        self._parameter_names_by_function: Dict[str, Set[str]] = {
            function["entity_id"]: {
                parameter.get("name", "")
                for parameter in function.get("parameters", [])
                if parameter.get("name")
            }
            for function in indexer.functions
        }
        self._global_names: Set[str] = {
            item.get("name", "") for item in indexer.globals if item.get("name")
        }
        self._local_names_by_function: Dict[str, Set[str]] = {
            str(function.get("entity_id", "")): set(
                self.type_environment.local_names(str(function.get("entity_id", "")))
            )
            for function in indexer.functions
        }
        self._token_starts = [token.start for token in self.tokens]
        self._control_context_cache: Dict[Tuple[str, int], List[Dict[str, Any]]] = {}
        self.switch_models: List[Dict[str, Any]] = []
        self._switch_case_regions_by_function: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
        self._switch_model_by_guard_id: Dict[str, Dict[str, Any]] = {}
        self._summary_by_function_id: Dict[str, Dict[str, Any]] = {}
        self._interprocedural_fixpoint_complete = True
        self._declaration_by_id: Dict[str, Dict[str, Any]] = {
            str(item.get("entity_id", "")): item
            for item in indexer.function_declarations
            if item.get("entity_id")
        }

    def build(self) -> Dict[str, Any]:
        self._extract_guards()
        self._extract_switch_models()
        self._extract_annotations()
        for function in self.indexer.functions:
            self._extract_function_facts(function)
        self._derive_guard_facts()
        self._derive_loop_bound_facts()
        self._build_function_summaries()
        self._build_observable_exit_summaries()
        self._propagate_interprocedural_summaries()
        self._build_call_effects()
        quality = self._quality()
        return {
            "facts": self.facts,
            "annotations": self.annotations,
            "function_summaries": self.function_summaries,
            "observable_exit_summaries": self.observable_exit_summaries,
            "call_effects": self.call_effects,
            "control_models": {
                "switches": self.switch_models,
                "num_switches": len(self.switch_models),
                "num_complete_switches": sum(bool(item.get("model_complete")) for item in self.switch_models),
                "all_switches_complete": all(bool(item.get("model_complete")) for item in self.switch_models),
            },
            "type_environment": self._type_environment_summary(),
            "quality": quality,
            "diagnostics": [diagnostic.to_dict() for diagnostic in self.diagnostics],
            "counts": self._counts(),
        }

    # ------------------------------------------------------------------
    # ACSL contracts and control structure
    # ------------------------------------------------------------------

    def _extract_annotations(self) -> None:
        seen: Set[Tuple[int, str]] = set()
        clause_ordinals: Dict[Tuple[str, str], int] = defaultdict(int)
        for token in self.all_tokens:
            if token.kind not in {"ACSL_LINE", "ACSL_BLOCK"}:
                continue
            for clause in split_acsl_clauses(token.value):
                normalized = normalize_property_text(clause)
                if not normalized:
                    continue
                key = (token.start, normalized)
                if key in seen:
                    continue
                seen.add(key)
                clause_type = acsl_clause_type(normalized)
                host = self._annotation_host(token, clause_type)
                function = host.get("function", {})
                loop = host.get("loop", {})
                statement = host.get("statement", {})
                # Function contracts are represented at the function interface;
                # loop contracts at the loop header; statement annotations retain
                # their own stable original location (or the associated source
                # program point when they were inserted into a candidate file).
                if loop and clause_type in _LOOP_CONTRACT_TYPES:
                    original_line = int(loop.get("original_line") or token.line)
                elif clause_type in _FUNCTION_CONTRACT_TYPES and host.get("host_kind") in {
                    "FUNCTION_CONTRACT", "FUNCTION_DECLARATION_CONTRACT"
                }:
                    original_line = int(function.get("original_line") or token.line)
                else:
                    original_line = self.source_map.semantic_original_line(token.line)
                if statement and statement.get("raw", {}).get("start_token") is not None:
                    token_index = int(statement.get("raw", {}).get("start_token", 0))
                elif self.tokens:
                    # A statement annotation at a case label may have no preceding
                    # statement.  Use the first following C token so the enclosing
                    # structured control region is recovered exactly.
                    token_index = min(
                        len(self.tokens) - 1,
                        max(0, bisect_right(self._token_starts, max(token.start, token.end - 1))),
                    )
                else:
                    token_index = 0
                control_context = (
                    self._control_context(function.get("entity_id", ""), token_index)
                    if function else []
                )
                function_id = str(function.get("entity_id", ""))
                host_entity_id = str(
                    loop.get("entity_id", "")
                    or statement.get("entity_id", "")
                    or function.get("entity_id", "")
                )
                ordinal_key = (host_entity_id or f"unbound:{function_id}", clause_type)
                clause_ordinals[ordinal_key] += 1
                clause_ordinal = clause_ordinals[ordinal_key]
                annotation_id = stable_id(
                    "ann", host_entity_id, clause_type, normalized, clause_ordinal,
                )
                binding_confidence = host.get("confidence", Confidence.LOW.value)
                annotation = {
                    "annotation_id": annotation_id,
                    "clause_type": clause_type,
                    "clause_ordinal": clause_ordinal,
                    "text": normalized,
                    "function_id": function.get("entity_id", ""),
                    "function": function.get("name", ""),
                    "loop_id": loop.get("entity_id", ""),
                    "host_kind": host.get("host_kind", "UNBOUND"),
                    "host_entity_id": host_entity_id,
                    "binding_confidence": binding_confidence,
                    "binding_complete": (
                        bool(function) if clause_type in _FUNCTION_CONTRACT_TYPES
                        else bool(loop) and bool(host.get("binding_unique", False))
                        if clause_type in _LOOP_CONTRACT_TYPES
                        else True
                    ),
                    "binding_unique": bool(host.get("binding_unique", True)),
                    "binding_reason": host.get("binding_reason", ""),
                    "line": token.line,
                    "original_line": original_line,
                    "source_anchor": build_line_anchor(self.source, token.line),
                    "original_anchor": (
                        loop.get("original_anchor", "")
                        if loop and clause_type in _LOOP_CONTRACT_TYPES else
                        function.get("original_anchor", "")
                        if clause_type in _FUNCTION_CONTRACT_TYPES and host.get("host_kind") in {
                            "FUNCTION_CONTRACT", "FUNCTION_DECLARATION_CONTRACT"
                        } else
                        statement.get("original_anchor", "")
                        or build_line_anchor(self.indexer.original_source, original_line)
                    ),
                    "control_context": control_context,
                    "origin": "SOURCE_ACSL",
                    "source_order": token.start,
                    "raw": {"start_offset": token.start, "end_offset": token.end},
                }
                self.annotations.append(annotation)
                if clause_type in _FUNCTION_CONTRACT_TYPES and not function:
                    self.diagnostics.append(
                        Diagnostic(
                            category="UNBOUND_FUNCTION_CONTRACT",
                            message=f"Could not bind ACSL clause to a following function: {normalized}",
                            severity="error",
                            file=self.indexer.source_path,
                            line=token.line,
                            entity_id=annotation_id,
                        )
                    )
                if clause_type in _LOOP_CONTRACT_TYPES and not annotation["binding_complete"]:
                    self.diagnostics.append(
                        Diagnostic(
                            category="UNBOUND_OR_AMBIGUOUS_LOOP_CONTRACT",
                            message=(
                                "Could not uniquely bind loop ACSL clause to the immediately "
                                f"following source-order loop: {normalized}"
                            ),
                            severity="error",
                            file=self.indexer.source_path,
                            line=token.line,
                            entity_id=annotation_id,
                            raw=str(host.get("binding_reason", "")),
                        )
                    )

    def _annotation_host(self, token: Token, clause_type: str) -> Dict[str, Any]:
        containing = self._function_for_line(token.line)
        if clause_type in _LOOP_CONTRACT_TYPES and containing:
            candidates: List[Tuple[int, Mapping[str, Any]]] = []
            for loop in self.indexer.loops:
                if loop.get("function_id") != containing.get("entity_id"):
                    continue
                start_offset = int(loop.get("raw", {}).get("start_offset", -1))
                if start_offset < token.end:
                    continue
                gap = self.source[token.end:start_offset]
                if _comment_whitespace_only(gap):
                    candidates.append((start_offset, loop))
            candidates.sort(key=lambda item: (
                item[0],
                int(item[1].get("raw", {}).get("function_local_significant_token_ordinal", 0)),
                str(item[1].get("entity_id", "")),
            ))
            if candidates:
                nearest_offset = candidates[0][0]
                nearest = [loop for offset, loop in candidates if offset == nearest_offset]
                if len(nearest) == 1:
                    return {
                        "function": containing,
                        "loop": nearest[0],
                        "host_kind": "LOOP_CONTRACT",
                        "confidence": Confidence.EXACT.value,
                        "binding_unique": True,
                        "binding_reason": "unique immediately-following loop by source offset",
                    }
                return {
                    "function": containing,
                    "loop": {},
                    "host_kind": "AMBIGUOUS_LOOP_CONTRACT",
                    "confidence": Confidence.LOW.value,
                    "binding_unique": False,
                    "binding_reason": "multiple loops share the nearest source offset",
                }
            return {
                "function": containing,
                "loop": {},
                "host_kind": "UNBOUND_LOOP_CONTRACT",
                "confidence": Confidence.LOW.value,
                "binding_unique": False,
                "binding_reason": "no immediately-following loop separated only by comments/whitespace",
            }
        if containing:
            preceding = [
                statement for statement in self.indexer.statements
                if statement.get("function_id") == containing.get("entity_id")
                and int(statement.get("raw", {}).get("end_offset", -1)) >= 0
                and int(statement.get("raw", {}).get("end_offset", -1)) <= token.start
            ]
            statement = max(
                preceding,
                key=lambda item: int(item.get("raw", {}).get("end_offset", -1)),
                default={},
            )
            return {
                "function": containing,
                "loop": {},
                "statement": statement,
                "host_kind": "STATEMENT_ANNOTATION",
                "confidence": Confidence.EXACT.value if statement else Confidence.HIGH.value,
                "binding_unique": True,
                "binding_reason": "nearest preceding statement in containing function",
            }
        if clause_type in _FUNCTION_CONTRACT_TYPES:
            candidates = []
            for function in self.indexer.functions:
                start_offset = int(function.get("raw", {}).get("start_offset", -1))
                if start_offset >= token.end:
                    candidates.append((start_offset, "FUNCTION_CONTRACT", function))
            for declaration in self.indexer.function_declarations:
                start_offset = int(declaration.get("raw", {}).get("start_offset", -1))
                if start_offset >= token.end:
                    candidates.append((start_offset, "FUNCTION_DECLARATION_CONTRACT", declaration))
            eligible = []
            for start_offset, host_kind, function in candidates:
                if _comment_whitespace_only(self.source[token.end:start_offset]):
                    eligible.append((start_offset, host_kind, function))
            eligible.sort(key=lambda item: (item[0], str(item[2].get("entity_id", ""))))
            if eligible:
                nearest_offset = eligible[0][0]
                nearest = [item for item in eligible if item[0] == nearest_offset]
                if len(nearest) == 1:
                    _, host_kind, function = nearest[0]
                    return {
                        "function": function,
                        "loop": {},
                        "host_kind": host_kind,
                        "confidence": Confidence.EXACT.value,
                        "binding_unique": True,
                        "binding_reason": "unique immediately-following function interface",
                    }
        return {
            "function": {}, "loop": {}, "host_kind": "UNBOUND",
            "confidence": Confidence.LOW.value, "binding_unique": False,
            "binding_reason": "no unique annotation host",
        }

    def _extract_guards(self) -> None:
        loop_by_line = {(loop["function_id"], loop["line"]): loop for loop in self.indexer.loops}
        for function in self.indexer.functions:
            raw = function["raw"]
            start = int(raw["body_open_token"]) + 1
            end = int(raw["body_close_token"])
            index = start
            ordinal = 0
            while index < end:
                token = self.tokens[index]
                if token.value not in {"if", "switch", "for", "while"}:
                    index += 1
                    continue
                condition_open = index + 1
                if condition_open >= end or self.tokens[condition_open].value != "(":
                    index += 1
                    continue
                condition_close = self.indexer.pairs.get(condition_open)
                if condition_close is None or condition_close >= end:
                    index += 1
                    continue
                condition_tokens = self.tokens[condition_open + 1:condition_close]
                if token.value == "for":
                    parts = split_top_level(condition_tokens, delimiter=";")
                    condition_tokens = parts[1] if len(parts) == 3 else condition_tokens
                condition = normalize_tokens(condition_tokens)
                body_start = condition_close + 1
                body_end = self.indexer._statement_end(body_start, end)
                else_start = else_end = None
                if token.value == "if":
                    cursor = body_end + 1
                    if cursor < end and self.tokens[cursor].value == "else":
                        else_start = cursor + 1
                        else_end = self.indexer._statement_end(else_start, end)
                original_line = self.source_map.semantic_original_line(token.line)
                guard_id = stable_id(
                    "guard", function["entity_id"], token.value, condition,
                    build_line_anchor(self.indexer.original_source, original_line), ordinal,
                )
                linked_loop = loop_by_line.get((function["entity_id"], token.line), {})
                fact = EvidenceFact(
                    entity_id=guard_id,
                    kind="EVIDENCE",
                    function_id=function["entity_id"],
                    function=function["name"],
                    line=token.line,
                    end_line=self.tokens[body_end].end_line,
                    original_line=original_line,
                    original_end_line=self.source_map.semantic_original_line(self.tokens[body_end].end_line),
                    source_anchor=build_line_anchor(self.source, token.line),
                    original_anchor=build_line_anchor(self.indexer.original_source, original_line),
                    normalized_text=condition,
                    origin="SOURCE",
                    confidence=Confidence.HIGH.value,
                    fact_type="GUARD",
                    expression=condition,
                    type_category="CONTROL_PREDICATE",
                    branch="CONDITION",
                    provenance=[linked_loop.get("entity_id", "")] if linked_loop else [],
                    raw={
                        "control_type": token.value.upper(),
                        "guard_token": index,
                        "condition_start_token": condition_open + 1,
                        "condition_end_token": condition_close - 1,
                        "then_start_token": body_start,
                        "then_end_token": body_end,
                        "then_original_start_line": self.source_map.semantic_original_line(self.tokens[body_start].line),
                        "then_original_end_line": self.source_map.semantic_original_line(self.tokens[body_end].end_line),
                        "else_start_token": else_start,
                        "else_end_token": else_end,
                        "else_original_start_line": self.source_map.semantic_original_line(self.tokens[else_start].line) if else_start is not None else None,
                        "else_original_end_line": self.source_map.semantic_original_line(self.tokens[else_end].end_line) if else_end is not None else None,
                    },
                ).to_dict()
                self._add_fact(fact)
                self._guard_regions.append(fact)
                self._guard_regions_by_function[function["entity_id"]].append(fact)
                ordinal += 1
                index += 1
        for function_id in self._guard_regions_by_function:
            self._guard_regions_by_function[function_id].sort(
                key=lambda guard: int(guard.get("raw", {}).get("guard_token", 0))
            )

    def _extract_switch_models(self) -> None:
        """Build exact switch/case regions when the source shape is unambiguous.

        The model is intentionally conservative.  A switch is complete when it
        has a braced body, at most one explicit default label and every explicit
        case arm ends in an unconditional top-level transfer
        (return/break/goto/continue).  A switch with no ``default`` is still
        structurally complete: C defines the unmatched-selector path as flowing
        directly to the statement following the switch.  More complicated
        fallthrough remains visible but is not certified.
        """
        for guard in self._guard_regions:
            raw = guard.get("raw", {})
            if str(raw.get("control_type", "")) != "SWITCH":
                continue
            function_id = str(guard.get("function_id", ""))
            condition = str(guard.get("expression", ""))
            body_open = raw.get("then_start_token")
            body_close = raw.get("then_end_token")
            issues: List[str] = []
            cases: List[Dict[str, Any]] = []
            if body_open is None or body_close is None:
                issues.append("MISSING_SWITCH_BODY")
            else:
                body_open = int(body_open)
                body_close = int(body_close)
                if not (0 <= body_open < len(self.tokens) and self.tokens[body_open].value == "{"):
                    issues.append("UNBRACED_SWITCH_BODY")
                elif not (body_open < body_close < len(self.tokens) and self.tokens[body_close].value == "}"):
                    issues.append("UNBALANCED_SWITCH_BODY")
                else:
                    labels: List[Dict[str, Any]] = []
                    depth = 0
                    index = body_open + 1
                    while index < body_close:
                        value = self.tokens[index].value
                        if value == "{":
                            depth += 1
                            index += 1
                            continue
                        if value == "}":
                            depth = max(0, depth - 1)
                            index += 1
                            continue
                        if depth != 0 or value not in {"case", "default"}:
                            index += 1
                            continue
                        label_kind = "DEFAULT" if value == "default" else "CASE"
                        cursor = index + 1
                        paren = bracket = brace = ternary = 0
                        colon = None
                        while cursor < body_close:
                            token_value = self.tokens[cursor].value
                            if token_value == "(":
                                paren += 1
                            elif token_value == ")" and paren:
                                paren -= 1
                            elif token_value == "[":
                                bracket += 1
                            elif token_value == "]" and bracket:
                                bracket -= 1
                            elif token_value == "{":
                                brace += 1
                            elif token_value == "}" and brace:
                                brace -= 1
                            elif token_value == "?" and paren == bracket == brace == 0:
                                ternary += 1
                            elif token_value == ":" and paren == bracket == brace == 0:
                                if ternary:
                                    ternary -= 1
                                else:
                                    colon = cursor
                                    break
                            cursor += 1
                        if colon is None:
                            issues.append("UNPARSED_CASE_LABEL")
                            break
                        label_expression = (
                            "" if label_kind == "DEFAULT"
                            else normalize_tokens(self.tokens[index + 1:colon])
                        )
                        if label_kind == "CASE" and (not label_expression or "..." in label_expression):
                            issues.append("UNSUPPORTED_CASE_LABEL")
                        labels.append({
                            "label_token": index,
                            "colon_token": colon,
                            "label_kind": label_kind,
                            "label_expression": label_expression,
                        })
                        index = colon + 1

                    case_values = [
                        item["label_expression"] for item in labels
                        if item["label_kind"] == "CASE" and item["label_expression"]
                    ]
                    default_count = sum(item["label_kind"] == "DEFAULT" for item in labels)
                    if default_count > 1:
                        issues.append("SWITCH_DEFAULT_NOT_UNIQUE")
                    for ordinal, label in enumerate(labels):
                        region_start = int(label["colon_token"]) + 1
                        region_end = (
                            int(labels[ordinal + 1]["label_token"]) - 1
                            if ordinal + 1 < len(labels) else body_close - 1
                        )
                        terminates = self._switch_case_terminates(region_start, region_end)
                        if not terminates:
                            issues.append(f"SWITCH_FALLTHROUGH_OR_PARTIAL_CASE:{ordinal}")
                        if label["label_kind"] == "DEFAULT":
                            predicate = " && ".join(
                                f"({condition})!=({case_value})" for case_value in case_values
                            ) or "1"
                            branch = "DEFAULT"
                        else:
                            predicate = f"({condition})==({label['label_expression']})"
                            branch = "CASE"
                        case_id = stable_id(
                            "case", guard.get("entity_id", ""), label["label_kind"],
                            label["label_expression"], ordinal,
                        )
                        case_item = {
                            "case_id": case_id,
                            "switch_id": guard.get("entity_id", ""),
                            "function_id": function_id,
                            "function": guard.get("function", ""),
                            "condition": condition,
                            "label_kind": label["label_kind"],
                            "label_expression": label["label_expression"],
                            "predicate": predicate,
                            "branch": branch,
                            "body_start_token": region_start,
                            "body_end_token": region_end,
                            "terminates": terminates,
                            "original_line": self.source_map.semantic_original_line(
                                self.tokens[int(label["label_token"])].line
                            ),
                            "confidence": Confidence.HIGH.value if terminates else Confidence.LOW.value,
                        }
                        cases.append(case_item)
                        self._switch_case_regions_by_function[function_id].append(case_item)

            # Zero explicit cases is a legal no-op switch.  Likewise, zero
            # explicit defaults means the unmatched-selector path simply exits
            # the switch.  Neither shape is an ambiguity in the C control flow.
            model_complete = not issues
            model = {
                "switch_id": guard.get("entity_id", ""),
                "function_id": function_id,
                "function": guard.get("function", ""),
                "condition": condition,
                "original_line": guard.get("original_line"),
                "case_ids": [item["case_id"] for item in cases],
                "cases": cases,
                "explicit_default_count": sum(item.get("label_kind") == "DEFAULT" for item in cases),
                "implicit_default_path": not any(item.get("label_kind") == "DEFAULT" for item in cases),
                "model_complete": model_complete,
                "issues": sorted(set(issues)),
                "provenance": "SOURCE_SWITCH_CASE_STRUCTURE",
            }
            self.switch_models.append(model)
            self._switch_model_by_guard_id[str(guard.get("entity_id", ""))] = model
        for function_id in self._switch_case_regions_by_function:
            self._switch_case_regions_by_function[function_id].sort(
                key=lambda item: (int(item.get("body_start_token", 0)), str(item.get("case_id", "")))
            )

    def _switch_case_terminates(self, start: int, end: int) -> bool:
        if start > end:
            return False
        brace = paren = bracket = 0
        index = max(0, start)
        while index <= min(end, len(self.tokens) - 1):
            value = self.tokens[index].value
            if value == "{":
                brace += 1
            elif value == "}" and brace:
                brace -= 1
            elif value == "(":
                paren += 1
            elif value == ")" and paren:
                paren -= 1
            elif value == "[":
                bracket += 1
            elif value == "]" and bracket:
                bracket -= 1
            elif brace == paren == bracket == 0 and value in {"return", "break", "goto", "continue"}:
                previous = self.tokens[index - 1].value if index > start else ""
                # Only a transfer that starts a top-level statement is
                # unconditional for the case arm.  This rejects shapes such as
                # ``if (p) return ...;`` while accepting ``x=1; break;``.
                if index == start or previous in {";", "{", "}"}:
                    return True
            index += 1
        return False

    # ------------------------------------------------------------------
    # Source reads/writes/returns
    # ------------------------------------------------------------------

    def _extract_function_facts(self, function: Mapping[str, Any]) -> None:
        raw = function["raw"]
        start = int(raw["body_open_token"]) + 1
        end = int(raw["body_close_token"])
        local_fact_count = 0
        index = start
        while index < end:
            token = self.tokens[index]
            if token.value in _ASSIGNMENT_OPERATORS:
                left_start, right_end = self._assignment_bounds(index, start, end)
                left_tokens = self.tokens[left_start:index]
                right_tokens = self.tokens[index + 1:right_end]
                lvalue_tokens = canonical_lvalue_tokens(left_tokens)
                target = normalize_tokens(lvalue_tokens)
                # In a simple right-associative assignment chain such as
                # ``a = b = c = 0``, every assigned object receives the value
                # of the terminal RHS.  Recording ``a`` as if its value were
                # the source text ``b=c=0`` leaks assignment syntax into the
                # semantic evidence and, historically, also produced malformed
                # pseudo-lvalues for the inner operators.  Collapse only chains
                # made exclusively from top-level simple ``=`` operators.
                # Compound/nested assignments remain fail-closed.
                semantic_right_tokens = (
                    self._terminal_simple_assignment_rhs(right_tokens)
                    if token.value == "=" else list(right_tokens)
                )
                value = normalize_tokens(semantic_right_tokens)
                # ``.field = value`` and ``[index] = value`` inside a braced
                # initializer are designators, not standalone C assignment
                # expressions.  The enclosing declaration/assignment already
                # records the aggregate write.  Emitting the designator as an
                # independent WRITE creates impossible pseudo-lvalues such as
                # ``.field`` and pollutes exported effects.
                if self._is_initializer_designator_assignment(index, start, target):
                    index += 1
                    continue
                if target:
                    self._add_fact(self._make_access_fact(
                        function, fact_type="WRITE", token_index=index,
                        expression=f"{target}{token.value}{value}", target=target,
                        value=value, operator=token.value, region=memory_region(lvalue_tokens),
                        confidence=Confidence.HIGH.value,
                    ))
                    local_fact_count += 1
                    for read_expression, region in self._extract_read_access_expressions(semantic_right_tokens, str(function.get("entity_id", ""))):
                        self._add_fact(self._make_access_fact(
                            function, fact_type="READ", token_index=index,
                            expression=read_expression, target=read_expression,
                            region=region, confidence=Confidence.MEDIUM.value,
                        ))
                        local_fact_count += 1
                    if token.value != "=":
                        self._add_fact(self._make_access_fact(
                            function, fact_type="READ", token_index=index,
                            expression=target, target=target, region=memory_region(lvalue_tokens),
                            confidence=Confidence.HIGH.value,
                        ))
                        local_fact_count += 1
                index += 1
                continue
            if token.value in {"++", "--"}:
                operand_tokens = self._incdec_operand(index, start, end)
                target = normalize_tokens(operand_tokens)
                if target:
                    region = memory_region(operand_tokens)
                    self._add_fact(self._make_access_fact(
                        function, fact_type="UPDATE", token_index=index,
                        expression=f"{token.value}{target}", target=target,
                        operator=token.value, region=region, confidence=Confidence.HIGH.value,
                    ))
                    self._add_fact(self._make_access_fact(
                        function, fact_type="READ", token_index=index,
                        expression=target, target=target, region=region,
                        confidence=Confidence.HIGH.value,
                    ))
                    local_fact_count += 2
                index += 1
                continue
            if token.value == "return":
                statement_end = self.indexer._statement_end(index, end)
                expression_tokens = self.tokens[index + 1:statement_end]
                expression = normalize_tokens(expression_tokens)
                dependencies = [item[0] for item in self._extract_read_access_expressions(expression_tokens, str(function.get("entity_id", "")))]
                fact = self._make_access_fact(
                    function, fact_type="RETURN", token_index=index,
                    expression=expression, value=expression, confidence=Confidence.HIGH.value,
                )
                fact["raw"]["dependencies"] = dependencies
                self._add_fact(fact)
                local_fact_count += 1
                for read_expression, region in self._extract_read_access_expressions(expression_tokens, str(function.get("entity_id", ""))):
                    self._add_fact(self._make_access_fact(
                        function, fact_type="READ", token_index=index,
                        expression=read_expression, target=read_expression,
                        region=region, confidence=Confidence.MEDIUM.value,
                    ))
                    local_fact_count += 1
            if local_fact_count > self.max_evidence_per_function:
                self.diagnostics.append(Diagnostic(
                    category="EVIDENCE_LIMIT",
                    message=f"Evidence for {function['name']} exceeded {self.max_evidence_per_function}; remaining facts were truncated.",
                    severity="warning", file=self.indexer.source_path,
                    line=function.get("line"), entity_id=function["entity_id"],
                ))
                break
            index += 1

    def _is_initializer_designator_assignment(self, operator_index: int, start: int, target: str) -> bool:
        """Return True for an ``=`` belonging to a C initializer designator.

        In ``T x = { .field = v, [2] = w };`` the two inner equal signs are
        initializer syntax, not assignment expressions.  This routine uses only
        token structure: the pseudo-lvalue starts with ``.`` or ``[`` and the
        operator occurs inside a brace nested below the function body.  A normal
        assignment cannot legally have either prefix, so suppressing such facts
        is conservative and benchmark-independent.
        """
        if self.tokens[operator_index].value != "=":
            return False
        if not (target.startswith(".") or target.startswith("[")):
            return False
        brace_depth = 0
        for token in self.tokens[start:operator_index]:
            if token.value == "{":
                brace_depth += 1
            elif token.value == "}" and brace_depth:
                brace_depth -= 1
        return brace_depth > 0

    def _extract_read_access_expressions(
        self, tokens: Sequence[Token], function_id: str = ""
    ) -> List[Tuple[str, Dict[str, Any]]]:
        """Extract value dependencies while excluding syntactic type names.

        Generic lexical access extraction intentionally knows nothing about the
        translation-unit typedef namespace or type identifiers supplied through
        system headers.  The type environment does: parameter, field and global
        declarations reveal base-type identifiers such as ``uint32_t`` even when
        the typedef definition itself lives outside the source file.  Such names
        are filtered only when they are not shadowed by a visible object symbol.
        """
        visible_objects = set(self.type_environment.function_symbols.get(function_id, {}))
        visible_objects.update(self.type_environment.global_symbols)
        result: List[Tuple[str, Dict[str, Any]]] = []
        for expression, region in extract_access_expressions(tokens):
            base = str(region.get("base", ""))
            if base in self._known_type_identifiers and base not in visible_objects:
                continue
            result.append((expression, region))
        return result

    @staticmethod
    def _terminal_simple_assignment_rhs(tokens: Sequence[Token]) -> List[Token]:
        """Return the terminal RHS of a top-level simple assignment chain.

        C assignment is right-associative.  For ``b = c = expr`` the value of
        the whole expression is the value assigned to ``c``.  Stage B exports
        semantic WRITE evidence rather than raw expression syntax, so a caller
        consuming a fact for an outer target should see ``expr``.  The helper
        intentionally handles only top-level simple ``=`` operators; compound
        assignments, ternaries and assignments nested inside balanced
        parentheses/subscripts are left untouched.
        """
        paren = bracket = brace = 0
        top_level_equals: List[int] = []
        for index, token in enumerate(tokens):
            value = token.value
            if value == "(":
                paren += 1
            elif value == ")" and paren:
                paren -= 1
            elif value == "[":
                bracket += 1
            elif value == "]" and bracket:
                bracket -= 1
            elif value == "{":
                brace += 1
            elif value == "}" and brace:
                brace -= 1
            elif paren == bracket == brace == 0 and value in _ASSIGNMENT_OPERATORS:
                if value != "=":
                    return list(tokens)
                top_level_equals.append(index)
        if not top_level_equals:
            return list(tokens)
        tail = list(tokens[top_level_equals[-1] + 1 :])
        return tail if tail else list(tokens)

    def _assignment_bounds(self, operator_index: int, start: int, end: int) -> Tuple[int, int]:
        """Return token bounds for the assignment expression around ``operator_index``.

        The backward scan must not cross a completed control header.  In legal C,
        an unbraced body may start immediately after ``for (...)``, ``if (...)``,
        ``while (...)`` or ``switch (...)``.  The previous implementation walked
        through those headers and produced pseudo-lvalues such as
        ``i=0;i<n;i++)p[i]``.  Besides being malformed, those strings polluted
        memory-region and dependency analysis.

        This boundary rule is syntax-driven rather than benchmark-driven:
        a closing parenthesis is a statement-prefix boundary only when its
        matching opening parenthesis is immediately preceded by a C control
        keyword.  Parenthesized lvalues, casts and function-call expressions are
        therefore preserved.
        """
        left = operator_index - 1
        paren = bracket = 0
        statement_prefix_keywords = {
            "if", "for", "while", "switch", "else", "do",
            "return", "case", "default", "goto",
        }
        control_with_parentheses = {"if", "for", "while", "switch"}

        while left >= start:
            value = self.tokens[left].value

            if value == ")" and paren == 0:
                opening = self.indexer.pairs.get(left)
                if (
                    opening is not None
                    and opening >= start
                    and opening - 1 >= start
                    and self.tokens[opening - 1].value in control_with_parentheses
                ):
                    # The lvalue begins after the completed control header.
                    left += 1
                    break
                paren += 1
            elif value == ")":
                paren += 1
            elif value == "(" and paren:
                paren -= 1
            elif value == "]":
                bracket += 1
            elif value == "[" and bracket:
                bracket -= 1
            elif paren == bracket == 0 and value in _ASSIGNMENT_OPERATORS:
                # Inner operators of a right-associative assignment chain begin
                # a new lvalue.  Do not absorb the outer target (``a=``) into
                # the lvalue of ``b`` in ``a=b=c``.
                left += 1
                break
            elif paren == bracket == 0 and value in {";", "{", "}", ",", ":"}:
                left += 1
                break
            elif paren == bracket == 0 and value in statement_prefix_keywords:
                left += 1
                break
            left -= 1

        left = max(start, left)
        right = operator_index + 1
        paren = bracket = brace = 0
        while right < end:
            value = self.tokens[right].value
            if value == "(": paren += 1
            elif value == ")":
                if paren: paren -= 1
                elif bracket == brace == 0: break
            elif value == "[": bracket += 1
            elif value == "]" and bracket: bracket -= 1
            elif value == "{": brace += 1
            elif value == "}" and brace: brace -= 1
            elif paren == bracket == brace == 0 and value in {";", ","}: break
            right += 1
        return left, right

    def _incdec_operand(self, index: int, start: int, end: int) -> List[Token]:
        """Return the complete lvalue operand of a prefix/postfix ++/--.

        The former implementation only understood a bare identifier plus ``.``
        or ``->`` member hops.  It therefore reduced legal postfix updates such
        as ``p->items[i]++`` to the closing bracket token ``]``.  That malformed
        HIGH-confidence fact then contaminated exported effects and every caller
        that instantiated them.

        This implementation recognizes an lvalue as a token-structural postfix
        chain (identifier/parenthesized primary, calls, subscripts and member
        access).  It deliberately does not use benchmark names or textual regex
        slicing.  For postfix operators we search for the earliest candidate
        whose lvalue parse ends exactly at the operator; for prefix operators we
        parse directly after the operator.
        """
        # Prefix form: ++x, --p->field, ++a[i], ++(*p).
        if index + 1 < end:
            consumed = self._consume_lvalue_forward(index + 1, end)
            if consumed > index + 1:
                candidate = canonical_lvalue_tokens(self.tokens[index + 1:consumed])
                if candidate:
                    return candidate

        # Postfix form: x++, p->field--, a[i]++, (*p)++.  Restrict the
        # candidate search to the current simple-statement/control-body slice so
        # an earlier statement can never be absorbed into the operand.
        lower = self._simple_expression_left_boundary(index, start)
        best: List[Token] = []
        for candidate_start in range(lower, index):
            consumed = self._consume_lvalue_forward(candidate_start, index)
            if consumed != index:
                continue
            candidate = canonical_lvalue_tokens(self.tokens[candidate_start:index])
            if not candidate:
                continue
            normalized = normalize_tokens(candidate)
            if malformed_expression_reason(normalized):
                continue
            best = candidate
            break
        return best

    def _consume_lvalue_forward(self, start: int, limit: int) -> int:
        """Consume one lvalue-like postfix expression and return its end.

        ``limit`` is exclusive.  The recognizer is intentionally small: it is
        not a general C parser, but it covers the lvalue grammar needed for
        write/update evidence while preserving balanced parenthesized primaries,
        function-returned aggregates/pointers, array subscripts and member
        chains.
        """
        if start >= limit:
            return start
        cursor = start
        # Unary dereference is part of an lvalue.  Multiple stars are legal.
        while cursor < limit and self.tokens[cursor].value == "*":
            cursor += 1
        if cursor >= limit:
            return start

        token = self.tokens[cursor]
        if token.kind == "IDENT":
            cursor += 1
        elif token.value == "(":
            close = self.indexer.pairs.get(cursor)
            if close is None or close >= limit:
                return start
            cursor = close + 1
        else:
            return start

        while cursor < limit:
            value = self.tokens[cursor].value
            if value in {"[", "("}:
                close = self.indexer.pairs.get(cursor)
                if close is None or close >= limit:
                    break
                cursor = close + 1
                continue
            if value in {".", "->"}:
                if cursor + 1 >= limit or self.tokens[cursor + 1].kind != "IDENT":
                    break
                cursor += 2
                continue
            break
        return cursor

    def _simple_expression_left_boundary(self, index: int, start: int) -> int:
        """Find a conservative left boundary for a postfix expression.

        Balanced control headers and ordinary statement separators are hard
        boundaries.  Binary operators need not be enumerated here: candidate
        lvalue parsing rejects a prefix that cannot consume exactly to the ++/--
        token, so ``a + b++`` naturally selects only ``b``.
        """
        cursor = index - 1
        paren = bracket = 0
        while cursor >= start:
            value = self.tokens[cursor].value
            if value == "]":
                bracket += 1
            elif value == "[" and bracket:
                bracket -= 1
            elif value == ")":
                if paren == bracket == 0:
                    opening = self.indexer.pairs.get(cursor)
                    if (
                        opening is not None and opening > start
                        and self.tokens[opening - 1].value in {"if", "for", "while", "switch"}
                    ):
                        return cursor + 1
                paren += 1
            elif value == "(" and paren:
                paren -= 1
            elif paren == bracket == 0 and value in {";", "{", "}", ",", ":"}:
                return cursor + 1
            cursor -= 1
        return start

    def _make_access_fact(
        self, function: Mapping[str, Any], *, fact_type: str, token_index: int,
        expression: str, target: str = "", value: str = "", operator: str = "",
        region: Optional[Dict[str, Any]] = None, confidence: str,
    ) -> Dict[str, Any]:
        token = self.tokens[token_index]
        original_line = self.source_map.semantic_original_line(token.line)
        control_context = self._control_context(function["entity_id"], token_index)
        body_open = int(function.get("raw", {}).get("body_open_token", 0))
        function_local_token_index = max(0, token_index - body_open)
        entity_id = stable_id(
            "fact", function["entity_id"], fact_type, target or expression, operator,
            build_line_anchor(self.indexer.original_source, original_line),
            function_local_token_index,
        )
        classified_region = dict(region or {})
        if classified_region:
            classified_region.update(classify_memory_scope(
                classified_region,
                self._parameter_names_by_function.get(function["entity_id"], set()),
                self._global_names,
                self._local_names_by_function.get(function["entity_id"], set()),
            ))
        return EvidenceFact(
            entity_id=entity_id, kind="EVIDENCE", function_id=function["entity_id"],
            function=function["name"], line=token.line, end_line=token.end_line,
            original_line=original_line, original_end_line=original_line,
            source_anchor=build_line_anchor(self.source, token.line),
            original_anchor=build_line_anchor(self.indexer.original_source, original_line),
            normalized_text=expression, origin="SOURCE", confidence=confidence,
            fact_type=fact_type, expression=expression, target=target, value=value,
            operator=operator, type_category="MEMORY_ACCESS" if classified_region else "EXPRESSION",
            memory_region=classified_region,
            guard_ids=[item["guard_id"] for item in control_context],
            branch=control_context[-1]["branch"] if control_context else "",
            control_context=control_context,
            provenance=["TOKEN_STRUCTURE"], raw={
                "token_index": token_index,
                "function_local_token_index": function_local_token_index,
            },
        ).to_dict()

    def _control_context(self, function_id: str, token_index: int) -> List[Dict[str, Any]]:
        """Return a conservative, ordered path prefix for a source token.

        The model is exact for structurally nested if/loop bodies.  Switch cases,
        calls inside short-circuit conditions, and other constructs whose path
        cannot be reconstructed without a CFG are explicitly marked low
        confidence instead of silently treated as ordinary branch predicates.
        """
        if not function_id:
            return []
        key = (function_id, token_index)
        if key in self._control_context_cache:
            return [dict(item) for item in self._control_context_cache[key]]
        matches: List[Tuple[int, Dict[str, Any]]] = []
        modeled_switch_guards: Set[str] = set()
        for case in self._switch_case_regions_by_function.get(function_id, []):
            start = int(case.get("body_start_token", -1))
            end = int(case.get("body_end_token", -1))
            switch_id = str(case.get("switch_id", ""))
            model = self._switch_model_by_guard_id.get(switch_id, {})
            if start <= token_index <= end and model.get("model_complete"):
                modeled_switch_guards.add(switch_id)
                span = max(0, end - start)
                matches.append((span, {
                    "guard_id": switch_id,
                    "case_id": case.get("case_id", ""),
                    "control_type": "SWITCH",
                    "branch": case.get("branch", "CASE"),
                    "predicate": case.get("predicate", ""),
                    "condition": case.get("condition", ""),
                    "confidence": Confidence.HIGH.value,
                }))
        for guard in self._guard_regions_by_function.get(function_id, []):
            raw = guard.get("raw", {})
            control_type = str(raw.get("control_type", ""))
            if control_type == "SWITCH" and str(guard.get("entity_id", "")) in modeled_switch_guards:
                continue
            condition = str(guard.get("expression", ""))
            condition_start = raw.get("condition_start_token")
            condition_end = raw.get("condition_end_token")
            then_start, then_end = raw.get("then_start_token"), raw.get("then_end_token")
            else_start, else_end = raw.get("else_start_token"), raw.get("else_end_token")

            # A call/access inside a compound condition may depend on C
            # short-circuit evaluation.  Stage B.1 records the uncertainty and
            # leaves the bundle ineligible for certification.
            if (
                condition_start is not None and condition_end is not None
                and int(condition_start) <= token_index <= int(condition_end)
                and ("&&" in condition or "||" in condition)
            ):
                span = int(condition_end) - int(condition_start)
                matches.append((span, {
                    "guard_id": guard["entity_id"],
                    "control_type": control_type,
                    "branch": "SHORT_CIRCUIT_UNKNOWN",
                    "predicate": "",
                    "condition": condition,
                    "confidence": Confidence.LOW.value,
                }))
                continue

            branch = ""
            predicate = ""
            confidence = Confidence.HIGH.value
            if then_start is not None and then_end is not None and int(then_start) <= token_index <= int(then_end):
                if control_type == "SWITCH":
                    branch = "SWITCH_BODY"
                    confidence = Confidence.LOW.value
                else:
                    branch = "THEN"
                    predicate = condition
            elif else_start is not None and else_end is not None and int(else_start) <= token_index <= int(else_end):
                branch = "ELSE"
                predicate = negate_predicate(condition)
            if not branch:
                continue
            span = max(
                int(then_end or 0) - int(then_start or 0),
                int(else_end or 0) - int(else_start or 0),
            )
            matches.append((span, {
                "guard_id": guard["entity_id"],
                "control_type": control_type,
                "branch": branch,
                "predicate": predicate,
                "condition": condition,
                "confidence": confidence,
            }))
        # Outer-to-inner order gives later stages a deterministic path prefix.
        matches.sort(key=lambda item: (-item[0], item[1]["guard_id"]))
        context = [item[1] for item in matches]
        self._control_context_cache[key] = context
        return [dict(item) for item in context]

    # ------------------------------------------------------------------
    # Derived typed guard facts and loop bounds
    # ------------------------------------------------------------------

    def _derive_guard_facts(self) -> None:
        """Derive only logically sound branch facts from guards.

        For ``a && b`` the THEN branch entails both atoms, while the ELSE branch
        entails only ``!(a && b)``.  For disjunctions neither THEN atom is
        individually entailed, so both branches retain the whole predicate.
        This avoids the classic unsound transformation of an ELSE branch into
        ``!a && !b``.
        """
        for guard in [fact for fact in self.facts if fact.get("fact_type") == "GUARD"]:
            expression = str(guard.get("expression", "")).strip()
            if not expression:
                continue
            if _contains_top_level_boolean_operator(expression, "||"):
                self._add_whole_guard_fact(guard, branch="THEN", predicate=expression)
                self._add_whole_guard_fact(guard, branch="ELSE", predicate=negate_predicate(expression))
                continue

            atoms = split_boolean_conjunction(expression)
            compound_conjunction = len(atoms) > 1
            for atom in atoms:
                relation = parse_relation(atom)
                if relation:
                    left, operator, right = relation
                    target, value = left, right
                    if is_null_literal(left):
                        target, value = right, left
                    fact_type, type_category, type_info = self._relation_fact_type(
                        target, value, str(guard.get("function_id", ""))
                    )
                    self._add_derived_guard_fact(
                        guard, fact_type=fact_type, type_category=type_category,
                        target=target, operator=operator, value=value, branch="THEN",
                        type_info=type_info,
                    )
                    if not compound_conjunction:
                        self._add_derived_guard_fact(
                            guard, fact_type=fact_type, type_category=type_category,
                            target=target, operator=_COMPARISON_NEGATION.get(operator, f"NOT({operator})"),
                            value=value, branch="ELSE", type_info=type_info,
                        )
                    continue

                stripped = atom.strip()
                negated = stripped.startswith("!")
                candidate = stripped[1:].strip() if negated else stripped
                if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*)*", candidate):
                    # Preserve an atomic but non-classifiable condition as a
                    # whole Boolean fact instead of inventing a type.
                    self._add_whole_guard_fact(guard, branch="THEN", predicate=atom)
                    if not compound_conjunction:
                        self._add_whole_guard_fact(guard, branch="ELSE", predicate=negate_predicate(atom))
                    continue
                type_info = self.type_environment.describe(candidate, str(guard.get("function_id", "")))
                category = type_info.get("category", "UNKNOWN")
                if category in {"POINTER", "ARRAY", "FUNCTION_POINTER"}:
                    fact_type, type_category = "POINTER_NULLNESS", category
                elif category in {"INTEGER", "ENUM", "BOOLEAN"}:
                    fact_type, type_category = "INTEGER_RANGE", category
                else:
                    fact_type, type_category = "BOOLEAN_GUARD", category
                then_operator = "==" if negated else "!="
                self._add_derived_guard_fact(
                    guard, fact_type=fact_type, type_category=type_category,
                    target=candidate, operator=then_operator, value="0",
                    branch="THEN", type_info=type_info,
                )
                if not compound_conjunction:
                    self._add_derived_guard_fact(
                        guard, fact_type=fact_type, type_category=type_category,
                        target=candidate, operator="!=" if negated else "==", value="0",
                        branch="ELSE", type_info=type_info,
                    )

            if compound_conjunction:
                self._add_whole_guard_fact(
                    guard, branch="ELSE", predicate=negate_predicate(expression)
                )

    def _add_whole_guard_fact(
        self, guard: Mapping[str, Any], *, branch: str, predicate: str
    ) -> None:
        predicate = predicate.strip()
        if not predicate:
            return
        entity_id = stable_id("fact", guard["entity_id"], "BOOLEAN_GUARD", predicate, branch)
        context = [{
            "guard_id": guard["entity_id"],
            "control_type": guard.get("raw", {}).get("control_type", ""),
            "branch": branch,
            "predicate": predicate,
            "condition": guard.get("expression", ""),
            "confidence": Confidence.MEDIUM.value,
        }]
        self._add_fact(EvidenceFact(
            entity_id=entity_id, kind="EVIDENCE", function_id=guard["function_id"],
            function=guard["function"], line=guard.get("line"), end_line=guard.get("end_line"),
            original_line=guard.get("original_line"), original_end_line=guard.get("original_end_line"),
            source_anchor=guard.get("source_anchor", ""), original_anchor=guard.get("original_anchor", ""),
            normalized_text=predicate, origin="DERIVED_FROM_GUARD",
            confidence=Confidence.MEDIUM.value, fact_type="BOOLEAN_GUARD",
            expression=predicate, target=predicate, type_category="BOOLEAN",
            guard_ids=[guard["entity_id"]], branch=branch,
            control_context=context, provenance=[guard["entity_id"]],
            raw={"derivation": "WHOLE_PREDICATE"}, eligible_for_certification=True,
        ).to_dict())

    def _relation_fact_type(self, target: str, value: str, function_id: str) -> Tuple[str, str, Dict[str, Any]]:
        target_info = self.type_environment.describe(target, function_id)
        if is_null_literal(value):
            category = target_info.get("category", "UNKNOWN")
            if category in {"POINTER", "ARRAY", "FUNCTION_POINTER"}:
                return "POINTER_NULLNESS", category, target_info
            if category in {"INTEGER", "ENUM", "BOOLEAN"}:
                return "INTEGER_RANGE", category, target_info
            return "ZERO_COMPARISON", category, target_info
        category = target_info.get("category", "UNKNOWN")
        if category in {"INTEGER", "ENUM", "BOOLEAN", "FLOAT"} or _looks_numeric(value):
            return "INTEGER_RANGE", category, target_info
        return "RELATIONAL_GUARD", category, target_info

    def _add_derived_guard_fact(
        self, guard: Mapping[str, Any], *, fact_type: str, type_category: str,
        target: str, operator: str, value: str, branch: str,
        type_info: Mapping[str, Any],
    ) -> None:
        entity_id = stable_id("fact", guard["entity_id"], fact_type, target, operator, value, branch)
        predicate = f"{target}{operator}{value}"
        control_context = [{
            "guard_id": guard["entity_id"],
            "control_type": guard.get("raw", {}).get("control_type", ""),
            "branch": branch,
            "predicate": predicate,
            "condition": guard.get("expression", ""),
            "confidence": Confidence.MEDIUM.value,
        }]
        fact = EvidenceFact(
            entity_id=entity_id, kind="EVIDENCE", function_id=guard["function_id"],
            function=guard["function"], line=guard.get("line"), end_line=guard.get("end_line"),
            original_line=guard.get("original_line"), original_end_line=guard.get("original_end_line"),
            source_anchor=guard.get("source_anchor", ""), original_anchor=guard.get("original_anchor", ""),
            normalized_text=predicate, origin="DERIVED_FROM_GUARD",
            confidence=Confidence.MEDIUM.value, fact_type=fact_type,
            expression=predicate, target=target, value=value, operator=operator,
            type_category=type_category, guard_ids=[guard["entity_id"]], branch=branch,
            control_context=control_context, provenance=[guard["entity_id"]],
            raw={"type_info": dict(type_info)},
            eligible_for_certification=fact_type != "ZERO_COMPARISON",
        ).to_dict()
        self._add_fact(fact)

    def _derive_loop_bound_facts(self) -> None:
        for loop in self.indexer.loops:
            if not loop.get("condition"):
                continue
            dimensions = list(loop.get("progress_dimensions", []))
            if not dimensions:
                dimensions = [{
                    "variable": "", "bound_expression": "", "guard_relation": "",
                    "step_expression": "", "guard_path": [], "confidence": "MEDIUM",
                }]
            for dimension_ordinal, dimension in enumerate(dimensions, start=1):
                entity_id = stable_id(
                    "fact", loop["entity_id"], "LOOP_BOUND", dimension_ordinal,
                    dimension.get("variable", ""), dimension.get("guard_path", []),
                )
                fact = EvidenceFact(
                    entity_id=entity_id, kind="EVIDENCE", function_id=loop["function_id"],
                    function=loop["function"], line=loop.get("line"), end_line=loop.get("end_line"),
                    original_line=loop.get("original_line"), original_end_line=loop.get("original_end_line"),
                    source_anchor=loop.get("source_anchor", ""), original_anchor=loop.get("original_anchor", ""),
                    normalized_text=str(dimension.get("guard_expression") or loop.get("condition", "")),
                    origin="DERIVED_FROM_LOOP",
                    confidence=str(dimension.get("confidence", Confidence.MEDIUM.value)),
                    fact_type="LOOP_BOUND", expression=str(dimension.get("guard_expression") or loop.get("condition", "")),
                    target=str(dimension.get("variable", "")), value=str(dimension.get("bound_expression", "")),
                    operator=str(dimension.get("guard_relation", "")), type_category="INTEGER_RANGE",
                    provenance=[loop["entity_id"]],
                    raw={
                        "initializer": loop.get("initializer", ""), "step": loop.get("step", ""),
                        "step_expression": dimension.get("step_expression", ""),
                        "progress_dimension": dict(dimension),
                        "progress_dimension_ordinal": dimension_ordinal,
                        "condition_ast": loop.get("condition_ast", {}),
                    },
                ).to_dict()
                self._add_fact(fact)

    # ------------------------------------------------------------------
    # Function and interprocedural effects
    # ------------------------------------------------------------------

    def _build_function_summaries(self) -> None:
        loops_by_function: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
        calls_by_function: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
        for loop in self.indexer.loops:
            loops_by_function[loop["function_id"]].append(loop)
        for call in self.indexer.calls:
            calls_by_function[call["function_id"]].append(call)
        contracts_by_function: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
        for annotation in self.annotations:
            if annotation.get("function_id"):
                contracts_by_function[str(annotation["function_id"])].append(annotation)

        for function in self.indexer.functions:
            fid = str(function["entity_id"])
            facts = self._facts_by_function.get(fid, [])

            # Recover local aggregate/array roots from source facts as well as
            # declaration parsing.  Compound initializers and implementation-
            # defined declaration syntax can be accepted by Frama-C while a
            # lightweight declaration parser misses the symbol.  A plain
            # VARIABLE access already establishes local storage (globals and
            # parameters were classified earlier), so non-dereferenced fields
            # and indices rooted at that symbol are local too.  Dereferences
            # through local pointers remain conservatively UNKNOWN_MEMORY.
            inferred_local_roots: Set[str] = set(self.type_environment.local_names(fid))
            for fact in facts:
                region = fact.get("memory_region", {})
                if (
                    fact.get("fact_type") in {"WRITE", "UPDATE"}
                    and region.get("kind") == "VARIABLE"
                    and region.get("effect_scope") == "LOCAL"
                    and region.get("base")
                ):
                    inferred_local_roots.add(str(region.get("base")))
            for fact in facts:
                region = fact.get("memory_region", {})
                base = str(region.get("base", ""))
                if not base or base not in inferred_local_roots:
                    continue
                if bool(region.get("pointer_dereference")) or region.get("kind") == "DEREFERENCE":
                    continue
                region["base_scope"] = "LOCAL"
                region["effect_scope"] = "LOCAL"

            reads = sorted({fact.get("target", "") for fact in facts if fact["fact_type"] == "READ" and fact.get("target")})
            writes = sorted({fact.get("target", "") for fact in facts if fact["fact_type"] in {"WRITE", "UPDATE"} and fact.get("target")})
            effect_read_facts = [
                fact for fact in facts
                if fact["fact_type"] == "READ" and fact.get("target")
                and fact.get("memory_region", {}).get("effect_scope") != "LOCAL"
            ]
            effect_write_facts = [
                fact for fact in facts
                if fact["fact_type"] in {"WRITE", "UPDATE"} and fact.get("target")
                and fact.get("memory_region", {}).get("effect_scope") != "LOCAL"
            ]
            effect_reads = sorted({fact["target"] for fact in effect_read_facts})
            effect_writes = sorted({fact["target"] for fact in effect_write_facts})
            abstract_reads = sorted({
                self._abstract_effect_expression(fact, loops_by_function[fid])
                for fact in effect_read_facts
                if self._abstract_effect_expression(fact, loops_by_function[fid])
            })
            abstract_writes = sorted({
                self._abstract_effect_expression(fact, loops_by_function[fid])
                for fact in effect_write_facts
                if self._abstract_effect_expression(fact, loops_by_function[fid])
            })
            local_writes = sorted(set(writes) - set(effect_writes))
            return_facts = [fact for fact in facts if fact["fact_type"] == "RETURN"]
            returns = [str(fact.get("expression", "")) for fact in return_facts]
            return_cases: List[Dict[str, Any]] = []
            for fact in return_facts:
                context = [dict(item) for item in fact.get("control_context", [])]
                predicate = " && ".join(
                    f"({item.get('predicate', '')})" for item in context if item.get("predicate")
                ) or "1"
                return_cases.append({
                    "return_fact_id": fact.get("entity_id", ""),
                    "expression": str(fact.get("expression", "")),
                    "path_predicate": predicate,
                    "control_context": context,
                    "original_line": fact.get("original_line"),
                    "confidence": (
                        Confidence.HIGH.value
                        if all(str(item.get("confidence", "")).upper() != Confidence.LOW.value for item in context)
                        else Confidence.LOW.value
                    ),
                })
            local_control_complete, control_issues = self._local_control_model(function)
            roles: List[str] = []
            if loops_by_function[fid]:
                roles.append("loop_processor")
            if any("[" in expression for expression in reads + writes):
                roles.append("array_processor")
            if any("->" in expression or "." in expression for expression in effect_writes):
                roles.append("struct_updater")
            if not writes:
                roles.append("syntactic_pure_candidate")
            summary = {
                "summary_id": stable_id("fsum", fid),
                "function_id": fid,
                "function": function["name"],
                "roles": roles,
                "parameters": function.get("parameters", []),
                "read_expressions": reads,
                "write_expressions": writes,
                "effect_read_expressions": effect_reads,
                "effect_write_expressions": effect_writes,
                "abstract_effect_read_expressions": abstract_reads,
                "abstract_effect_write_expressions": abstract_writes,
                "local_write_expressions": local_writes,
                "local_symbols": sorted(inferred_local_roots),
                "return_expressions": returns,
                "return_cases": return_cases,
                "return_relation_available": bool(return_cases),
                "loop_ids": [loop["entity_id"] for loop in loops_by_function[fid]],
                "call_ids": [call["entity_id"] for call in calls_by_function[fid]],
                "contract_annotation_ids": [item["annotation_id"] for item in contracts_by_function[fid]],
                "direct_internal_callees": sorted({
                    call.get("callee", "") for call in calls_by_function[fid]
                    if call.get("call_kind") == "DIRECT_INTERNAL"
                }),
                "external_or_indirect_calls": sorted({
                    call.get("callee_expression", "") for call in calls_by_function[fid]
                    if call.get("call_kind") != "DIRECT_INTERNAL"
                    and not self._is_assertion_guard_call(call)
                }),
                "assertion_guard_call_ids": sorted({
                    str(call.get("entity_id", "")) for call in calls_by_function[fid]
                    if self._is_assertion_guard_call(call) and call.get("entity_id")
                }),
                "recursive": bool(function.get("recursive")),
                "local_control_model_complete": local_control_complete,
                "transitive_control_model_complete": local_control_complete,
                "control_model_issues": control_issues,
                "summary_confidence": Confidence.MEDIUM.value,
                "provenance": "SOURCE_TOKEN_EVIDENCE",
            }
            self.function_summaries.append(summary)
        self._summary_by_function_id = {summary["function_id"]: summary for summary in self.function_summaries}

    @staticmethod
    def _control_item_signature(item: Mapping[str, Any]) -> Tuple[str, str, str, str]:
        """Return the branch identity used by exit-path compatibility checks.

        ``guard_id`` is the stable structural identity.  Switch cases share one
        switch guard, so ``case_id``/predicate are also retained.  The helper is
        intentionally syntactic: it never tries to prove two different guards
        equivalent.
        """
        return (
            str(item.get("guard_id", "")),
            str(item.get("branch", "")),
            str(item.get("case_id", "")),
            str(item.get("predicate", "")),
        )

    @classmethod
    def _contexts_conflict(
        cls, left: Sequence[Mapping[str, Any]], right: Sequence[Mapping[str, Any]],
    ) -> bool:
        """Whether two structural path prefixes are mutually exclusive.

        A conflict is reported only when both contexts mention the *same* guard
        identity but select different branches/cases/predicates.  Missing guards
        mean "possibly executable" rather than "impossible", which is the
        conservative choice for final-write reasoning.
        """
        left_by_guard = {
            str(item.get("guard_id", "")): cls._control_item_signature(item)
            for item in left if str(item.get("guard_id", ""))
        }
        for item in right:
            gid = str(item.get("guard_id", ""))
            if gid and gid in left_by_guard and left_by_guard[gid] != cls._control_item_signature(item):
                return True
        return False

    @classmethod
    def _context_guaranteed_on_exit(
        cls, write_context: Sequence[Mapping[str, Any]], exit_context: Sequence[Mapping[str, Any]],
    ) -> bool:
        """Whether every structural condition of a write is fixed by the exit.

        This deliberately rejects a write inside a loop/conditional when the
        later return is outside that construct: such a write is *possible* but
        not guaranteed to have executed on every path reaching the return.
        """
        exit_signatures = {
            cls._control_item_signature(item)
            for item in exit_context if str(item.get("guard_id", ""))
        }
        return all(
            cls._control_item_signature(item) in exit_signatures
            for item in write_context if str(item.get("guard_id", ""))
        )

    @staticmethod
    def _high_confidence_context(context: Sequence[Mapping[str, Any]]) -> bool:
        return all(
            str(item.get("confidence", "")).upper() not in {Confidence.LOW.value, Confidence.UNKNOWN.value}
            for item in context
        )

    @staticmethod
    def _caller_visible_exact_write(fact: Mapping[str, Any]) -> bool:
        """Recognize a direct caller-visible assignment suitable for a summary.

        Unknown-memory effects are intentionally excluded: Stage B has no alias
        proof authority.  Compound updates are also excluded because their final
        value requires an old-state expression rather than the recorded RHS.
        """
        region = fact.get("memory_region", {}) if isinstance(fact.get("memory_region", {}), Mapping) else {}
        return (
            str(fact.get("fact_type", "")) == "WRITE"
            and str(fact.get("operator", "")) == "="
            and bool(str(fact.get("target", "")).strip())
            and bool(str(fact.get("value", "")).strip())
            and str(region.get("effect_scope", "")) in {"PARAMETER_MEMORY", "GLOBAL_MEMORY"}
        )

    def _build_observable_exit_summaries(self) -> None:
        """Build deterministic caller-visible summaries for explicit returns.

        The summary is intentionally narrower than symbolic execution.  For each
        source ``return`` it records the structural path predicate, exact return
        expression, and an exact final write only when the lexically latest
        *possibly executable* mutation of that same syntactic target is a
        guaranteed direct assignment on the return path.  This rule prevents a
        pre-branch/pre-loop write from being misreported as final when a later
        conditional/loop mutation may execute.

        These records are evidence, not contracts.  Downstream synthesis still
        has to pass Frama-C/WP before any derived ACSL becomes trusted.
        """
        summaries: List[Dict[str, Any]] = []
        by_function: Dict[str, List[str]] = defaultdict(list)

        for function in self.indexer.functions:
            fid = str(function.get("entity_id", ""))
            facts = list(self._facts_by_function.get(fid, []))
            return_facts = [fact for fact in facts if str(fact.get("fact_type", "")) == "RETURN"]
            mutations: List[Mapping[str, Any]] = []
            for fact in facts:
                region = fact.get("memory_region", {}) if isinstance(fact.get("memory_region", {}), Mapping) else {}
                if (
                    str(fact.get("fact_type", "")) in {"WRITE", "UPDATE"}
                    and str(fact.get("target", "")).strip()
                    and str(region.get("effect_scope", "")) in {"PARAMETER_MEMORY", "GLOBAL_MEMORY"}
                ):
                    mutations.append(fact)
            local_complete, local_issues = self._local_control_model(function)

            for ret in sorted(
                return_facts,
                key=lambda item: int((item.get("raw", {}) or {}).get("token_index", -1)),
            ):
                raw = ret.get("raw", {}) if isinstance(ret.get("raw", {}), Mapping) else {}
                return_token = int(raw.get("token_index", -1))
                exit_context = [dict(x) for x in ret.get("control_context", []) if isinstance(x, Mapping)]
                path_predicates = [
                    str(item.get("predicate", "")).strip()
                    for item in exit_context if str(item.get("predicate", "")).strip()
                ]
                issues: List[str] = list(local_issues)
                if not self._high_confidence_context(exit_context):
                    issues.append("LOW_CONFIDENCE_EXIT_CONTROL_CONTEXT")

                possible_by_target: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
                for mutation in mutations:
                    mraw = mutation.get("raw", {}) if isinstance(mutation.get("raw", {}), Mapping) else {}
                    token_index = int(mraw.get("token_index", -1))
                    if token_index < 0 or return_token < 0 or token_index >= return_token:
                        continue
                    mctx = [dict(x) for x in mutation.get("control_context", []) if isinstance(x, Mapping)]
                    if self._contexts_conflict(mctx, exit_context):
                        continue
                    possible_by_target[str(mutation.get("target", ""))].append(mutation)

                observable_writes: List[Dict[str, Any]] = []
                unresolved_targets: List[str] = []
                for target, target_mutations in sorted(possible_by_target.items()):
                    latest = max(
                        target_mutations,
                        key=lambda item: int(((item.get("raw", {}) or {}).get("token_index", -1))),
                    )
                    lctx = [dict(x) for x in latest.get("control_context", []) if isinstance(x, Mapping)]
                    if not self._context_guaranteed_on_exit(lctx, exit_context):
                        unresolved_targets.append(target)
                        continue
                    if not self._high_confidence_context(lctx) or not self._caller_visible_exact_write(latest):
                        unresolved_targets.append(target)
                        continue
                    region = dict(latest.get("memory_region", {}) or {})
                    observable_writes.append({
                        "write_fact_id": str(latest.get("entity_id", "")),
                        "target": target,
                        "value": str(latest.get("value", "")),
                        "operator": "=",
                        "relation_kind": "EXACT_FINAL_WRITE",
                        "memory_region": region,
                        "effect_scope": str(region.get("effect_scope", "")),
                        "control_context": lctx,
                        "original_line": latest.get("original_line"),
                        "confidence": str(latest.get("confidence", Confidence.HIGH.value)),
                    })

                path_model_complete = bool(local_complete and self._high_confidence_context(exit_context))
                write_summary_complete = not unresolved_targets
                complete = bool(path_model_complete and write_summary_complete)
                summary_id = stable_id("exitobs", fid, str(ret.get("entity_id", "")))
                record = {
                    "exit_summary_id": summary_id,
                    "function_id": fid,
                    "function": str(function.get("name", "")),
                    "return_fact_id": str(ret.get("entity_id", "")),
                    "return_expression": str(ret.get("expression", "")),
                    "return_relation_kind": "EXACT_RETURN_EXPRESSION",
                    "path_predicate": " && ".join(f"({x})" for x in path_predicates) or "1",
                    "path_predicates": path_predicates,
                    "control_context": exit_context,
                    "observable_writes": observable_writes,
                    "observable_targets": sorted(str(x.get("target", "")) for x in observable_writes),
                    "unresolved_possible_write_targets": sorted(set(unresolved_targets)),
                    "original_line": ret.get("original_line"),
                    "confidence": Confidence.HIGH.value if complete else Confidence.LOW.value,
                    "path_model_complete": path_model_complete,
                    "write_summary_complete": write_summary_complete,
                    "complete": complete,
                    "issues": sorted(set(str(x) for x in issues if str(x))),
                    "source_channel": "EXIT_PATH_OBSERVABLE_SUMMARY",
                    "caller_visible_only": True,
                    "proof_authority": False,
                }
                summaries.append(record)
                by_function[fid].append(summary_id)

        self.observable_exit_summaries = summaries
        for summary in self.function_summaries:
            ids = sorted(by_function.get(str(summary.get("function_id", "")), []))
            summary["observable_exit_summary_ids"] = ids
            summary["observable_exit_count"] = len(ids)
        self._summary_by_function_id = {summary["function_id"]: summary for summary in self.function_summaries}

    def _local_control_model(self, function: Mapping[str, Any]) -> Tuple[bool, List[str]]:
        """Assess path-control support for one function without benchmark rules.

        A plain ``goto`` is not automatically an unsupported control feature.
        Stage B can soundly normalize the common acyclic cleanup/error-exit
        pattern when every transfer is a direct *forward* jump to a unique label
        at the function's outer compound-statement depth.  Backward jumps,
        computed gotos, missing/duplicate labels and jumps into nested control
        regions remain fail-closed.
        """
        fid = str(function.get("entity_id", ""))
        name = str(function.get("name", ""))
        start = int(function.get("original_line") or 0)
        end = int(function.get("original_end_line") or start)
        issues: List[str] = []
        features = getattr(self.indexer, "features", {})

        has_local_goto = False
        for entry in features.get("GOTO", []):
            entry_function = str(entry.get("function", ""))
            line = int(entry.get("original_line") or entry.get("line") or 0)
            if (entry_function and entry_function == name) or (start <= line <= end):
                has_local_goto = True
                break
        if has_local_goto:
            goto_complete, goto_issues = self._forward_local_goto_model(function)
            if not goto_complete:
                issues.extend(goto_issues or ["GOTO_UNMODELED"])

        for entry in features.get("NONLOCAL_JUMP", []):
            entry_function = str(entry.get("function", ""))
            line = int(entry.get("original_line") or entry.get("line") or 0)
            if (entry_function and entry_function == name) or (start <= line <= end):
                issues.append("NONLOCAL_JUMP")
                break
        switches = [item for item in self.switch_models if item.get("function_id") == fid]
        if switches and not all(bool(item.get("model_complete")) for item in switches):
            issues.extend(
                f"SWITCH:{issue}"
                for model in switches if not model.get("model_complete")
                for issue in model.get("issues", ["INCOMPLETE"])
            )
        # A raw switch feature must be represented by an exact model.
        raw_switches = [
            entry for entry in features.get("SWITCH", [])
            if start <= int(entry.get("original_line") or entry.get("line") or 0) <= end
        ]
        if len(raw_switches) != len(switches):
            issues.append("SWITCH_MODEL_COUNT_MISMATCH")
        return not issues, sorted(set(issues))


    def _forward_local_goto_model(self, function: Mapping[str, Any]) -> Tuple[bool, List[str]]:
        """Recognize an acyclic outer-label goto subgraph.

        The accepted subset is deliberately structural and conservative:

        * every ``goto`` has an identifier target (no computed goto);
        * each referenced label is defined exactly once in the function;
        * every edge is forward in token/source order, hence the goto subgraph is
          acyclic without requiring a whole-program CFG;
        * each target label is at the outer depth of the function body and is not
          nested in an if/loop/switch control context.

        This covers cleanup/epilogue and error-exit idioms while preserving
        fail-closed behavior for loop-forming or scope-entering gotos.
        """
        raw = function.get("raw", {})
        body_open = int(raw.get("body_open_token", -1))
        body_close = int(raw.get("body_close_token", -1))
        if body_open < 0 or body_close <= body_open:
            return False, ["GOTO_FUNCTION_BOUNDS_UNAVAILABLE"]

        goto_records: List[Tuple[int, str]] = []
        issues: List[str] = []
        cursor = body_open + 1
        while cursor < body_close:
            if self.tokens[cursor].value != "goto":
                cursor += 1
                continue
            if cursor + 1 >= body_close or self.tokens[cursor + 1].kind != "IDENT":
                issues.append("COMPUTED_OR_MALFORMED_GOTO")
                cursor += 1
                continue
            target = self.tokens[cursor + 1].value
            goto_records.append((cursor, target))
            cursor += 2

        if not goto_records:
            return True, []

        target_names = {target for _, target in goto_records}
        labels: Dict[str, List[int]] = {name: [] for name in target_names}
        for index in range(body_open + 1, body_close - 1):
            token = self.tokens[index]
            if token.kind == "IDENT" and token.value in target_names and self.tokens[index + 1].value == ":":
                labels[token.value].append(index)

        for target, positions in sorted(labels.items()):
            if not positions:
                issues.append(f"GOTO_TARGET_MISSING:{target}")
            elif len(positions) > 1:
                issues.append(f"GOTO_TARGET_AMBIGUOUS:{target}")

        if issues:
            return False, sorted(set(issues))

        # Compute compound-statement depth relative to the function body.  A
        # target at depth zero is an outer-scope label such as ``out:`` or
        # ``cleanup:``; entering a nested block remains unsupported.
        brace_depth_before: Dict[int, int] = {}
        depth = 0
        for index in range(body_open + 1, body_close):
            brace_depth_before[index] = depth
            value = self.tokens[index].value
            if value == "{":
                depth += 1
            elif value == "}" and depth:
                depth -= 1

        fid = str(function.get("entity_id", ""))
        for goto_index, target in goto_records:
            target_index = labels[target][0]
            if target_index <= goto_index:
                issues.append(f"BACKWARD_OR_SELF_GOTO:{target}")
                continue
            if brace_depth_before.get(target_index, 0) != 0:
                issues.append(f"GOTO_TARGET_NESTED_BLOCK:{target}")
                continue
            target_context = self._control_context(fid, target_index)
            if target_context:
                issues.append(f"GOTO_TARGET_NESTED_CONTROL:{target}")

        return not issues, sorted(set(issues))

    def _abstract_effect_expression(self, fact: Mapping[str, Any], loops: Sequence[Mapping[str, Any]]) -> str:
        expression = str(fact.get("target", ""))
        region = fact.get("memory_region", {})
        indices = list(region.get("indices", []))
        if not indices:
            return expression
        result = expression
        for index_expression in indices:
            matching = [loop for loop in loops if loop.get("induction_variable") == index_expression]
            if not matching:
                continue
            loop = matching[0]
            range_value = self._proven_loop_index_range(loop)
            if range_value is None:
                continue
            lower, upper = range_value
            result = _replace_first_index(result, index_expression, f"{lower}..{upper}")
        return result

    def _proven_loop_index_range(self, loop: Mapping[str, Any]) -> Optional[Tuple[str, str]]:
        variable = str(loop.get("induction_variable", ""))
        relation = str(loop.get("relation", ""))
        bound = str(loop.get("bound_expression", ""))
        if not variable or not bound or relation not in {"<", "<="}:
            return None
        initializer = str(loop.get("initializer", ""))
        lower = None
        match = re.search(r"\b" + re.escape(variable) + r"\s*=\s*([^,;]+)", initializer)
        if match:
            lower = match.group(1).strip()
        if lower is None:
            loop_line = int(loop.get("original_line") or 0)
            preceding = [
                fact for fact in self._facts_by_function.get(str(loop.get("function_id", "")), [])
                if fact.get("fact_type") == "WRITE"
                and fact.get("target") == variable
                and fact.get("operator") == "="
                and int(fact.get("original_line") or 0) <= loop_line
                and not fact.get("control_context")
            ]
            if preceding:
                nearest = max(preceding, key=lambda item: int(item.get("original_line") or 0))
                lower = str(nearest.get("value", "")) or None
        if lower is None:
            return None
        loop_start = int(loop.get("original_line") or 0)
        loop_end = int(loop.get("original_end_line") or loop_start)
        updates = [
            fact for fact in self._facts_by_function.get(str(loop.get("function_id", "")), [])
            if fact.get("fact_type") == "UPDATE"
            and fact.get("target") == variable
            and loop_start <= int(fact.get("original_line") or 0) <= loop_end
            and fact.get("operator") == "++"
        ]
        step = str(loop.get("step_expression", ""))
        positive_step = bool(updates) or bool(re.search(r"(?:\+\+|\+=\s*[1-9])", step))
        if not positive_step:
            return None
        upper = f"{bound}-1" if relation == "<" else bound
        return lower, upper

    @staticmethod
    def _is_abrupt_termination_call(call: Mapping[str, Any]) -> bool:
        """Recognize standard-C calls that cannot return to the caller.

        This is deliberately restricted to standard abrupt-termination
        primitives and only applies when the call did not resolve to a source
        function.  A user-defined function with the same spelling therefore
        keeps its ordinary internal semantics, while genuinely unknown external
        functions remain fail-closed.
        """
        if call.get("resolved_function_id"):
            return False
        callee = str(call.get("callee", "") or call.get("callee_expression", ""))
        return (
            callee in _ABRUPT_TERMINATION_ARITY
            and str(call.get("call_kind", "")) in {"DIRECT_EXTERNAL", "DIRECT_DECLARED_EXTERNAL", "DIRECT"}
        )

    @staticmethod
    def _is_assertion_guard_call(call: Mapping[str, Any]) -> bool:
        role = str(call.get("macro_semantic_role", ""))
        callee = str(call.get("callee", "") or call.get("callee_expression", ""))
        return (
            role == "ASSERTION_GUARD"
            or str(call.get("call_kind", "")) == "MACRO_ASSERTION_GUARD"
            or callee in {
                "assert", "__FC_assert", "__VERIFIER_assert",
                "__CPROVER_assert", "__assert_fail", "__assert_rtn",
            }
        )

    def _propagate_interprocedural_summaries(self) -> None:
        calls_by_function: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
        for call in self.indexer.calls:
            calls_by_function[str(call["function_id"])].append(call)
        for summary in self.function_summaries:
            summary["transitive_read_expressions"] = list(summary["abstract_effect_read_expressions"])
            summary["transitive_write_expressions"] = list(summary["abstract_effect_write_expressions"])
            summary["unknown_call_effect"] = any(
                call.get("call_kind") != "DIRECT_INTERNAL"
                and not self._is_assertion_guard_call(call)
                and not self._is_abrupt_termination_call(call)
                for call in calls_by_function.get(summary["function_id"], [])
            )
            summary["transitive_control_model_complete"] = bool(summary.get("local_control_model_complete"))
            summary["transitive_control_model_issues"] = list(summary.get("control_model_issues", []))
            summary["interprocedural_iterations"] = 0

        limit = min(self.max_interprocedural_iterations, max(1, len(self.function_summaries) * 4))
        for iteration in range(limit):
            changed = False
            for summary in self.function_summaries:
                reads = set(summary["abstract_effect_read_expressions"])
                writes = set(summary["abstract_effect_write_expressions"])
                unknown = any(
                    call.get("call_kind") != "DIRECT_INTERNAL"
                    and not self._is_assertion_guard_call(call)
                    and not self._is_abrupt_termination_call(call)
                    for call in calls_by_function.get(summary["function_id"], [])
                )
                control_complete = bool(summary.get("local_control_model_complete"))
                control_issues = set(summary.get("control_model_issues", []))
                for call in calls_by_function.get(summary["function_id"], []):
                    callee = self._summary_by_function_id.get(call.get("resolved_function_id", ""))
                    if callee is None:
                        if self._is_assertion_guard_call(call):
                            # A definition-backed assertion wrapper is a path
                            # guard, not an unknown memory-producing callee.
                            # Its arguments are already represented by source
                            # READ facts in the caller.
                            continue
                        if self._is_abrupt_termination_call(call):
                            # Standard exit/abort-style primitives end the
                            # current execution and therefore introduce no
                            # unknown normal-return successor.  Their argument
                            # dependencies remain present as source READ facts
                            # and as explicit abrupt-termination call effects.
                            continue
                        unknown = True
                        control_complete = False
                        control_issues.add(f"UNRESOLVED_CALL:{call.get('callee_expression', '')}")
                        continue
                    instantiated = self._instantiate_summary_at_call(call, callee)
                    reads.update(instantiated["read_expressions"])
                    writes.update(instantiated["write_expressions"])
                    unknown = unknown or bool(callee.get("unknown_call_effect"))
                    if not bool(callee.get("transitive_control_model_complete")):
                        control_complete = False
                        control_issues.add(f"CALLEE_CONTROL:{callee.get('function', '')}")
                        control_issues.update(
                            f"{callee.get('function', '')}:{item}"
                            for item in callee.get("transitive_control_model_issues", [])
                        )
                new_reads, new_writes = sorted(reads), sorted(writes)
                new_issues = sorted(control_issues)
                if (
                    new_reads != summary["transitive_read_expressions"]
                    or new_writes != summary["transitive_write_expressions"]
                    or unknown != summary["unknown_call_effect"]
                    or control_complete != summary.get("transitive_control_model_complete")
                    or new_issues != summary.get("transitive_control_model_issues", [])
                ):
                    summary["transitive_read_expressions"] = new_reads
                    summary["transitive_write_expressions"] = new_writes
                    summary["unknown_call_effect"] = unknown
                    summary["transitive_control_model_complete"] = control_complete
                    summary["transitive_control_model_issues"] = new_issues
                    summary["interprocedural_iterations"] = iteration + 1
                    changed = True
            if not changed:
                break
        else:
            self._interprocedural_fixpoint_complete = False
            self.diagnostics.append(Diagnostic(
                category="INTERPROCEDURAL_FIXPOINT_LIMIT",
                message=f"Interprocedural effect/control propagation reached its limit ({limit}).",
                severity="warning", file=self.indexer.source_path,
            ))
        for summary in self.function_summaries:
            combined = summary["transitive_read_expressions"] + summary["transitive_write_expressions"]
            if any("[" in expression for expression in combined) and "array_processor" not in summary["roles"]:
                summary["roles"].append("array_processor")
            if any("->" in expression or "." in expression for expression in summary["transitive_write_expressions"]) and "struct_updater" not in summary["roles"]:
                summary["roles"].append("struct_updater")

    def _instantiate_summary_at_call(self, call: Mapping[str, Any], callee: Mapping[str, Any]) -> Dict[str, Any]:
        formal_actual = normalize_actual_map(callee.get("parameters", []), call.get("arguments", []))
        local_names = set(callee.get("local_symbols", []))
        read_results: List[str] = []
        write_results: List[str] = []
        removed: Set[str] = set()
        malformed: List[str] = []
        return_case_issues: List[str] = []
        for source, target in (
            (callee.get("transitive_read_expressions", []), read_results),
            (callee.get("transitive_write_expressions", []), write_results),
        ):
            for expression in source:
                substituted, _ = substitute_identifiers(str(expression), formal_actual)
                cleaned, removed_here = replace_local_indices_with_wildcard(substituted, local_names)
                removed.update(removed_here)
                if not cleaned:
                    continue
                reason = malformed_expression_reason(cleaned)
                if reason:
                    malformed.append(f"{cleaned}:{reason}")
                    continue
                target.append(cleaned)
        return_cases: List[Dict[str, Any]] = []
        for case in callee.get("return_cases", []):
            expression, _ = substitute_identifiers(str(case.get("expression", "")), formal_actual)
            predicate, _ = substitute_identifiers(str(case.get("path_predicate", "1")), formal_actual)
            expression, removed_expression = replace_local_indices_with_wildcard(expression, local_names)
            predicate, removed_predicate = replace_local_indices_with_wildcard(predicate, local_names)
            removed.update(removed_expression)
            removed.update(removed_predicate)
            case_malformed = [
                reason for value in (expression, predicate)
                if (reason := malformed_expression_reason(value))
            ]
            if case_malformed or not expression:
                return_case_issues.extend(
                    [f"MALFORMED:{item}" for item in case_malformed] or ["CALLEE_LOCAL_RETURN_EXPRESSION"]
                )
                continue
            return_cases.append({
                "return_fact_id": case.get("return_fact_id", ""),
                "expression": expression,
                "path_predicate": predicate or "1",
                "control_context": case.get("control_context", []),
                "original_line": case.get("original_line"),
                "confidence": case.get("confidence", Confidence.MEDIUM.value),
            })
        complete = (
            len(formal_actual) >= len([item for item in callee.get("parameters", []) if item.get("name")])
            and not malformed
        )
        return {
            "formal_actual_map": formal_actual,
            "read_expressions": sorted(set(read_results)),
            "write_expressions": sorted(set(write_results)),
            "return_cases": return_cases,
            "return_relation_complete": (
                not callee.get("return_relation_available")
                or (len(return_cases) == len(callee.get("return_cases", [])) and not return_case_issues)
            ),
            "return_case_instantiation_issues": sorted(set(return_case_issues)),
            "callee_local_symbols_removed": sorted(removed),
            "malformed_instantiations": malformed,
            "instantiation_complete": complete,
            "callee_control_model_complete": bool(callee.get("transitive_control_model_complete", True)),
            "control_model_issues": list(callee.get("transitive_control_model_issues", [])),
        }

    def _build_call_effects(self) -> None:
        for call in self.indexer.calls:
            resolved = call.get("resolved_function_id", "")
            control_context = self._control_context(call.get("function_id", ""), int(call.get("raw", {}).get("start_token", 0)))
            if self._is_assertion_guard_call(call):
                parameters = [
                    {"name": name} for name in call.get("macro_parameters", []) if name
                ]
                formal_actual = normalize_actual_map(parameters, call.get("arguments", []))
                required = len(parameters)
                complete = (len(formal_actual) >= required) if required else bool(call.get("arguments"))
                instantiated = {
                    "formal_actual_map": formal_actual,
                    "callee_local_symbols_removed": [],
                    "malformed_instantiations": [],
                    "instantiation_complete": complete,
                    "return_cases": [],
                    "return_relation_complete": True,
                    "return_case_instantiation_issues": [],
                    "callee_control_model_complete": True,
                    "control_model_issues": [],
                    "semantic_role": "ASSERTION_GUARD",
                }
                status = "ASSERTION_GUARD" if complete else "ASSERTION_GUARD_PARTIAL"
                reads = sorted(set(str(item) for item in call.get("arguments", []) if str(item)))
                writes = []
                confidence = Confidence.HIGH.value if complete else Confidence.LOW.value
            elif self._is_abrupt_termination_call(call):
                callee_name = str(call.get("callee", "") or call.get("callee_expression", ""))
                arguments = [str(item) for item in call.get("arguments", [])]
                expected_arity = _ABRUPT_TERMINATION_ARITY[callee_name]
                malformed_arguments = [
                    f"{item}:{reason}"
                    for item in arguments
                    if (reason := malformed_expression_reason(item))
                ]
                complete = len(arguments) == expected_arity and not malformed_arguments
                instantiated = {
                    "formal_actual_map": {},
                    "callee_local_symbols_removed": [],
                    "malformed_instantiations": malformed_arguments,
                    "instantiation_complete": complete,
                    "return_cases": [],
                    # No normal return edge exists by the standard semantics of
                    # these primitives, so there is no missing return relation.
                    "return_relation_complete": True,
                    "return_case_instantiation_issues": [],
                    "callee_control_model_complete": complete,
                    "control_model_issues": [] if complete else ["ABRUPT_TERMINATION_ARGUMENT_MISMATCH"],
                    "semantic_role": "PROGRAM_ABRUPT_TERMINATION",
                }
                status = "ABRUPT_TERMINATION" if complete else "ABRUPT_TERMINATION_PARTIAL"
                reads = sorted(set(item for item in arguments if item))
                writes = []
                confidence = Confidence.HIGH.value if complete else Confidence.LOW.value
            elif resolved and resolved in self._summary_by_function_id:
                callee = self._summary_by_function_id[resolved]
                instantiated = self._instantiate_summary_at_call(call, callee)
                if not instantiated["instantiation_complete"]:
                    status = "INTERNAL_PARTIAL"
                elif not instantiated.get("callee_control_model_complete", True):
                    status = "INTERNAL_CONTROL_PARTIAL"
                else:
                    status = "INTERNAL_INSTANTIATED"
                confidence = (
                    Confidence.HIGH.value
                    if status == "INTERNAL_INSTANTIATED" else Confidence.LOW.value
                )
                reads, writes = instantiated["read_expressions"], instantiated["write_expressions"]
            elif call.get("resolved_declaration_id") in self._declaration_by_id:
                declaration = self._declaration_by_id[str(call.get("resolved_declaration_id"))]
                formal_actual = normalize_actual_map(declaration.get("parameters", []), call.get("arguments", []))
                required = len([item for item in declaration.get("parameters", []) if item.get("name")])
                complete = len(formal_actual) >= required
                instantiated = {
                    "formal_actual_map": formal_actual,
                    "callee_local_symbols_removed": [],
                    "malformed_instantiations": [],
                    "instantiation_complete": complete,
                    "return_cases": [],
                    "return_relation_complete": False,
                    "return_case_instantiation_issues": ["EXTERNAL_CONTRACT_ONLY"],
                    "callee_control_model_complete": False,
                    "control_model_issues": ["EXTERNAL_CONTRACT_ONLY"],
                }
                status, reads, writes, confidence = (
                    "DECLARED_EXTERNAL_CONTRACT_ONLY", [], ["*"],
                    Confidence.MEDIUM.value if complete else Confidence.LOW.value,
                )
            elif call.get("call_kind") == "INDIRECT":
                instantiated = {
                    "formal_actual_map": {}, "callee_local_symbols_removed": [],
                    "malformed_instantiations": [], "instantiation_complete": False,
                    "return_cases": [], "return_relation_complete": False,
                    "return_case_instantiation_issues": ["UNKNOWN_CALL"],
                    "callee_control_model_complete": False,
                    "control_model_issues": ["INDIRECT_CALL"],
                }
                status, reads, writes, confidence = "UNKNOWN_INDIRECT", [], ["*"], Confidence.LOW.value
            else:
                instantiated = {
                    "formal_actual_map": {}, "callee_local_symbols_removed": [],
                    "malformed_instantiations": [], "instantiation_complete": False,
                    "return_cases": [], "return_relation_complete": False,
                    "return_case_instantiation_issues": ["UNKNOWN_CALL"],
                    "callee_control_model_complete": False,
                    "control_model_issues": ["UNRESOLVED_EXTERNAL_CALL"],
                }
                status, reads, writes, confidence = "UNKNOWN_EXTERNAL", [], ["*"], Confidence.LOW.value
            self.call_effects.append({
                "call_effect_id": stable_id("ceffect", call["entity_id"]),
                "call_id": call["entity_id"], "caller_id": call["function_id"], "caller": call["function"],
                "callee_id": resolved, "callee": call.get("callee", ""),
                "callee_expression": call.get("callee_expression", ""),
                "call_kind": call.get("call_kind", ""), "effect_status": status,
                "formal_actual_map": instantiated["formal_actual_map"],
                "read_expressions": reads, "write_expressions": writes,
                "callee_local_symbols_removed": instantiated["callee_local_symbols_removed"],
                "malformed_instantiations": instantiated["malformed_instantiations"],
                "return_cases": instantiated.get("return_cases", []),
                "return_relation_complete": instantiated.get("return_relation_complete", False),
                "return_case_instantiation_issues": instantiated.get("return_case_instantiation_issues", []),
                "instantiation_complete": instantiated["instantiation_complete"],
                "argument_instantiation_complete": instantiated["instantiation_complete"],
                "effect_instantiation_complete": status in {"INTERNAL_INSTANTIATED", "ASSERTION_GUARD", "ABRUPT_TERMINATION"},
                "callee_control_model_complete": instantiated.get("callee_control_model_complete", False),
                "control_model_issues": instantiated.get("control_model_issues", []),
                "control_context": control_context,
                "guard_ids": [item["guard_id"] for item in control_context],
                "confidence": confidence, "original_line": call.get("original_line"),
                "source_order": int(call.get("raw", {}).get("start_token", 0)),
                "eligible_for_certification": status in {"INTERNAL_INSTANTIATED", "ASSERTION_GUARD", "ABRUPT_TERMINATION"},
                "semantic_role": instantiated.get("semantic_role", ""),
            })

    # ------------------------------------------------------------------
    # Quality and helpers
    # ------------------------------------------------------------------

    def _quality(self) -> Dict[str, Any]:
        unbound = [
            annotation["annotation_id"] for annotation in self.annotations
            if annotation.get("clause_type") in (_FUNCTION_CONTRACT_TYPES | _LOOP_CONTRACT_TYPES)
            and not annotation.get("binding_complete")
        ]
        unbound_function = [
            annotation["annotation_id"] for annotation in self.annotations
            if annotation.get("clause_type") in _FUNCTION_CONTRACT_TYPES
            and not annotation.get("binding_complete")
        ]
        unbound_loop = [
            annotation["annotation_id"] for annotation in self.annotations
            if annotation.get("clause_type") in _LOOP_CONTRACT_TYPES
            and not annotation.get("binding_complete")
        ]
        internal_effects = [item for item in self.call_effects if item.get("call_kind") == "DIRECT_INTERNAL"]
        incomplete_internal = [item["call_effect_id"] for item in internal_effects if not item.get("instantiation_complete")]
        malformed_high = [
            fact.get("entity_id", "") for fact in self.facts
            if fact.get("confidence") in {Confidence.HIGH.value, Confidence.EXACT.value}
            and malformed_expression_reason(str(fact.get("expression", "")))
            and fact.get("fact_type") not in {"GUARD", "RETURN"}
        ]
        contract_complete = not unbound
        call_complete = not incomplete_internal
        control_incomplete = [
            item.get("summary_id", "") for item in self.function_summaries
            if not item.get("local_control_model_complete", True)
        ]
        transitive_control_incomplete = [
            item.get("summary_id", "") for item in self.function_summaries
            if not item.get("transitive_control_model_complete", True)
        ]
        return {
            "contract_binding_complete": contract_complete,
            "num_unbound_function_contract_clauses": len(unbound_function),
            "unbound_function_contract_annotation_ids": unbound_function,
            "num_unbound_loop_contract_clauses": len(unbound_loop),
            "unbound_loop_contract_annotation_ids": unbound_loop,
            "call_effect_instantiation_complete": call_complete,
            "num_incomplete_internal_call_effects": len(incomplete_internal),
            "incomplete_internal_call_effect_ids": incomplete_internal,
            "no_high_confidence_malformed_evidence": not malformed_high,
            "high_confidence_malformed_evidence_ids": malformed_high,
            "path_context_model": "STRUCTURED_IF_LOOP_SWITCH_WITH_TRANSITIVE_FAIL_CLOSED_CONTROL",
            "fact_identity_strategy": "FUNCTION_LOCAL_SIGNIFICANT_TOKEN_ORDINAL_V2",
            "contract_clause_ordinal_complete": all(
                item.get("clause_type") not in _FUNCTION_CONTRACT_TYPES
                or int(item.get("clause_ordinal") or 0) > 0
                for item in self.annotations
            ),
            "all_local_control_models_complete": not control_incomplete,
            "incomplete_local_control_summary_ids": control_incomplete,
            "all_transitive_control_models_complete": not transitive_control_incomplete,
            "incomplete_transitive_control_summary_ids": transitive_control_incomplete,
            "interprocedural_effect_fixpoint_complete": self._interprocedural_fixpoint_complete,
            "semantic_evidence_eligible": (
                contract_complete and call_complete and not malformed_high
                and self._interprocedural_fixpoint_complete
            ),
        }

    def _type_environment_summary(self) -> Dict[str, Any]:
        return {
            "functions": len(self.type_environment.function_symbols),
            "globals": len(self.type_environment.global_symbols),
            "aggregate_types": len(self.type_environment.struct_fields),
            "provenance": "SOURCE_DECLARATIONS_BEST_EFFORT",
            "authoritative_type_checker": "FRAMA_C",
        }

    def _add_fact(self, fact: Dict[str, Any]) -> None:
        self.facts.append(fact)
        if fact.get("function_id"):
            self._facts_by_function[fact["function_id"]].append(fact)

    def _function_for_line(self, line: int) -> Mapping[str, Any]:
        candidates = [
            function for function in self.indexer.functions
            if function.get("line") is not None and function.get("end_line") is not None
            and function["line"] <= line <= function["end_line"]
        ]
        return min(candidates, key=lambda item: item["end_line"] - item["line"]) if candidates else {}

    def _counts(self) -> Dict[str, int]:
        counts: Dict[str, int] = defaultdict(int)
        for fact in self.facts: counts[fact["fact_type"]] += 1
        counts["annotations"] = len(self.annotations)
        counts["function_summaries"] = len(self.function_summaries)
        counts["observable_exit_summaries"] = len(self.observable_exit_summaries)
        counts["complete_observable_exit_summaries"] = sum(
            bool(item.get("complete")) for item in self.observable_exit_summaries
        )
        counts["call_effects"] = len(self.call_effects)
        return dict(sorted(counts.items()))


# ----------------------------------------------------------------------
# Standalone utilities retained for compatibility
# ----------------------------------------------------------------------

def classify_memory_scope(
    region: Mapping[str, Any],
    parameter_names: Set[str],
    global_names: Set[str],
    local_names: Optional[Set[str]] = None,
) -> Dict[str, str]:
    """Classify caller-visible memory effects using declaration scope.

    Stage B.3 treated every field/array access rooted outside parameters and
    globals as unknown memory.  That incorrectly exported fields of local
    aggregate return objects (for example ``res.x``) as interprocedural side
    effects.  A declared local aggregate/array is local memory; a dereference
    through a local pointer remains conservatively unknown.
    """
    base = str(region.get("base", "")); kind = str(region.get("kind", "COMPLEX"))
    locals_set = set(local_names or set())
    pointer_dereference = bool(region.get("pointer_dereference")) or kind == "DEREFERENCE"
    if base in global_names:
        return {"base_scope": "GLOBAL", "effect_scope": "GLOBAL_MEMORY"}
    if base in parameter_names:
        return {"base_scope": "PARAMETER", "effect_scope": "LOCAL" if kind == "VARIABLE" else "PARAMETER_MEMORY"}
    if base in locals_set:
        if pointer_dereference:
            return {"base_scope": "LOCAL_POINTER", "effect_scope": "UNKNOWN_MEMORY"}
        return {"base_scope": "LOCAL", "effect_scope": "LOCAL"}
    if kind == "VARIABLE":
        return {"base_scope": "LOCAL_OR_UNKNOWN", "effect_scope": "LOCAL"}
    if kind in {"FIELD", "ARRAY", "DEREFERENCE", "COMPLEX"}:
        return {"base_scope": "LOCAL_OR_UNKNOWN", "effect_scope": "UNKNOWN_MEMORY"}
    return {"base_scope": "UNKNOWN", "effect_scope": "UNKNOWN_MEMORY"}


def split_acsl_clauses(annotation: str) -> List[str]:
    text = annotation.replace("/*@", " ").replace("*/", " ").replace("//@", " ")
    text = re.sub(r"^\s*\*\s?", "", text, flags=re.MULTILINE)
    result: List[str] = []; buffer: List[str] = []
    paren = bracket = brace = 0; quote = ""; escaped = False
    for char in text:
        buffer.append(char)
        if quote:
            if escaped: escaped = False
            elif char == "\\": escaped = True
            elif char == quote: quote = ""
            continue
        if char in {'"', "'"}: quote = char
        elif char == "(": paren += 1
        elif char == ")" and paren: paren -= 1
        elif char == "[": bracket += 1
        elif char == "]" and bracket: bracket -= 1
        elif char == "{": brace += 1
        elif char == "}" and brace: brace -= 1
        elif char == ";" and paren == bracket == brace == 0:
            result.append("".join(buffer)); buffer = []
    if "".join(buffer).strip(): result.append("".join(buffer))
    return result


def acsl_clause_type(text: str) -> str:
    lower = text.lower().strip()
    for prefix, clause_type in (
        ("loop invariant", "LOOP_INVARIANT"), ("loop assigns", "LOOP_ASSIGNS"),
        ("loop variant", "LOOP_VARIANT"), ("requires", "REQUIRES"),
        ("ensures", "ENSURES"), ("assigns", "ASSIGNS"), ("exits", "EXITS"),
        ("assert", "ASSERT"), ("assumes", "ASSUMES"), ("behavior", "BEHAVIOR"),
        ("complete behaviors", "COMPLETE_BEHAVIORS"), ("disjoint behaviors", "DISJOINT_BEHAVIORS"),
        ("decreases", "DECREASES"),
    ):
        if lower.startswith(prefix): return clause_type
    return "OTHER"


def canonical_lvalue_tokens(tokens: Sequence[Token]) -> List[Token]:
    value = list(tokens)

    # Remove only *balanced outer wrappers*.  Dropping a leading ``(`` without
    # its matching trailing ``)`` turns a valid parenthesized lvalue such as
    # ``(*p)`` into the malformed token sequence ``*p)``.  The wrapper test is
    # intentionally token-structural and therefore also preserves shapes such
    # as ``(p)->field`` where the parentheses are not around the entire lvalue.
    while len(value) >= 2 and value[0].value == "(" and value[-1].value == ")":
        depth = 0
        fully_wrapped = True
        for index, token in enumerate(value):
            if token.value == "(":
                depth += 1
            elif token.value == ")":
                depth -= 1
                if depth == 0 and index != len(value) - 1:
                    fully_wrapped = False
                    break
            if depth < 0:
                fully_wrapped = False
                break
        if not fully_wrapped or depth != 0:
            break
        value = value[1:-1]

    # Unary pointer dereferences are lvalues, not declaration syntax.  Preserve
    # the leading star so memory_region classifies them as caller-visible
    # parameter memory rather than a local scalar write.
    if value and value[0].value == "*":
        return value
    last_type = -1
    for index, token in enumerate(value):
        if token.value in _TYPE_WORDS: last_type = index
    if last_type >= 0 and last_type + 1 < len(value): value = value[last_type + 1:]
    if len(value) > 1 and all(token.value not in {"->", ".", "[", "]"} for token in value):
        identifiers = [index for index, token in enumerate(value) if token.kind == "IDENT"]
        if identifiers: value = value[identifiers[-1]:]
    return value


def memory_region(tokens: Sequence[Token]) -> Dict[str, Any]:
    expression = normalize_tokens(tokens)
    identifiers = [token.value for token in tokens if token.kind == "IDENT"]
    base = identifiers[0] if identifiers else ""; fields: List[str] = []; indices: List[str] = []
    for index, token in enumerate(tokens):
        if token.value in {"->", "."} and index + 1 < len(tokens): fields.append(tokens[index + 1].value)
        elif token.value == "[":
            depth = 1; cursor = index + 1; inside: List[Token] = []
            while cursor < len(tokens) and depth:
                if tokens[cursor].value == "[": depth += 1
                elif tokens[cursor].value == "]":
                    depth -= 1
                    if depth == 0: break
                inside.append(tokens[cursor]); cursor += 1
            indices.append(normalize_tokens(inside))
    if any(token.value == "[" for token in tokens): kind = "ARRAY"
    elif any(token.value in {"->", "."} for token in tokens): kind = "FIELD"
    elif tokens and tokens[0].value == "*": kind = "DEREFERENCE"
    elif len(tokens) == 1 and tokens[0].kind == "IDENT": kind = "VARIABLE"
    else: kind = "COMPLEX"
    pointer_dereference = bool(tokens and tokens[0].value == "*") or any(
        token.value == "->" for token in tokens
    )
    return {
        "expression": expression,
        "kind": kind,
        "base": base,
        "fields": fields,
        "indices": indices,
        "pointer_dereference": pointer_dereference,
        "alias_resolved": False,
    }


def extract_access_expressions(tokens: Sequence[Token]) -> List[Tuple[str, Dict[str, Any]]]:
    result: List[Tuple[str, Dict[str, Any]]] = []; seen: Set[str] = set(); index = 0
    while index < len(tokens):
        token = tokens[index]; start = index
        if token.value == "*" and index + 1 < len(tokens) and tokens[index + 1].kind == "IDENT": index += 1; token = tokens[index]; start = index - 1
        if token.kind != "IDENT" or token.value in _TYPE_WORDS: index += 1; continue
        # A bare identifier immediately following ``.`` in a braced
        # initializer is a designator name, not a value read.  Ordinary member
        # expressions are consumed from their base identifier as one access, so
        # this does not suppress ``obj.field`` reads.
        if index > 0 and tokens[index - 1].value == ".": index += 1; continue
        if index + 1 < len(tokens) and tokens[index + 1].value == "(": index += 1; continue
        end = index + 1
        while end < len(tokens):
            if tokens[end].value in {"->", "."} and end + 1 < len(tokens): end += 2; continue
            if tokens[end].value == "[":
                depth = 1; end += 1
                while end < len(tokens) and depth:
                    if tokens[end].value == "[": depth += 1
                    elif tokens[end].value == "]": depth -= 1
                    end += 1
                continue
            break
        expression_tokens = tokens[start:end]; expression = normalize_tokens(expression_tokens)
        if expression and expression not in seen: seen.add(expression); result.append((expression, memory_region(expression_tokens)))
        index = max(index + 1, end)
    return result


def split_boolean_conjunction(expression: str) -> List[str]:
    result: List[str] = []; start = 0; paren = bracket = 0; index = 0
    while index < len(expression):
        char = expression[index]
        if char == "(": paren += 1
        elif char == ")" and paren: paren -= 1
        elif char == "[": bracket += 1
        elif char == "]" and bracket: bracket -= 1
        elif expression.startswith("&&", index) and paren == bracket == 0:
            result.append(expression[start:index].strip()); index += 2; start = index; continue
        index += 1
    result.append(expression[start:].strip())
    return [item for item in result if item]


def _contains_top_level_boolean_operator(expression: str, operator: str) -> bool:
    paren = bracket = 0
    index = 0
    while index < len(expression):
        char = expression[index]
        if char == "(": paren += 1
        elif char == ")" and paren: paren -= 1
        elif char == "[": bracket += 1
        elif char == "]" and bracket: bracket -= 1
        elif paren == bracket == 0 and expression.startswith(operator, index):
            return True
        index += 1
    return False


def parse_relation(expression: str) -> Optional[Tuple[str, str, str]]:
    match = re.match(r"^\s*(.+?)\s*(<=|>=|==|!=|<|>)\s*(.+?)\s*$", expression)
    return (match.group(1).strip(), match.group(2), match.group(3).strip()) if match else None


def is_null_literal(value: str) -> bool:
    compact = re.sub(r"\s+", "", value.strip())
    return compact in {"0", "NULL", "null", "\\null", "(void*)0"}


def negate_predicate(expression: str) -> str:
    stripped = expression.strip()
    # A relational parser must never consume a compound Boolean expression as
    # the right-hand side of its first comparison.  Preserve De Morgan choices
    # as one whole predicate unless a later CFG/SMT layer explicitly rewrites it.
    if _contains_top_level_boolean_operator(stripped, "&&") or _contains_top_level_boolean_operator(stripped, "||"):
        return f"!({stripped})" if stripped else ""
    relation = parse_relation(stripped)
    if relation:
        left, operator, right = relation
        return f"{left}{_COMPARISON_NEGATION.get(operator, 'NOT')} {right}".replace("NOT ", "!")
    if stripped.startswith("!"):
        return stripped[1:].strip()
    return f"!({stripped})" if stripped else ""


def _comment_whitespace_only(text: str) -> bool:
    value = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    value = re.sub(r"//[^\n]*", "", value)
    return not value.strip()


def _looks_numeric(value: str) -> bool:
    return bool(re.fullmatch(r"[+-]?(?:0[xX][0-9A-Fa-f]+|\d+(?:\.\d*)?)(?:[uUlLfF]*)", value.strip()))


def _loop_lower_bound(loop: Mapping[str, Any]) -> Optional[str]:
    initializer = str(loop.get("initializer", "")); variable = str(loop.get("induction_variable", ""))
    if not variable:
        # while-loop initialization may be in a preceding statement; the common
        # zero-based case is conservatively recognized from the source facts later.
        return "0" if loop.get("relation") in {"<", "<="} else None
    match = re.search(r"\b" + re.escape(variable) + r"\s*=\s*([^,;]+)", initializer)
    if match: return match.group(1).strip()
    return "0" if loop.get("relation") in {"<", "<="} else None


def _loop_upper_bound(loop: Mapping[str, Any]) -> Optional[str]:
    bound = str(loop.get("bound_expression", "")); relation = str(loop.get("relation", ""))
    if not bound: return None
    if relation == "<": return f"{bound}-1"
    if relation == "<=": return bound
    return None


def _replace_first_index(expression: str, old: str, new: str) -> str:
    pattern = re.compile(r"\[\s*" + re.escape(old) + r"\s*\]")
    return pattern.sub(f"[{new}]", expression, count=1)

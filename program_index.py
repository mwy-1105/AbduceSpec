"""Source-faithful structural index for Frama-C accepted C programs.

The index is intentionally provenance-aware and conservative.  It recognizes
functions, loops, calls, statements and top-level symbols from balanced C tokens
without pretending to replace Frama-C's type system.  Unsupported or ambiguous
constructs are recorded instead of being silently discarded.
"""
from __future__ import annotations

from collections import defaultdict
from dataclasses import asdict
import hashlib
import re
from typing import Any, Dict, Iterable, List, Mapping, MutableMapping, Optional, Sequence, Set, Tuple

from c_lexer import (
    CLexer,
    LineMap,
    Token,
    build_matching_pairs,
    is_control_keyword,
    is_identifier,
    is_keyword,
    normalize_tokens,
    significant_tokens,
    split_top_level,
    stable_id,
)
from source_map import SourceMap, build_line_anchor
from loop_analysis import parse_boolean_expression, relation_leaves, extract_progress_dimensions
from stage_b_schema import (
    CallSite,
    Confidence,
    Diagnostic,
    FunctionInfo,
    LoopInfo,
    ParameterInfo,
    StatementInfo,
)


_STORAGE = {"static", "extern", "inline", "register", "auto", "_Thread_local"}
_QUALIFIERS = {"const", "volatile", "restrict", "_Atomic", "_Noreturn"}
_TYPE_WORDS = {
    "void", "char", "short", "int", "long", "float", "double", "signed",
    "unsigned", "_Bool", "_Complex", "struct", "union", "enum", "typeof",
    "__typeof__", "const", "volatile", "restrict", "_Atomic",
}
_ASSIGNMENT_OPERATORS = {"=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="}


class ProgramIndexer:
    def __init__(
        self,
        source: str,
        *,
        original_source: Optional[str] = None,
        source_path: str = "",
        original_source_path: str = "",
        origin: str = "SOURCE",
        context_radius: int = 2,
    ):
        self.source = source
        self.original_source = original_source if original_source is not None else source
        self.source_path = source_path
        self.original_source_path = original_source_path or source_path
        self.origin = origin
        self.context_radius = context_radius
        self.source_map = SourceMap.from_sources(self.original_source, self.source)
        self.line_map = LineMap(source)
        self.original_line_map = LineMap(self.original_source)
        self.all_tokens = CLexer(source).tokenize(include_comments=True)
        self.tokens = significant_tokens(self.all_tokens)
        self._significant_index_by_start = {token.start: index for index, token in enumerate(self.tokens)}
        self.pairs, delimiter_diagnostics = build_matching_pairs(self.tokens)
        self.diagnostics: List[Diagnostic] = [
            Diagnostic(
                category=str(item.get("category", "UNMATCHED_DELIMITER")),
                message=f"Unmatched delimiter {item.get('delimiter', '')}",
                severity="error",
                file=source_path,
                line=int(item.get("line", 0)) or None,
                raw=str(item),
            )
            for item in delimiter_diagnostics
        ]
        self.functions: List[Dict[str, Any]] = []
        self.loops: List[Dict[str, Any]] = []
        self.calls: List[Dict[str, Any]] = []
        self.statements: List[Dict[str, Any]] = []
        self.globals: List[Dict[str, Any]] = []
        self.function_declarations: List[Dict[str, Any]] = []
        self.type_declarations: List[Dict[str, Any]] = []
        self.features: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
        self.macro_aliases: Dict[str, str] = {}
        self._function_ranges: List[Tuple[int, int, Dict[str, Any]]] = []

    def build(self) -> Dict[str, Any]:
        self._extract_macro_aliases()
        self._extract_functions()
        self._extract_top_level_declarations()
        for function in self.functions:
            self._extract_function_entities(function)
        self._resolve_calls_and_callgraph()
        self._detect_features()
        self._mark_recursion()
        return self._to_dict()

    def _extract_macro_aliases(self) -> None:
        """Extract only unambiguous object-like identifier aliases.

        This handles common compatibility aliases such as
        ``#define scalar_equals scalar_equalsf`` without pretending to expand
        function-like or token-pasting macros.
        """
        pattern = re.compile(
            r"^\s*#\s*define\s+([A-Za-z_$][A-Za-z0-9_$]*)\s+"
            r"([A-Za-z_$][A-Za-z0-9_$]*)\s*$"
        )
        for token in self.all_tokens:
            if token.kind != "PREPROC":
                continue
            match = pattern.match(token.value)
            if not match:
                continue
            alias, target = match.groups()
            if alias != target:
                self.macro_aliases[alias] = target

    def _resolve_macro_alias(self, name: str) -> Tuple[str, List[str]]:
        chain: List[str] = []
        seen: Set[str] = set()
        current = name
        while current in self.macro_aliases and current not in seen:
            seen.add(current)
            chain.append(current)
            current = self.macro_aliases[current]
        if current in seen:
            return name, []
        return current, chain

    # ------------------------------------------------------------------
    # Functions and declarations
    # ------------------------------------------------------------------

    def _extract_functions(self) -> None:
        brace_depth = 0
        index = 0
        while index < len(self.tokens):
            token = self.tokens[index]
            if token.value == "{" and brace_depth == 0:
                candidate = self._function_candidate(index)
                close_index = self.pairs.get(index)
                if candidate is not None and close_index is not None:
                    function = self._make_function(candidate, index, close_index)
                    self.functions.append(function)
                    self._function_ranges.append((index, close_index, function))
                    index = close_index + 1
                    continue
                brace_depth += 1
            elif token.value == "{" :
                brace_depth += 1
            elif token.value == "}" and brace_depth:
                brace_depth -= 1
            index += 1

        self.functions.sort(key=lambda item: (item["line"] or 0, item["name"]))
        names = [function["name"] for function in self.functions]
        duplicates = {name for name in names if names.count(name) > 1}
        for function in self.functions:
            if function["name"] in duplicates:
                function["confidence"] = Confidence.MEDIUM.value
                self.diagnostics.append(
                    Diagnostic(
                        category="DUPLICATE_FUNCTION_NAME",
                        message=(
                            f"Multiple function definitions named {function['name']} were "
                            "found in one indexed translation unit."
                        ),
                        file=self.source_path,
                        line=function["line"],
                        entity_id=function["entity_id"],
                    )
                )

    def _function_candidate(self, open_brace_index: int) -> Optional[Dict[str, Any]]:
        boundary = open_brace_index - 1
        nesting = {"(": 0, "[": 0}
        while boundary >= 0:
            value = self.tokens[boundary].value
            if value == ")":
                nesting["("] += 1
            elif value == "(" and nesting["("]:
                nesting["("] -= 1
            elif value == "]":
                nesting["["] += 1
            elif value == "[" and nesting["["]:
                nesting["["] -= 1
            elif not any(nesting.values()) and value in {";", "}"}:
                break
            boundary -= 1
        header_start = boundary + 1
        if header_start >= open_brace_index:
            return None
        header = self.tokens[header_start:open_brace_index]
        if not header or any(token.value == "typedef" for token in header):
            return None

        # A top-level initializer before the brace is not a function definition.
        depth = 0
        for token in header:
            if token.value == "(":
                depth += 1
            elif token.value == ")" and depth:
                depth -= 1
            elif token.value == "=" and depth == 0:
                return None

        candidates: List[Tuple[int, int]] = []
        for close in range(open_brace_index - 1, header_start - 1, -1):
            if self.tokens[close].value != ")":
                continue
            opening = self.pairs.get(close)
            if opening is None or opening < header_start:
                continue
            name_index = opening - 1
            while name_index >= header_start and self.tokens[name_index].value in {"*", "(", ")"}:
                name_index -= 1
            if name_index < header_start or not is_identifier(self.tokens[name_index]):
                continue
            name = self.tokens[name_index].value
            if name in {"__attribute__", "__declspec", "asm", "__asm", "__asm__"}:
                continue
            if is_control_keyword(name):
                continue
            candidates.append((opening, name_index))
        if not candidates:
            return None
        parameter_open, name_index = candidates[0]
        parameter_close = self.pairs.get(parameter_open)
        if parameter_close is None or parameter_close >= open_brace_index:
            return None
        return {
            "header_start": header_start,
            "name_index": name_index,
            "parameter_open": parameter_open,
            "parameter_close": parameter_close,
        }

    def _make_function(
        self,
        candidate: Mapping[str, int],
        body_open: int,
        body_close: int,
    ) -> Dict[str, Any]:
        header_start = candidate["header_start"]
        name_index = candidate["name_index"]
        parameter_open = candidate["parameter_open"]
        parameter_close = candidate["parameter_close"]
        name = self.tokens[name_index].value
        signature_tokens = self.tokens[header_start:body_open]
        signature = normalize_tokens(signature_tokens)
        start_token = self.tokens[header_start]
        end_token = self.tokens[body_close]
        body_start = self.tokens[body_open]
        original_line = self.source_map.semantic_original_line(start_token.line)
        original_end_line = self.source_map.semantic_original_line(end_token.end_line)
        source_anchor = build_line_anchor(self.source, start_token.line)
        original_anchor = build_line_anchor(self.original_source, original_line)
        function_id = stable_id("fn", name, signature)
        parameters = self._parse_parameters(
            self.tokens[parameter_open + 1 : parameter_close]
        )
        prefix_values = [token.value for token in self.tokens[header_start:name_index]]
        function = FunctionInfo(
            entity_id=function_id,
            kind="FUNCTION",
            name=name,
            function_id=function_id,
            function=name,
            line=start_token.line,
            end_line=end_token.end_line,
            original_line=original_line,
            original_end_line=original_end_line,
            source_anchor=source_anchor,
            original_anchor=original_anchor,
            normalized_text=signature,
            origin=self.origin,
            confidence=Confidence.HIGH.value,
            signature=signature,
            storage=[value for value in prefix_values if value in _STORAGE],
            qualifiers=[value for value in prefix_values if value in _QUALIFIERS],
            parameters=parameters,
            variadic=any(parameter.variadic for parameter in parameters),
            body_start_line=body_start.line,
            body_end_line=end_token.end_line,
            original_body_start_line=self.source_map.semantic_original_line(body_start.line),
            original_body_end_line=original_end_line,
            raw={
                "header_start_token": header_start,
                "name_token": name_index,
                "parameter_open_token": parameter_open,
                "parameter_close_token": parameter_close,
                "body_open_token": body_open,
                "body_close_token": body_close,
                "start_offset": start_token.start,
                "end_offset": end_token.end,
            },
        ).to_dict()
        return function

    def _parse_parameters(self, tokens: Sequence[Token]) -> List[ParameterInfo]:
        groups = split_top_level(tokens)
        parameters: List[ParameterInfo] = []
        for position, group in enumerate(groups):
            normalized = normalize_tokens(group)
            if not normalized or normalized == "void":
                continue
            if normalized == "...":
                parameters.append(
                    ParameterInfo(name="", declaration="...", position=position, variadic=True)
                )
                continue
            name = ""
            function_pointer = False
            for index in range(len(group) - 1, -1, -1):
                token = group[index]
                if not is_identifier(token):
                    continue
                if token.value in _TYPE_WORDS:
                    continue
                name = token.value
                if index > 0 and group[index - 1].value == "*":
                    # Could be an ordinary pointer or the name inside (*fp).
                    if index > 1 and group[index - 2].value == "(":
                        function_pointer = True
                break
            parameters.append(
                ParameterInfo(
                    name=name,
                    declaration=normalized,
                    position=position,
                    variadic=False,
                    pointer_depth=sum(1 for token in group if token.value == "*"),
                    array=any(token.value == "[" for token in group),
                    function_pointer=function_pointer or bool(re.search(r"\(\s*\*\s*" + re.escape(name or "$") + r"\s*\)", normalized)),
                )
            )
        return parameters

    def _extract_top_level_declarations(self) -> None:
        function_spans = sorted((start, end) for start, end, _ in self._function_ranges)
        span_index = 0
        index = 0
        start = 0
        brace_depth = paren_depth = bracket_depth = 0
        while index < len(self.tokens):
            if span_index < len(function_spans) and index == function_spans[span_index][0]:
                index = function_spans[span_index][1] + 1
                start = index
                span_index += 1
                brace_depth = paren_depth = bracket_depth = 0
                continue
            token = self.tokens[index]
            value = token.value
            if value == "{":
                brace_depth += 1
            elif value == "}" and brace_depth:
                brace_depth -= 1
            elif value == "(":
                paren_depth += 1
            elif value == ")" and paren_depth:
                paren_depth -= 1
            elif value == "[":
                bracket_depth += 1
            elif value == "]" and bracket_depth:
                bracket_depth -= 1
            if value == ";" and brace_depth == paren_depth == bracket_depth == 0:
                group = self.tokens[start:index + 1]
                self._record_top_level_group(group)
                start = index + 1
            index += 1

    def _record_top_level_group(self, group: Sequence[Token]) -> None:
        if not group:
            return
        text = normalize_tokens(group)
        if not text:
            return
        first = group[0].value
        translation_unit_ordinal = self._significant_index_by_start.get(group[0].start, -1)
        function_declaration = self._top_level_function_declaration(group)
        if function_declaration is not None:
            self.function_declarations.append(function_declaration)
            return
        if first == "typedef":
            names = self._declarator_names(group[1:-1])
            self.type_declarations.append(
                {
                    "entity_id": stable_id("type", text, translation_unit_ordinal),
                    "kind": "TYPEDEF",
                    "names": names,
                    "line": group[0].line,
                    "end_line": group[-1].end_line,
                    "original_line": self.source_map.semantic_original_line(group[0].line),
                    "normalized_text": text,
                    "origin": self.origin,
                    "confidence": Confidence.MEDIUM.value,
                    "raw": {
                        "start_offset": group[0].start,
                        "end_offset": group[-1].end,
                        "translation_unit_significant_token_ordinal": translation_unit_ordinal,
                    },
                }
            )
            return
        if first in {"struct", "union", "enum"} and "{" in [token.value for token in group]:
            name = next((token.value for token in group[1:] if is_identifier(token)), "")
            self.type_declarations.append(
                {
                    "entity_id": stable_id("type", first, name, text, translation_unit_ordinal),
                    "kind": first.upper(),
                    "names": [name] if name else [],
                    "line": group[0].line,
                    "end_line": group[-1].end_line,
                    "original_line": self.source_map.semantic_original_line(group[0].line),
                    "normalized_text": text,
                    "origin": self.origin,
                    "confidence": Confidence.MEDIUM.value,
                    "raw": {
                        "start_offset": group[0].start,
                        "end_offset": group[-1].end,
                        "translation_unit_significant_token_ordinal": translation_unit_ordinal,
                    },
                }
            )
        names = self._declarator_names(group[:-1])
        if not names or first in {"struct", "union", "enum"}:
            return
        for name in names:
            self.globals.append(
                {
                    "entity_id": stable_id("global", name, text, translation_unit_ordinal),
                    "kind": "GLOBAL",
                    "name": name,
                    "line": group[0].line,
                    "end_line": group[-1].end_line,
                    "original_line": self.source_map.semantic_original_line(group[0].line),
                    "normalized_text": text,
                    "storage": [token.value for token in group if token.value in _STORAGE],
                    "origin": self.origin,
                    "confidence": Confidence.LOW.value,
                    "raw": {
                        "start_offset": group[0].start,
                        "end_offset": group[-1].end,
                        "translation_unit_significant_token_ordinal": translation_unit_ordinal,
                    },
                }
            )

    def _top_level_function_declaration(self, group: Sequence[Token]) -> Optional[Dict[str, Any]]:
        if not group or group[-1].value != ";" or any(token.value == "=" for token in group):
            return None
        values = [token.value for token in group]
        for open_index, token in enumerate(group):
            if token.value != "(":
                continue
            absolute_open = self.tokens.index(token) if False else None
            if open_index == 0 or not is_identifier(group[open_index - 1]):
                continue
            name = group[open_index - 1].value
            if name in {"__attribute__", "__declspec"} or is_control_keyword(name):
                continue
            # Find the matching close within this local token group.
            depth = 1
            close_index = open_index + 1
            while close_index < len(group) and depth:
                if group[close_index].value == "(":
                    depth += 1
                elif group[close_index].value == ")":
                    depth -= 1
                close_index += 1
            if depth != 0:
                return None
            trailing = [item.value for item in group[close_index:-1]]
            if any(value not in {"const", "volatile", "restrict", "__attribute__", "__declspec", "(", ")", ","} and not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", value) for value in trailing):
                continue
            signature = normalize_tokens(group[:-1])
            original_line = self.source_map.semantic_original_line(group[0].line)
            translation_unit_ordinal = self._significant_index_by_start.get(group[0].start, -1)
            return {
                "entity_id": stable_id("fdecl", name, signature, translation_unit_ordinal),
                "kind": "FUNCTION_DECLARATION",
                "name": name,
                "signature": signature,
                "line": group[0].line,
                "end_line": group[-1].end_line,
                "original_line": original_line,
                "original_end_line": self.source_map.semantic_original_line(group[-1].end_line),
                "source_anchor": build_line_anchor(self.source, group[0].line),
                "original_anchor": build_line_anchor(self.original_source, original_line),
                "parameters": [
                    parameter.to_dict()
                    for parameter in self._parse_parameters(group[open_index + 1:close_index - 1])
                ],
                "variadic": any(token.value == "..." for token in group[open_index + 1:close_index - 1]),
                "origin": self.origin,
                "confidence": Confidence.MEDIUM.value,
                "raw": {
                    "start_offset": group[0].start,
                    "end_offset": group[-1].end,
                    "translation_unit_significant_token_ordinal": translation_unit_ordinal,
                },
            }
        return None

    def _declarator_names(self, tokens: Sequence[Token]) -> List[str]:
        result: List[str] = []
        for group in split_top_level(tokens):
            before_equal: List[Token] = []
            depth = 0
            for token in group:
                if token.value in {"(", "[", "{"}:
                    depth += 1
                elif token.value in {")", "]", "}"} and depth:
                    depth -= 1
                if token.value == "=" and depth == 0:
                    break
                before_equal.append(token)
            candidates = [
                token.value
                for token in before_equal
                if is_identifier(token) and token.value not in _TYPE_WORDS
            ]
            if candidates:
                result.append(candidates[-1])
        return list(dict.fromkeys(result))

    # ------------------------------------------------------------------
    # Per-function entities
    # ------------------------------------------------------------------

    def _extract_function_entities(self, function: MutableMapping[str, Any]) -> None:
        raw = function["raw"]
        body_open = int(raw["body_open_token"])
        body_close = int(raw["body_close_token"])
        function_pointer_vars = {
            parameter["name"]
            for parameter in function["parameters"]
            if parameter.get("function_pointer") and parameter.get("name")
        }
        function_pointer_vars.update(self._function_pointer_locals(body_open + 1, body_close))
        function["raw"]["function_pointer_variables"] = sorted(function_pointer_vars)
        self._extract_loops(function, body_open + 1, body_close)
        self._extract_statements(function, body_open + 1, body_close)
        self._extract_calls(function, body_open + 1, body_close, function_pointer_vars)

    def _function_pointer_locals(self, start: int, end: int) -> Set[str]:
        names: Set[str] = set()
        for index in range(start, end - 3):
            if (
                self.tokens[index].value == "("
                and self.tokens[index + 1].value == "*"
                and is_identifier(self.tokens[index + 2])
                and self.tokens[index + 3].value == ")"
            ):
                names.add(self.tokens[index + 2].value)
        return names

    def _extract_loops(self, function: Mapping[str, Any], start: int, end: int) -> None:
        loops_for_function: List[Dict[str, Any]] = []
        index = start
        ordinal = 0
        do_while_tails: Set[int] = set()
        while index < end:
            token = self.tokens[index]
            if token.value == "do":
                body_start = index + 1
                body_end = self._statement_end(body_start, end)
                tail = body_end + 1
                if tail < end and self.tokens[tail].value == "while":
                    do_while_tails.add(tail)
                    condition_open = tail + 1 if tail + 1 < end and self.tokens[tail + 1].value == "(" else None
                    condition_close = self.pairs.get(condition_open) if condition_open is not None else None
                    condition = normalize_tokens(self.tokens[condition_open + 1:condition_close]) if condition_close else ""
                    loop = self._make_loop(
                        function, "do", token, index, body_start, body_end,
                        condition=condition, ordinal=ordinal,
                    )
                    loops_for_function.append(loop)
                    ordinal += 1
                    index = (condition_close + 2) if condition_close is not None else body_end + 1
                    continue
            if token.value in {"for", "while"} and index not in do_while_tails:
                condition_open = index + 1
                if condition_open >= end or self.tokens[condition_open].value != "(":
                    index += 1
                    continue
                condition_close = self.pairs.get(condition_open)
                if condition_close is None or condition_close >= end:
                    index += 1
                    continue
                body_start = condition_close + 1
                body_end = self._statement_end(body_start, end)
                inside = self.tokens[condition_open + 1:condition_close]
                initializer = condition = step = ""
                if token.value == "for":
                    parts = split_top_level(inside, delimiter=";")
                    if len(parts) == 3:
                        initializer, condition, step = [normalize_tokens(part) for part in parts]
                    else:
                        condition = normalize_tokens(inside)
                else:
                    condition = normalize_tokens(inside)
                loop = self._make_loop(
                    function,
                    token.value,
                    token,
                    index,
                    body_start,
                    body_end,
                    condition=condition,
                    initializer=initializer,
                    step=step,
                    ordinal=ordinal,
                )
                loops_for_function.append(loop)
                ordinal += 1
                index += 1
                continue
            index += 1

        for loop in loops_for_function:
            parent_candidates = [
                other
                for other in loops_for_function
                if other["entity_id"] != loop["entity_id"]
                and other["raw"]["body_start_token"] <= loop["raw"]["loop_token"] <= other["raw"]["body_end_token"]
            ]
            if parent_candidates:
                parent = min(
                    parent_candidates,
                    key=lambda item: item["raw"]["body_end_token"] - item["raw"]["body_start_token"],
                )
                loop["parent_loop_id"] = parent["entity_id"]
        self.loops.extend(loops_for_function)

    def _make_loop(
        self,
        function: Mapping[str, Any],
        loop_type: str,
        token: Token,
        loop_index: int,
        body_start: int,
        body_end: int,
        *,
        condition: str,
        initializer: str = "",
        step: str = "",
        ordinal: int,
    ) -> Dict[str, Any]:
        body_start_token = self.tokens[min(body_start, len(self.tokens) - 1)]
        body_end_token = self.tokens[min(body_end, len(self.tokens) - 1)]
        original_line = self.source_map.semantic_original_line(token.line)
        original_end_line = self.source_map.semantic_original_line(body_end_token.end_line)
        original_anchor = build_line_anchor(self.original_source, original_line)
        body_open = int(function.get("raw", {}).get("body_open_token", 0))
        local_ordinal = max(0, loop_index - body_open)
        loop_id = stable_id(
            "loop", function["entity_id"], loop_type, local_ordinal,
        )
        condition_ast = parse_boolean_expression(condition)
        relation_records = relation_leaves(condition_ast)
        body_updates = self._loop_body_update_expressions(body_start, body_end)
        progress_dimensions = extract_progress_dimensions(
            condition_ast, initializer, step, body_updates
        )
        primary = progress_dimensions[0] if progress_dimensions else {}
        progress_analysis = {
            "status": (
                "DIRECT_SCALAR_DIMENSIONS_RECOVERED"
                if progress_dimensions else "NO_DIRECT_SCALAR_DIMENSION"
            ),
            "num_dimensions": len(progress_dimensions),
            "policy": "CONSERVATIVE_DIRECT_GUARD_UPDATE_MATCH_V2",
            "soundness": "NO_RELATIONAL_PROGRESS_INVENTED",
            "note": (
                "An empty progress_dimensions list is a valid conservative result. "
                "Relational/multi-variable progress is retained in condition/update "
                "evidence and must not be fabricated as a scalar monotone dimension."
            ),
        }
        return LoopInfo(
            entity_id=loop_id,
            kind="LOOP",
            function_id=function["entity_id"],
            function=function["name"],
            line=token.line,
            end_line=body_end_token.end_line,
            original_line=original_line,
            original_end_line=original_end_line,
            source_anchor=build_line_anchor(self.source, token.line),
            original_anchor=original_anchor,
            normalized_text=(
                f"{loop_type}({initializer};{condition};{step})"
                if loop_type == "for" else f"{loop_type}({condition})"
            ),
            origin=self.origin,
            confidence=Confidence.HIGH.value,
            loop_type=loop_type.upper(),
            condition=condition,
            initializer=initializer,
            step=step,
            body_start_line=body_start_token.line,
            body_end_line=body_end_token.end_line,
            induction_variable=str(primary.get("variable", "")),
            bound_expression=str(primary.get("bound_expression", "")),
            relation=str(primary.get("guard_relation", "")),
            step_expression=str(primary.get("step_expression", "")),
            condition_ast=condition_ast,
            condition_ast_complete=bool(condition_ast.get("complete", False)),
            condition_relations=relation_records,
            progress_dimensions=progress_dimensions,
            function_local_significant_token_ordinal=local_ordinal,
            progress_analysis=progress_analysis,
            raw={
                "loop_token": loop_index,
                "body_start_token": body_start,
                "body_end_token": body_end,
                "ordinal": ordinal,
                "function_local_significant_token_ordinal": local_ordinal,
                "body_update_expressions": body_updates,
                "start_offset": token.start,
                "end_offset": body_end_token.end,
            },
        ).to_dict()

    def _loop_body_update_expressions(self, body_start: int, body_end: int) -> List[str]:
        """Collect syntactic update statements in source order.

        The Boolean/progress layer later filters these expressions by variables
        appearing in guard relations, so unrelated body assignments are harmless.
        """
        expressions: List[str] = []
        start = body_start
        paren = bracket = brace = 0
        for index in range(body_start, min(body_end + 1, len(self.tokens))):
            value = self.tokens[index].value
            if value == "(": paren += 1
            elif value == ")" and paren: paren -= 1
            elif value == "[": bracket += 1
            elif value == "]" and bracket: bracket -= 1
            elif value == "{": brace += 1
            elif value == "}" and brace: brace -= 1
            if value == ";" and paren == bracket == 0:
                item = normalize_tokens(self.tokens[start:index]).strip("{}")
                if item:
                    # Keep only the terminal expression after a control/body brace.
                    expressions.append(item.split("{")[-1].split("}")[-1].strip())
                start = index + 1
        return [item for item in expressions if item]

    def _infer_loop_bound(
        self, loop_type: str, initializer: str, condition: str, step: str
    ) -> Tuple[str, str, str, str]:
        """Backward-compatible projection of the first proven progress dimension."""
        ast = parse_boolean_expression(condition)
        dimensions = extract_progress_dimensions(ast, initializer, step, [])
        if not dimensions:
            return "", "", "", ""
        primary = dimensions[0]
        return (
            str(primary.get("variable", "")),
            str(primary.get("bound_expression", "")),
            str(primary.get("guard_relation", "")),
            str(primary.get("step_expression", "")),
        )

    def _extract_statements(self, function: Mapping[str, Any], start: int, end: int) -> None:
        boundary = start
        paren = bracket = 0
        control_keywords = {"if", "switch", "for", "while", "do"}
        for index in range(start, end):
            token = self.tokens[index]
            if token.value == "(":
                paren += 1
            elif token.value == ")" and paren:
                paren -= 1
            elif token.value == "[":
                bracket += 1
            elif token.value == "]" and bracket:
                bracket -= 1
            if token.value == ";" and paren == bracket == 0:
                statement_tokens = self.tokens[boundary:index + 1]
                while statement_tokens and statement_tokens[0].value in {"{", "}"}:
                    statement_tokens = statement_tokens[1:]
                if statement_tokens:
                    self.statements.append(
                        self._make_statement(function, statement_tokens)
                    )
                boundary = index + 1
            elif token.value in {"{", "}"} and paren == bracket == 0:
                boundary = index + 1

        # Control entities are added independently because a braced control has
        # no terminating semicolon of its own.
        for index in range(start, end):
            token = self.tokens[index]
            if token.value not in control_keywords:
                continue
            if token.value == "while" and index > start and self.tokens[index - 1].value == "}":
                # Possibly a do/while tail; it will already have a LOOP entity.
                continue
            body_end = self._control_end(index, end)
            end_token = self.tokens[min(body_end, end - 1)]
            original_line = self.source_map.semantic_original_line(token.line)
            body_open = int(function.get("raw", {}).get("body_open_token", 0))
            local_ordinal = max(0, index - body_open)
            statement_id = stable_id(
                "stmt", function["entity_id"], token.value, local_ordinal
            )
            self.statements.append(
                StatementInfo(
                    entity_id=statement_id,
                    kind="STATEMENT",
                    function_id=function["entity_id"],
                    function=function["name"],
                    line=token.line,
                    end_line=end_token.end_line,
                    original_line=original_line,
                    original_end_line=self.source_map.semantic_original_line(end_token.end_line),
                    source_anchor=build_line_anchor(self.source, token.line),
                    original_anchor=build_line_anchor(self.original_source, original_line),
                    normalized_text=token.value.upper(),
                    origin=self.origin,
                    confidence=Confidence.MEDIUM.value,
                    statement_type=token.value.upper(),
                    raw={"start_token": index, "end_token": body_end, "function_local_significant_token_ordinal": local_ordinal},
                ).to_dict()
            )

    def _make_statement(self, function: Mapping[str, Any], tokens: Sequence[Token]) -> Dict[str, Any]:
        first = tokens[0]
        last = tokens[-1]
        normalized = normalize_tokens(tokens)
        statement_type = "EXPRESSION"
        if first.value == "return":
            statement_type = "RETURN"
        elif first.value == "goto":
            statement_type = "GOTO"
        elif first.value in {"break", "continue"}:
            statement_type = first.value.upper()
        elif any(token.value in _ASSIGNMENT_OPERATORS for token in tokens):
            statement_type = "ASSIGNMENT"
        original_line = self.source_map.semantic_original_line(first.line)
        token_index = self._significant_index_by_start.get(first.start, 0)
        body_open = int(function.get("raw", {}).get("body_open_token", 0))
        local_ordinal = max(0, token_index - body_open)
        statement_id = stable_id(
            "stmt", function["entity_id"], statement_type, local_ordinal
        )
        return StatementInfo(
            entity_id=statement_id,
            kind="STATEMENT",
            function_id=function["entity_id"],
            function=function["name"],
            line=first.line,
            end_line=last.end_line,
            original_line=original_line,
            original_end_line=self.source_map.semantic_original_line(last.end_line),
            source_anchor=build_line_anchor(self.source, first.line),
            original_anchor=build_line_anchor(self.original_source, original_line),
            normalized_text=normalized,
            origin=self.origin,
            confidence=Confidence.HIGH.value,
            statement_type=statement_type,
            raw={"start_offset": first.start, "end_offset": last.end, "function_local_significant_token_ordinal": local_ordinal},
        ).to_dict()

    def _extract_calls(
        self,
        function: Mapping[str, Any],
        start: int,
        end: int,
        function_pointer_vars: Set[str],
    ) -> None:
        ordinal = 0
        index = start
        while index < end:
            token = self.tokens[index]
            if token.value != "(":
                index += 1
                continue
            close = self.pairs.get(index)
            if close is None or close >= end:
                index += 1
                continue
            callee = ""
            callee_expression = ""
            call_kind = "UNKNOWN"
            call_start_index = index
            previous = index - 1
            if previous >= start and is_identifier(self.tokens[previous]):
                name = self.tokens[previous].value
                if is_control_keyword(name) or name in {"__attribute__", "__declspec"}:
                    index += 1
                    continue
                callee = name
                callee_expression = name
                call_start_index = previous
                call_kind = "INDIRECT" if name in function_pointer_vars else "DIRECT"
            elif previous >= start and self.tokens[previous].value == ")":
                inner_open = self.pairs.get(previous)
                if inner_open is not None and inner_open >= start:
                    expression_tokens = self.tokens[inner_open:previous + 1]
                    expression = normalize_tokens(expression_tokens)
                    if re.search(r"\(\s*\*", expression):
                        callee_expression = expression
                        call_start_index = inner_open
                        call_kind = "INDIRECT"
            if not callee_expression:
                index += 1
                continue
            args = [normalize_tokens(part) for part in split_top_level(self.tokens[index + 1:close])]
            if len(args) == 1 and args[0] == "":
                args = []
            start_token = self.tokens[call_start_index]
            end_token = self.tokens[close]
            original_line = self.source_map.semantic_original_line(start_token.line)
            original_anchor = build_line_anchor(self.original_source, original_line)
            body_open = int(function.get("raw", {}).get("body_open_token", 0))
            local_ordinal = max(0, call_start_index - body_open)
            call_id = stable_id(
                "call", function["entity_id"], callee_expression, local_ordinal,
            )
            self.calls.append(
                CallSite(
                    entity_id=call_id,
                    kind="CALL",
                    function_id=function["entity_id"],
                    function=function["name"],
                    line=start_token.line,
                    end_line=end_token.end_line,
                    original_line=original_line,
                    original_end_line=self.source_map.semantic_original_line(end_token.end_line),
                    source_anchor=build_line_anchor(self.source, start_token.line),
                    original_anchor=original_anchor,
                    normalized_text=f"{callee_expression}({', '.join(args)})",
                    origin=self.origin,
                    confidence=Confidence.HIGH.value if call_kind == "DIRECT" else Confidence.MEDIUM.value,
                    callee=callee,
                    callee_expression=callee_expression,
                    call_kind=call_kind,
                    arguments=args,
                    ordinal_in_function=ordinal,
                    raw={"open_token": index, "close_token": close, "start_token": call_start_index, "function_local_significant_token_ordinal": local_ordinal},
                ).to_dict()
            )
            ordinal += 1
            index += 1

    # ------------------------------------------------------------------
    # Control helpers
    # ------------------------------------------------------------------

    def _statement_end(self, index: int, limit: int) -> int:
        if index >= limit:
            return max(0, limit - 1)
        token = self.tokens[index]
        if token.value == "{":
            return self.pairs.get(index, index)
        if token.value == "if":
            condition_open = index + 1
            condition_close = self.pairs.get(condition_open) if condition_open < limit else None
            if condition_close is None:
                return index
            then_end = self._statement_end(condition_close + 1, limit)
            next_index = then_end + 1
            if next_index < limit and self.tokens[next_index].value == "else":
                return self._statement_end(next_index + 1, limit)
            return then_end
        if token.value in {"for", "while", "switch"}:
            condition_open = index + 1
            condition_close = self.pairs.get(condition_open) if condition_open < limit else None
            if condition_close is None:
                return index
            return self._statement_end(condition_close + 1, limit)
        if token.value == "do":
            body_end = self._statement_end(index + 1, limit)
            cursor = body_end + 1
            if cursor < limit and self.tokens[cursor].value == "while":
                condition_open = cursor + 1
                condition_close = self.pairs.get(condition_open) if condition_open < limit else None
                if condition_close is not None:
                    if condition_close + 1 < limit and self.tokens[condition_close + 1].value == ";":
                        return condition_close + 1
                    return condition_close
            return body_end
        paren = bracket = brace = 0
        cursor = index
        while cursor < limit:
            value = self.tokens[cursor].value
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
            elif value == ";" and paren == bracket == brace == 0:
                return cursor
            cursor += 1
        return max(index, limit - 1)

    def _control_end(self, index: int, limit: int) -> int:
        return self._statement_end(index, limit)

    # ------------------------------------------------------------------
    # Resolution, features and output
    # ------------------------------------------------------------------

    def _resolve_calls_and_callgraph(self) -> None:
        by_name: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
        declarations_by_name: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
        for function in self.functions:
            by_name[function["name"]].append(function)
        for declaration in self.function_declarations:
            declarations_by_name[declaration["name"]].append(declaration)
        for call in self.calls:
            spelled_callee = str(call.get("callee", ""))
            if call["call_kind"] == "INDIRECT":
                continue
            callee, alias_chain = self._resolve_macro_alias(spelled_callee)
            if alias_chain:
                call["spelled_callee"] = spelled_callee
                call["macro_alias_chain"] = alias_chain + [callee]
                call["callee"] = callee
                call["macro_expansion_target"] = callee
            matches = by_name.get(callee, [])
            if len(matches) == 1:
                call["resolved_function_id"] = matches[0]["entity_id"]
                call["call_kind"] = "DIRECT_INTERNAL"
            elif len(matches) > 1:
                call["call_kind"] = "AMBIGUOUS_DIRECT"
                call["confidence"] = Confidence.LOW.value
            else:
                declarations = declarations_by_name.get(callee, [])
                if len(declarations) == 1:
                    call["call_kind"] = "DIRECT_DECLARED_EXTERNAL"
                    call["resolved_declaration_id"] = declarations[0]["entity_id"]
                else:
                    call["call_kind"] = "DIRECT_EXTERNAL"

    def _detect_features(self) -> None:
        for token in self.tokens:
            category = ""
            if token.value == "goto":
                category = "GOTO"
            elif token.value == "switch":
                category = "SWITCH"
            elif token.value in {"asm", "__asm", "__asm__"}:
                category = "INLINE_ASSEMBLY"
            elif token.value in {"setjmp", "longjmp", "sigsetjmp", "siglongjmp"}:
                category = "NONLOCAL_JUMP"
            elif token.value == "_Generic":
                category = "GENERIC_SELECTION"
            elif token.value == "_Atomic":
                category = "ATOMIC"
            elif token.value == "volatile":
                category = "VOLATILE"
            if category:
                self.features[category].append(
                    {"line": token.line, "original_line": self.source_map.semantic_original_line(token.line)}
                )
        for function in self.functions:
            if function.get("variadic"):
                self.features["VARIADIC_FUNCTION"].append(
                    {"function": function["name"], "entity_id": function["entity_id"], "line": function["line"]}
                )
            for parameter in function.get("parameters", []):
                if parameter.get("function_pointer"):
                    self.features["FUNCTION_POINTER"].append(
                        {
                            "function": function["name"],
                            "parameter": parameter.get("name", ""),
                            "line": function["line"],
                        }
                    )
        for call in self.calls:
            if call.get("call_kind") == "INDIRECT":
                self.features["INDIRECT_CALL"].append(
                    {
                        "entity_id": call["entity_id"],
                        "function": call["function"],
                        "line": call["line"],
                        "expression": call.get("callee_expression", ""),
                    }
                )

    def _mark_recursion(self) -> None:
        adjacency: Dict[str, Set[str]] = defaultdict(set)
        for call in self.calls:
            if call.get("resolved_function_id"):
                adjacency[call["function_id"]].add(call["resolved_function_id"])
        sccs = tarjan_scc([function["entity_id"] for function in self.functions], adjacency)
        recursive_ids: Set[str] = set()
        for component in sccs:
            if len(component) > 1:
                recursive_ids.update(component)
            elif component and component[0] in adjacency.get(component[0], set()):
                recursive_ids.add(component[0])
        for function in self.functions:
            function["recursive"] = function["entity_id"] in recursive_ids
        if recursive_ids:
            self.features["RECURSION"].extend(
                {
                    "entity_id": function["entity_id"],
                    "function": function["name"],
                    "line": function["line"],
                }
                for function in self.functions
                if function["entity_id"] in recursive_ids
            )

    def _call_graph(self) -> Dict[str, Any]:
        edges: List[Dict[str, Any]] = []
        adjacency: Dict[str, Set[str]] = defaultdict(set)
        for call in self.calls:
            target = call.get("resolved_function_id", "")
            if target:
                adjacency[call["function_id"]].add(target)
            edges.append(
                {
                    "call_id": call["entity_id"],
                    "caller_id": call["function_id"],
                    "callee_id": target,
                    "callee": call.get("callee", ""),
                    "call_kind": call.get("call_kind", ""),
                    "original_line": call.get("original_line"),
                }
            )
        nodes = [function["entity_id"] for function in self.functions]
        components = tarjan_scc(nodes, adjacency)
        component_index = {
            node: index for index, component in enumerate(components) for node in component
        }
        condensation_edges = sorted(
            {
                (component_index[source], component_index[target])
                for source, targets in adjacency.items()
                for target in targets
                if component_index[source] != component_index[target]
            }
        )
        return {
            "edges": edges,
            "sccs": [
                {
                    "scc_id": f"scc:{index}",
                    "function_ids": component,
                    "recursive": len(component) > 1 or (
                        len(component) == 1 and component[0] in adjacency.get(component[0], set())
                    ),
                }
                for index, component in enumerate(components)
            ],
            "condensation_edges": [
                {"from": f"scc:{source}", "to": f"scc:{target}"}
                for source, target in condensation_edges
            ],
        }

    def _to_dict(self) -> Dict[str, Any]:
        call_graph = self._call_graph()
        functions = [self._strip_internal(item) for item in self.functions]
        loops = [self._strip_internal(item) for item in self.loops]
        calls = [self._strip_internal(item) for item in self.calls]
        statements = [self._strip_internal(item) for item in self.statements]
        return {
            "functions": functions,
            "loops": loops,
            "calls": calls,
            "statements": statements,
            "globals": self.globals,
            "function_declarations": self.function_declarations,
            "type_declarations": self.type_declarations,
            "call_graph": call_graph,
            "preprocessor_aliases": dict(sorted(self.macro_aliases.items())),
            "unsupported_or_complex_features": dict(sorted(self.features.items())),
            "diagnostics": [diagnostic.to_dict() for diagnostic in self.diagnostics],
            "counts": {
                "functions": len(functions),
                "loops": len(loops),
                "calls": len(calls),
                "statements": len(statements),
                "globals": len(self.globals),
                "function_declarations": len(self.function_declarations),
                "type_declarations": len(self.type_declarations),
                "indirect_calls": sum(1 for call in calls if call.get("call_kind") == "INDIRECT"),
                "unresolved_direct_calls": sum(
                    1 for call in calls if call.get("call_kind") in {"DIRECT_EXTERNAL", "AMBIGUOUS_DIRECT"}
                ),
            },
        }

    @staticmethod
    def _strip_internal(item: Mapping[str, Any]) -> Dict[str, Any]:
        value = dict(item)
        raw = dict(value.get("raw", {}))
        value["raw"] = {
            key: raw[key]
            for key in raw
            if key not in {
                "header_start_token", "name_token", "parameter_open_token",
                "parameter_close_token", "body_open_token", "body_close_token",
                "loop_token", "body_start_token", "body_end_token", "open_token",
                "close_token", "start_token",
            }
        }
        return value


def tarjan_scc(nodes: Sequence[str], adjacency: Mapping[str, Set[str]]) -> List[List[str]]:
    index_counter = 0
    stack: List[str] = []
    on_stack: Set[str] = set()
    indices: Dict[str, int] = {}
    lowlink: Dict[str, int] = {}
    components: List[List[str]] = []

    def strongconnect(node: str) -> None:
        nonlocal index_counter
        indices[node] = index_counter
        lowlink[node] = index_counter
        index_counter += 1
        stack.append(node)
        on_stack.add(node)
        for target in sorted(adjacency.get(node, set())):
            if target not in indices:
                strongconnect(target)
                lowlink[node] = min(lowlink[node], lowlink[target])
            elif target in on_stack:
                lowlink[node] = min(lowlink[node], indices[target])
        if lowlink[node] == indices[node]:
            component: List[str] = []
            while stack:
                target = stack.pop()
                on_stack.remove(target)
                component.append(target)
                if target == node:
                    break
            components.append(sorted(component))

    for node in sorted(nodes):
        if node not in indices:
            strongconnect(node)
    components.sort(key=lambda component: component[0] if component else "")
    return components

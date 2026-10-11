"""Best-effort, provenance-labelled C type environment for Stage B.1.

Frama-C remains the authoritative type checker.  This module only separates
pointer/nullness evidence from integer/range evidence and never turns an unknown
type into a certified fact.
"""
from __future__ import annotations

from collections import defaultdict
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

from c_lexer import Token, is_identifier, normalize_tokens, split_top_level

_INTEGER_WORDS = {
    "char", "short", "int", "long", "signed", "unsigned", "_Bool",
    "size_t", "ssize_t", "ptrdiff_t", "intptr_t", "uintptr_t",
}
_FLOAT_WORDS = {"float", "double", "_Complex"}
_DECLARATION_PREFIXES = _INTEGER_WORDS | _FLOAT_WORDS | {
    "void", "struct", "union", "enum", "const", "volatile", "restrict",
    "static", "extern", "register", "auto", "typedef", "_Atomic", "typeof",
    "__typeof__", "__auto_type",
}


class TypeEnvironment:
    def __init__(self, indexer: Any):
        self.indexer = indexer
        self.tokens: Sequence[Token] = indexer.tokens
        self.pairs = indexer.pairs
        self.typedef_names: Set[str] = {
            name
            for declaration in indexer.type_declarations
            for name in declaration.get("names", [])
            if name
        }
        self.struct_fields: Dict[str, Dict[str, Dict[str, Any]]] = defaultdict(dict)
        self.global_symbols: Dict[str, Dict[str, Any]] = {}
        self.function_symbols: Dict[str, Dict[str, Dict[str, Any]]] = defaultdict(dict)
        self._parse_struct_fields()
        self._parse_globals()
        self._parse_functions()

    def describe(self, expression: str, function_id: str = "") -> Dict[str, Any]:
        value = _strip_outer(expression)
        tokens = _lex_expression(value)
        if not tokens:
            return _unknown("EMPTY_EXPRESSION")
        base_index = next((i for i, token in enumerate(tokens) if token.kind == "IDENT"), None)
        if base_index is None:
            return _unknown("NO_IDENTIFIER")
        base = tokens[base_index].value
        symbol = self.function_symbols.get(function_id, {}).get(base) or self.global_symbols.get(base)
        if symbol is None:
            # Common ACSL/C null aliases are not variables.
            if base in {"NULL", "null"}:
                return {"category": "NULL_LITERAL", "confidence": "HIGH", "source": "LEXICAL"}
            return _unknown("UNRESOLVED_BASE", base=base)
        current = dict(symbol)
        index = base_index + 1
        while index + 1 < len(tokens):
            if tokens[index].value not in {"->", "."} or tokens[index + 1].kind != "IDENT":
                index += 1
                continue
            field = tokens[index + 1].value
            type_name = str(current.get("pointee_type") or current.get("base_type") or "")
            fields = self.struct_fields.get(_canonical_type(type_name), {})
            field_type = fields.get(field)
            if field_type is None:
                # A globally unique field declaration is useful but remains medium confidence.
                matches = [mapping[field] for mapping in self.struct_fields.values() if field in mapping]
                if len(matches) == 1:
                    field_type = dict(matches[0])
                    field_type["confidence"] = "MEDIUM"
                    field_type["source"] = "UNIQUE_STRUCT_FIELD"
            if field_type is None:
                return _unknown("UNRESOLVED_FIELD", base=base, field=field)
            current = dict(field_type)
            index += 2
        return current

    def is_pointer(self, expression: str, function_id: str = "") -> bool:
        return self.describe(expression, function_id).get("category") in {
            "POINTER", "ARRAY", "FUNCTION_POINTER"
        }

    def is_integer(self, expression: str, function_id: str = "") -> bool:
        return self.describe(expression, function_id).get("category") in {
            "INTEGER", "ENUM", "BOOLEAN"
        }

    def local_names(self, function_id: str) -> Set[str]:
        return {
            name for name, info in self.function_symbols.get(function_id, {}).items()
            if info.get("storage_scope") == "LOCAL"
        }

    def _parse_functions(self) -> None:
        for function in self.indexer.functions:
            fid = function["entity_id"]
            for parameter in function.get("parameters", []):
                name = parameter.get("name", "")
                if not name:
                    continue
                info = _type_from_declaration(str(parameter.get("declaration", "")), name)
                info["storage_scope"] = "PARAMETER"
                info["position"] = parameter.get("position")
                self.function_symbols[fid][name] = info
            raw = function.get("raw", {})
            start = int(raw.get("body_open_token", 0)) + 1
            end = int(raw.get("body_close_token", 0))
            self._parse_local_declarations(fid, start, end)

    def _parse_local_declarations(self, function_id: str, start: int, end: int) -> None:
        statement_start = start
        paren = bracket = brace = 0
        index = start
        while index < end:
            value = self.tokens[index].value
            if value == "(": paren += 1
            elif value == ")" and paren: paren -= 1
            elif value == "[": bracket += 1
            elif value == "]" and bracket: bracket -= 1
            elif value == "{": brace += 1
            elif value == "}" and brace: brace -= 1
            if value == ";" and paren == bracket == brace == 0:
                group = self.tokens[statement_start:index]
                self._record_declaration_group(function_id, group)
                statement_start = index + 1
            elif value in {"{", "}"} and paren == bracket == 0:
                statement_start = index + 1
            index += 1

    def _record_declaration_group(self, function_id: str, group: Sequence[Token]) -> None:
        if not group:
            return
        first_ident = next((token.value for token in group if token.kind in {"KEYWORD", "IDENT"}), "")
        if first_ident not in _DECLARATION_PREFIXES and first_ident not in self.typedef_names:
            return
        if group[0].value in {"return", "if", "while", "for", "switch"}:
            return
        for declarator in split_top_level(group):
            before_equal = []
            depth = 0
            for token in declarator:
                if token.value in {"(", "[", "{"}: depth += 1
                elif token.value in {")", "]", "}"} and depth: depth -= 1
                if token.value == "=" and depth == 0:
                    break
                before_equal.append(token)
            names = [
                token.value for token in before_equal
                if is_identifier(token) and token.value not in _DECLARATION_PREFIXES and token.value not in self.typedef_names
            ]
            if not names:
                continue
            name = names[-1]
            declaration = normalize_tokens(before_equal)
            info = _type_from_declaration(declaration, name)
            info["storage_scope"] = "LOCAL"
            self.function_symbols[function_id].setdefault(name, info)

    def _parse_globals(self) -> None:
        for item in self.indexer.globals:
            name = str(item.get("name", ""))
            if not name:
                continue
            info = _type_from_declaration(str(item.get("normalized_text", "")), name)
            info["storage_scope"] = "GLOBAL"
            self.global_symbols[name] = info

    def _parse_struct_fields(self) -> None:
        index = 0
        while index < len(self.tokens) - 2:
            if self.tokens[index].value not in {"struct", "union"}:
                index += 1
                continue
            kind = self.tokens[index].value
            cursor = index + 1
            tag = ""
            if cursor < len(self.tokens) and self.tokens[cursor].kind == "IDENT":
                tag = self.tokens[cursor].value
                cursor += 1
            if cursor >= len(self.tokens) or self.tokens[cursor].value != "{":
                index += 1
                continue
            close = self.pairs.get(cursor)
            if close is None:
                index += 1
                continue
            field_groups = _split_semicolon_groups(self.tokens[cursor + 1:close])
            fields: Dict[str, Dict[str, Any]] = {}
            for group in field_groups:
                for name, declaration in _declarators(group):
                    fields[name] = _type_from_declaration(declaration, name)
                    fields[name]["storage_scope"] = "FIELD"
                    fields[name]["source"] = "STRUCT_DEFINITION"
            keys = {_canonical_type(tag), _canonical_type(f"{kind} {tag}")} if tag else set()
            # Capture typedef alias immediately following the closing brace.
            tail = close + 1
            aliases: List[str] = []
            while tail < len(self.tokens) and self.tokens[tail].value != ";":
                if self.tokens[tail].kind == "IDENT":
                    aliases.append(self.tokens[tail].value)
                tail += 1
            keys.update(_canonical_type(alias) for alias in aliases)
            for key in keys:
                if key:
                    self.struct_fields[key].update(fields)
            index = close + 1


def _split_semicolon_groups(tokens: Sequence[Token]) -> List[List[Token]]:
    result: List[List[Token]] = []
    current: List[Token] = []
    depth = 0
    for token in tokens:
        if token.value in {"(", "[", "{"}: depth += 1
        elif token.value in {")", "]", "}"} and depth: depth -= 1
        if token.value == ";" and depth == 0:
            if current:
                result.append(current)
            current = []
        else:
            current.append(token)
    if current:
        result.append(current)
    return result


def _declarators(group: Sequence[Token]) -> List[Tuple[str, str]]:
    result: List[Tuple[str, str]] = []
    for declarator in split_top_level(group):
        names = [
            token.value for token in declarator
            if is_identifier(token) and token.value not in _DECLARATION_PREFIXES
        ]
        if names:
            name = names[-1]
            result.append((name, normalize_tokens(declarator)))
    return result


def _type_from_declaration(declaration: str, name: str) -> Dict[str, Any]:
    compact = declaration.strip()
    pointer_depth = _pointer_depth_before_name(compact, name)
    array = bool(re.search(r"\b" + re.escape(name) + r"\s*\[", compact))
    function_pointer = bool(re.search(r"\(\s*\*+\s*" + re.escape(name) + r"\s*\)", compact))
    base_type = _base_type(compact, name)
    if function_pointer:
        category = "FUNCTION_POINTER"
    elif pointer_depth > 0:
        category = "POINTER"
    elif array:
        category = "ARRAY"
    elif any(re.search(r"\b" + re.escape(word) + r"\b", base_type) for word in _INTEGER_WORDS):
        category = "INTEGER"
    elif "enum" in base_type:
        category = "ENUM"
    elif any(re.search(r"\b" + re.escape(word) + r"\b", base_type) for word in _FLOAT_WORDS):
        category = "FLOAT"
    elif base_type:
        category = "AGGREGATE_OR_TYPEDEF"
    else:
        category = "UNKNOWN"
    return {
        "category": category,
        "declaration": compact,
        "base_type": _canonical_type(base_type),
        "pointee_type": _canonical_type(base_type) if pointer_depth else "",
        "pointer_depth": pointer_depth,
        "array": array,
        "function_pointer": function_pointer,
        "confidence": "HIGH" if category != "UNKNOWN" else "LOW",
        "source": "DECLARATION",
    }


def _pointer_depth_before_name(declaration: str, name: str) -> int:
    match = re.search(r"(?P<prefix>.*?)\b" + re.escape(name) + r"\b", declaration)
    if not match:
        return 0
    return match.group("prefix").count("*")


def _base_type(declaration: str, name: str) -> str:
    match = re.search(r"\b" + re.escape(name) + r"\b", declaration) if name else None
    prefix = declaration[:match.start()] if match else declaration
    prefix = re.sub(r"\*+", " ", prefix)
    prefix = re.sub(r"\b(const|volatile|restrict|static|extern|register|auto|typedef|_Atomic)\b", " ", prefix)
    return re.sub(r"\s+", " ", prefix).strip()


def _canonical_type(value: str) -> str:
    value = re.sub(r"\b(const|volatile|restrict|struct|union)\b", " ", value)
    return re.sub(r"\s+", " ", value).strip()


def _strip_outer(expression: str) -> str:
    value = expression.strip()
    while value.startswith("(") and value.endswith(")"):
        depth = 0
        balanced = True
        for index, char in enumerate(value):
            if char == "(": depth += 1
            elif char == ")":
                depth -= 1
                if depth == 0 and index != len(value) - 1:
                    balanced = False
                    break
        if not balanced or depth != 0:
            break
        value = value[1:-1].strip()
    return value


def _lex_expression(expression: str):
    from c_lexer import CLexer, significant_tokens
    return significant_tokens(CLexer(expression).tokenize(include_comments=False))


def _unknown(reason: str, **extra: Any) -> Dict[str, Any]:
    return {"category": "UNKNOWN", "confidence": "LOW", "source": reason, **extra}

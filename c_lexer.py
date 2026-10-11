"""Dependency-free lexical utilities for C/ACSL source text.

This is deliberately not a C type checker.  Frama-C remains the authoritative
front-end.  The lexer provides source-faithful spans and balanced-token
structure for Stage B indexing without introducing pycparser/GCC-extension
fragility.
"""
from __future__ import annotations

from dataclasses import dataclass
from bisect import bisect_right
import hashlib
import re
from typing import Dict, Iterable, Iterator, List, Optional, Sequence, Tuple


_MULTI_OPERATORS = tuple(
    sorted(
        {
            ">>=", "<<=", "...", "->*", ".*", "::",
            "++", "--", "->", "&&", "||", "<=", ">=", "==", "!=",
            "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<", ">>",
            "##", "<:", ":>", "<%", "%>", "%:",
        },
        key=len,
        reverse=True,
    )
)

_C_KEYWORDS = {
    "auto", "break", "case", "char", "const", "continue", "default",
    "do", "double", "else", "enum", "extern", "float", "for", "goto",
    "if", "inline", "int", "long", "register", "restrict", "return",
    "short", "signed", "sizeof", "static", "struct", "switch", "typedef",
    "union", "unsigned", "void", "volatile", "while", "_Alignas",
    "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic", "_Imaginary",
    "_Noreturn", "_Static_assert", "_Thread_local", "typeof", "__typeof__",
    "__attribute__", "__declspec", "asm", "__asm", "__asm__",
}

_CONTROL_KEYWORDS = {
    "if", "for", "while", "switch", "return", "sizeof", "_Alignof",
    "typeof", "__typeof__", "_Generic", "_Static_assert",
}


@dataclass(frozen=True)
class Token:
    kind: str
    value: str
    start: int
    end: int
    line: int
    column: int
    end_line: int
    end_column: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "kind": self.kind,
            "value": self.value,
            "start": self.start,
            "end": self.end,
            "line": self.line,
            "column": self.column,
            "end_line": self.end_line,
            "end_column": self.end_column,
        }


@dataclass(frozen=True)
class SourceSpan:
    start: int
    end: int
    start_line: int
    start_column: int
    end_line: int
    end_column: int

    def contains_offset(self, offset: int) -> bool:
        return self.start <= offset < self.end

    def contains_line(self, line: int) -> bool:
        return self.start_line <= line <= self.end_line

    def to_dict(self) -> Dict[str, int]:
        return {
            "start": self.start,
            "end": self.end,
            "start_line": self.start_line,
            "start_column": self.start_column,
            "end_line": self.end_line,
            "end_column": self.end_column,
        }


class LineMap:
    def __init__(self, source: str):
        self.source = source
        self.starts = [0]
        for match in re.finditer(r"\n", source):
            self.starts.append(match.end())

    def position(self, offset: int) -> Tuple[int, int]:
        offset = max(0, min(offset, len(self.source)))
        index = bisect_right(self.starts, offset) - 1
        return index + 1, offset - self.starts[index] + 1

    def span(self, start: int, end: int) -> SourceSpan:
        start_line, start_column = self.position(start)
        end_line, end_column = self.position(max(start, end - 1))
        return SourceSpan(start, end, start_line, start_column, end_line, end_column)

    def line_text(self, line: int) -> str:
        if line < 1 or line > len(self.starts):
            return ""
        start = self.starts[line - 1]
        end = self.starts[line] - 1 if line < len(self.starts) else len(self.source)
        return self.source[start:end]


class CLexer:
    def __init__(self, source: str):
        self.source = source
        self.line_map = LineMap(source)

    def tokenize(self, include_comments: bool = True) -> List[Token]:
        source = self.source
        tokens: List[Token] = []
        index = 0
        line_start = True
        length = len(source)

        def emit(kind: str, start: int, end: int) -> None:
            line, column = self.line_map.position(start)
            end_line, end_column = self.line_map.position(max(start, end - 1))
            tokens.append(
                Token(kind, source[start:end], start, end, line, column, end_line, end_column)
            )

        while index < length:
            char = source[index]

            if char in " \t\v\f\r":
                start = index
                while index < length and source[index] in " \t\v\f\r":
                    index += 1
                emit("WS", start, index)
                continue

            if char == "\n":
                emit("NEWLINE", index, index + 1)
                index += 1
                line_start = True
                continue

            if line_start:
                look = index
                while look < length and source[look] in " \t":
                    look += 1
                if look < length and source[look] == "#":
                    start = index
                    index = look + 1
                    escaped = False
                    while index < length:
                        current = source[index]
                        if current == "\n" and not escaped:
                            break
                        if current == "\\":
                            escaped = not escaped
                        else:
                            escaped = False
                        index += 1
                    emit("PREPROC", start, index)
                    line_start = False
                    continue

            line_start = False

            if source.startswith("//", index):
                start = index
                index += 2
                while index < length and source[index] != "\n":
                    index += 1
                if include_comments:
                    kind = "ACSL_LINE" if source.startswith("//@", start) else "COMMENT_LINE"
                    emit(kind, start, index)
                continue

            if source.startswith("/*", index):
                start = index
                is_acsl = source.startswith("/*@", index)
                index += 2
                while index < length - 1 and not source.startswith("*/", index):
                    index += 1
                index = min(length, index + 2 if index < length - 1 else length)
                if include_comments:
                    emit("ACSL_BLOCK" if is_acsl else "COMMENT_BLOCK", start, index)
                continue

            prefix_end = self._literal_prefix_end(index)
            if prefix_end is not None:
                quote_index, quote = prefix_end
                start = index
                index = quote_index + 1
                escaped = False
                while index < length:
                    current = source[index]
                    if escaped:
                        escaped = False
                    elif current == "\\":
                        escaped = True
                    elif current == quote:
                        index += 1
                        break
                    index += 1
                emit("STRING" if quote == '"' else "CHAR", start, index)
                continue

            if char.isalpha() or char == "_" or char == "$":
                start = index
                index += 1
                while index < length and (
                    source[index].isalnum() or source[index] in "_$"
                ):
                    index += 1
                text = source[start:index]
                emit("KEYWORD" if text in _C_KEYWORDS else "IDENT", start, index)
                continue

            if char.isdigit() or (char == "." and index + 1 < length and source[index + 1].isdigit()):
                start = index
                index = self._scan_number(index)
                emit("NUMBER", start, index)
                continue

            matched = False
            for operator in _MULTI_OPERATORS:
                if source.startswith(operator, index):
                    emit("OP", index, index + len(operator))
                    index += len(operator)
                    matched = True
                    break
            if matched:
                continue

            kind = "PUNCT" if char in "(){}[];,?:" else "OP"
            emit(kind, index, index + 1)
            index += 1

        return tokens

    def _literal_prefix_end(self, index: int) -> Optional[Tuple[int, str]]:
        source = self.source
        for prefix in ("u8", "u", "U", "L", ""):
            quote_index = index + len(prefix)
            if source.startswith(prefix, index) and quote_index < len(source):
                if source[quote_index] in {'"', "'"}:
                    return quote_index, source[quote_index]
        return None

    def _scan_number(self, index: int) -> int:
        source = self.source
        length = len(source)
        if source.startswith(("0x", "0X"), index):
            index += 2
            while index < length and (source[index].isdigit() or source[index].lower() in "abcdef" or source[index] in "'_"):
                index += 1
            if index < length and source[index] == ".":
                index += 1
                while index < length and (source[index].isdigit() or source[index].lower() in "abcdef" or source[index] in "'_"):
                    index += 1
            if index < length and source[index] in "pP":
                index += 1
                if index < length and source[index] in "+-":
                    index += 1
                while index < length and source[index].isdigit():
                    index += 1
        else:
            while index < length and (source[index].isdigit() or source[index] in "'_"):
                index += 1
            if index < length and source[index] == ".":
                index += 1
                while index < length and source[index].isdigit():
                    index += 1
            if index < length and source[index] in "eE":
                index += 1
                if index < length and source[index] in "+-":
                    index += 1
                while index < length and source[index].isdigit():
                    index += 1
        while index < length and source[index] in "uUlLfFiIjJzZ":
            index += 1
        return index


def significant_tokens(tokens: Sequence[Token]) -> List[Token]:
    return [
        token
        for token in tokens
        if token.kind not in {
            "WS", "NEWLINE", "COMMENT_LINE", "COMMENT_BLOCK", "ACSL_LINE",
            "ACSL_BLOCK", "PREPROC",
        }
    ]


def code_tokens(tokens: Sequence[Token]) -> List[Token]:
    return significant_tokens(tokens)


def build_matching_pairs(tokens: Sequence[Token]) -> Tuple[Dict[int, int], List[Dict[str, object]]]:
    opening = {"(": ")", "[": "]", "{": "}"}
    closing = {value: key for key, value in opening.items()}
    stacks: Dict[str, List[int]] = {key: [] for key in opening}
    pairs: Dict[int, int] = {}
    diagnostics: List[Dict[str, object]] = []
    for index, token in enumerate(tokens):
        value = token.value
        if value in opening:
            stacks[value].append(index)
        elif value in closing:
            expected = closing[value]
            if not stacks[expected]:
                diagnostics.append(
                    {
                        "category": "UNMATCHED_DELIMITER",
                        "delimiter": value,
                        "line": token.line,
                        "column": token.column,
                    }
                )
                continue
            start = stacks[expected].pop()
            pairs[start] = index
            pairs[index] = start
    for delimiter, stack in stacks.items():
        for index in stack:
            token = tokens[index]
            diagnostics.append(
                {
                    "category": "UNMATCHED_DELIMITER",
                    "delimiter": delimiter,
                    "line": token.line,
                    "column": token.column,
                }
            )
    return pairs, diagnostics


def normalize_tokens(tokens: Sequence[Token]) -> str:
    """Produce a deterministic compact token string."""
    if not tokens:
        return ""
    result: List[str] = []
    previous = ""
    for token in tokens:
        value = token.value
        if result and _needs_space(previous, value):
            result.append(" ")
        result.append(value)
        previous = value
    return "".join(result).strip()


def _needs_space(left: str, right: str) -> bool:
    if not left or not right:
        return False
    left_word = left[-1].isalnum() or left[-1] in "_$"
    right_word = right[0].isalnum() or right[0] in "_$"
    return left_word and right_word


def sha256_text(text: str, length: int = 20) -> str:
    return hashlib.sha256(text.encode("utf-8", errors="replace")).hexdigest()[:length]


def stable_id(prefix: str, *parts: object, length: int = 20) -> str:
    payload = "\x1f".join(str(part or "") for part in parts)
    return f"{prefix}:{sha256_text(payload, length)}"


def split_top_level(
    tokens: Sequence[Token],
    delimiter: str = ",",
) -> List[List[Token]]:
    result: List[List[Token]] = []
    current: List[Token] = []
    depth = {"(": 0, "[": 0, "{": 0}
    closing = {")": "(", "]": "[", "}": "{"}
    for token in tokens:
        value = token.value
        if value in depth:
            depth[value] += 1
        elif value in closing and depth[closing[value]] > 0:
            depth[closing[value]] -= 1
        if value == delimiter and all(level == 0 for level in depth.values()):
            result.append(current)
            current = []
        else:
            current.append(token)
    result.append(current)
    return result


def source_slice(source: str, tokens: Sequence[Token]) -> str:
    if not tokens:
        return ""
    return source[tokens[0].start : tokens[-1].end]


def token_index_at_or_after(tokens: Sequence[Token], offset: int) -> int:
    starts = [token.start for token in tokens]
    return bisect_right(starts, offset - 1)


def is_identifier(token: Token) -> bool:
    return token.kind == "IDENT"


def is_control_keyword(value: str) -> bool:
    return value in _CONTROL_KEYWORDS


def is_keyword(value: str) -> bool:
    return value in _C_KEYWORDS


def strip_outer_parentheses(tokens: Sequence[Token]) -> List[Token]:
    value = list(tokens)
    while len(value) >= 2 and value[0].value == "(" and value[-1].value == ")":
        pairs, diagnostics = build_matching_pairs(value)
        if diagnostics or pairs.get(0) != len(value) - 1:
            break
        value = value[1:-1]
    return value

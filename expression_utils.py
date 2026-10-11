"""Token-aware expression utilities used by Stage B.1.

The functions deliberately avoid textual ``str.replace`` so formal parameters,
field names and longer identifiers cannot be confused.  They do not claim full
C typing or simplification; every transformation remains provenance-labelled.
"""
from __future__ import annotations

import re
from typing import Dict, Iterable, List, Mapping, Sequence, Set, Tuple

from c_lexer import CLexer, normalize_tokens, significant_tokens


def expression_tokens(expression: str):
    return significant_tokens(CLexer(expression).tokenize(include_comments=False))


def identifiers(expression: str) -> List[str]:
    return [token.value for token in expression_tokens(expression) if token.kind == "IDENT"]


def identifier_set(expression: str) -> Set[str]:
    return set(identifiers(expression))


def is_simple_expression(expression: str) -> bool:
    tokens = expression_tokens(expression)
    if not tokens:
        return False
    if len(tokens) == 1 and tokens[0].kind in {"IDENT", "NUMBER"}:
        return True
    # Member, dereference and subscript chains can be safely substituted without
    # changing precedence when enclosed by the caller.
    return all(token.value not in {",", "?", ":", "=", "+=", "-=", "&&", "||"} for token in tokens)


def parenthesized(expression: str) -> str:
    value = expression.strip()
    if not value:
        return value
    if is_wrapped(value):
        return value
    return f"({value})"


def is_wrapped(expression: str) -> bool:
    tokens = expression_tokens(expression)
    if len(tokens) < 2 or tokens[0].value != "(" or tokens[-1].value != ")":
        return False
    depth = 0
    for index, token in enumerate(tokens):
        if token.value == "(":
            depth += 1
        elif token.value == ")":
            depth -= 1
            if depth == 0 and index != len(tokens) - 1:
                return False
    return depth == 0


def substitute_identifiers(expression: str, mapping: Mapping[str, str]) -> Tuple[str, List[str]]:
    """Substitute identifiers and return ``(normalized_expression, replaced)``.

    Replacements are parenthesized unless they are a single identifier/number.
    Member names following ``.`` or ``->`` are never substituted.
    """
    tokens = expression_tokens(expression)
    if not tokens or not mapping:
        return normalize_tokens(tokens), []
    pieces: List[str] = []
    replaced: List[str] = []
    previous_value = ""
    previous_previous_value = ""
    for token in tokens:
        value = token.value
        is_member_name = previous_value == "->" or (previous_value == "." and not previous_previous_value.endswith("."))
        if (
            token.kind == "IDENT"
            and value in mapping
            and not is_member_name
        ):
            actual = str(mapping[value]).strip()
            if actual:
                value = actual if len(expression_tokens(actual)) == 1 else parenthesized(actual)
                replaced.append(token.value)
        if pieces and _needs_space(pieces[-1], value):
            pieces.append(" ")
        pieces.append(value)
        previous_previous_value, previous_value = previous_value, token.value
    return "".join(pieces).strip(), list(dict.fromkeys(replaced))


def _needs_space(left: str, right: str) -> bool:
    if not left or not right:
        return False
    left_word = left[-1].isalnum() or left[-1] in "_$"
    right_word = right[0].isalnum() or right[0] in "_$"
    return left_word and right_word


def syntactically_balanced(expression: str) -> bool:
    stack: List[str] = []
    matching = {")": "(", "]": "[", "}": "{"}
    for token in expression_tokens(expression):
        if token.value in {"(", "[", "{"}:
            stack.append(token.value)
        elif token.value in matching:
            if not stack or stack.pop() != matching[token.value]:
                return False
    return not stack


def malformed_expression_reason(expression: str) -> str:
    value = expression.strip()
    if not value:
        return "EMPTY"
    if not syntactically_balanced(value):
        return "UNBALANCED_DELIMITERS"
    if re.search(r"(?:->|\.|\+|-|\*|/|%|&&|\|\||==|!=|<=|>=|<|>)\s*$", value):
        return "TRAILING_OPERATOR"
    if re.match(r"^[\)\]\}]", value):
        return "LEADING_CLOSING_DELIMITER"
    return ""


def normalize_actual_map(formals: Sequence[Mapping[str, object]], arguments: Sequence[str]) -> Dict[str, str]:
    result: Dict[str, str] = {}
    for parameter, argument in zip(formals, arguments):
        name = str(parameter.get("name", ""))
        if name:
            result[name] = str(argument)
    return result


def replace_local_indices_with_wildcard(expression: str, local_names: Iterable[str]) -> Tuple[str, List[str]]:
    """Remove callee-local names from exported effects conservatively.

    Array indices containing a local name are replaced by ``*``.  Local names in
    other positions make the expression unsuitable for caller-visible effects.
    """
    local = set(local_names)
    tokens = expression_tokens(expression)
    if not tokens or not local:
        return normalize_tokens(tokens), []
    removed: List[str] = []
    output: List[str] = []
    index = 0
    while index < len(tokens):
        token = tokens[index]
        if token.value == "[":
            depth = 1
            cursor = index + 1
            inside = []
            while cursor < len(tokens) and depth:
                if tokens[cursor].value == "[":
                    depth += 1
                elif tokens[cursor].value == "]":
                    depth -= 1
                    if depth == 0:
                        break
                inside.append(tokens[cursor])
                cursor += 1
            names = {item.value for item in inside if item.kind == "IDENT"}
            if names & local:
                output.extend(["[", "*", "]"])
                removed.extend(sorted(names & local))
            else:
                output.extend(item.value for item in tokens[index:cursor + 1])
            index = cursor + 1
            continue
        if token.kind == "IDENT" and token.value in local:
            removed.append(token.value)
            return "", list(dict.fromkeys(removed))
        output.append(token.value)
        index += 1
    return "".join(output), list(dict.fromkeys(removed))

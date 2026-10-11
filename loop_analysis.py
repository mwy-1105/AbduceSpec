"""Boolean loop-guard parsing and progress-dimension extraction.

This module does not attempt a complete C expression type analysis.  It builds a
lossless Boolean skeleton (OR/AND/NOT/RELATION/ATOM), keeps opaque C atoms intact,
and derives progress dimensions only when a guard relation and a syntactic update
can be associated without guessing.
"""
from __future__ import annotations

import re
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

_RELATIONS = ("<=", ">=", "==", "!=", "<", ">")
_SIMPLE_LVALUE_TEXT = r"[A-Za-z_$][A-Za-z0-9_$]*(?:(?:->|\.)[A-Za-z_$][A-Za-z0-9_$]*|\[[^\]]+\])*"
_SIMPLE_LVALUE = re.compile(rf"^{_SIMPLE_LVALUE_TEXT}$")
_NEGATE_RELATION = {"<": ">=", "<=": ">", ">": "<=", ">=": "<", "==": "!=", "!=": "=="}
_FLIP_RELATION = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "==", "!=": "!="}


def _scan_top_level(expression: str, operators: Sequence[str]) -> List[Tuple[int, str]]:
    matches: List[Tuple[int, str]] = []
    paren = bracket = brace = 0
    quote = ""
    escaped = False
    i = 0
    while i < len(expression):
        char = expression[i]
        if quote:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == quote:
                quote = ""
            i += 1
            continue
        if char in {'"', "'"}:
            quote = char
            i += 1
            continue
        if char == "(": paren += 1
        elif char == ")" and paren: paren -= 1
        elif char == "[": bracket += 1
        elif char == "]" and bracket: bracket -= 1
        elif char == "{": brace += 1
        elif char == "}" and brace: brace -= 1
        if paren == bracket == brace == 0:
            operator = None
            for value in operators:
                if not expression.startswith(value, i):
                    continue
                # Do not confuse C member access or bit shifts with relations.
                if value == ">" and i > 0 and expression[i - 1] == "-":
                    continue
                if value in {"<", ">"} and (
                    (i > 0 and expression[i - 1] == value)
                    or (i + 1 < len(expression) and expression[i + 1] == value)
                ):
                    continue
                operator = value
                break
            if operator:
                matches.append((i, operator))
                i += len(operator)
                continue
        i += 1
    return matches


def _outer_parenthesized(expression: str) -> bool:
    text = expression.strip()
    if len(text) < 2 or text[0] != "(" or text[-1] != ")":
        return False
    depth = 0
    quote = ""
    escaped = False
    for index, char in enumerate(text):
        if quote:
            if escaped: escaped = False
            elif char == "\\": escaped = True
            elif char == quote: quote = ""
            continue
        if char in {'"', "'"}: quote = char
        elif char == "(": depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0 and index != len(text) - 1:
                return False
            if depth < 0:
                return False
    return depth == 0 and not quote


def _split(expression: str, operator: str) -> List[str]:
    positions = _scan_top_level(expression, (operator,))
    if not positions:
        return [expression.strip()]
    result: List[str] = []
    start = 0
    for index, value in positions:
        result.append(expression[start:index].strip())
        start = index + len(value)
    result.append(expression[start:].strip())
    return result


def parse_boolean_expression(expression: str) -> Dict[str, Any]:
    text = expression.strip()
    if not text:
        return {"node": "EMPTY", "expression": "", "complete": True}
    while _outer_parenthesized(text):
        text = text[1:-1].strip()
    parts = _split(text, "||")
    if len(parts) > 1:
        children = [parse_boolean_expression(part) for part in parts]
        return {"node": "OR", "children": children, "expression": expression.strip(), "complete": all(child.get("complete") for child in children)}
    parts = _split(text, "&&")
    if len(parts) > 1:
        children = [parse_boolean_expression(part) for part in parts]
        return {"node": "AND", "children": children, "expression": expression.strip(), "complete": all(child.get("complete") for child in children)}
    if text.startswith("!") and not text.startswith("!="):
        child = parse_boolean_expression(text[1:].strip())
        return {"node": "NOT", "child": child, "expression": expression.strip(), "complete": bool(child.get("complete"))}
    relations = _scan_top_level(text, _RELATIONS)
    if len(relations) == 1:
        index, operator = relations[0]
        left = text[:index].strip()
        right = text[index + len(operator):].strip()
        complete = bool(left and right)
        return {"node": "RELATION", "operator": operator, "left": left, "right": right, "expression": expression.strip(), "complete": complete}
    return {"node": "ATOM", "expression": text, "complete": True, "ambiguous_relation_count": len(relations)}


def relation_leaves(
    ast: Mapping[str, Any],
    path: Tuple[int, ...] = (),
    *,
    negated: bool = False,
) -> List[Dict[str, Any]]:
    node = str(ast.get("node", ""))
    if node == "RELATION":
        source_operator = str(ast.get("operator", ""))
        operator = _NEGATE_RELATION.get(source_operator, source_operator) if negated else source_operator
        return [{
            "path": list(path),
            "operator": operator,
            "source_operator": source_operator,
            "negated": negated,
            "left": ast.get("left", ""),
            "right": ast.get("right", ""),
            "expression": ast.get("expression", ""),
        }]
    if node in {"AND", "OR"}:
        result: List[Dict[str, Any]] = []
        for index, child in enumerate(ast.get("children", [])):
            result.extend(relation_leaves(child, path + (index,), negated=negated))
        return result
    if node == "NOT":
        return relation_leaves(ast.get("child", {}), path + (0,), negated=not negated)
    return []


def split_top_level_text(expression: str, delimiter: str = ",") -> List[str]:
    positions = _scan_top_level(expression, (delimiter,))
    if not positions:
        return [expression.strip()] if expression.strip() else []
    result: List[str] = []
    start = 0
    for index, value in positions:
        result.append(expression[start:index].strip())
        start = index + len(value)
    tail = expression[start:].strip()
    if tail or result:
        result.append(tail)
    return [item for item in result if item]


def _updates(expressions: Iterable[str], source: str) -> List[Dict[str, str]]:
    result: List[Dict[str, str]] = []
    lvalue = _SIMPLE_LVALUE_TEXT
    patterns = [
        (re.compile(rf"^(?:\+\+\s*(?P<v>{lvalue})|(?P<v2>{lvalue})\s*\+\+)$"), "INCREASE", "1"),
        (re.compile(rf"^(?:--\s*(?P<v>{lvalue})|(?P<v2>{lvalue})\s*--)$"), "DECREASE", "1"),
        (re.compile(rf"^(?P<v>{lvalue})\s*\+=\s*(?P<m>.+)$"), "INCREASE", "m"),
        (re.compile(rf"^(?P<v>{lvalue})\s*-=\s*(?P<m>.+)$"), "DECREASE", "m"),
        (re.compile(rf"^(?P<v>{lvalue})\s*=\s*(?P=v)\s*\+\s*(?P<m>.+)$"), "INCREASE", "m"),
        (re.compile(rf"^(?P<v>{lvalue})\s*=\s*(?P=v)\s*-\s*(?P<m>.+)$"), "DECREASE", "m"),
    ]
    for expression in expressions:
        compact = expression.strip().rstrip(";")
        for pattern, direction, magnitude_key in patterns:
            match = pattern.match(compact)
            if not match:
                continue
            variable = match.groupdict().get("v") or match.groupdict().get("v2") or ""
            magnitude = match.groupdict().get("m", "") if magnitude_key == "m" else magnitude_key
            result.append({
                "variable": variable,
                "step_expression": compact,
                "step_direction": direction,
                "step_magnitude": magnitude,
                "update_source": source,
            })
            break
    return result


def initializer_values(initializer: str) -> Dict[str, str]:
    result: Dict[str, str] = {}
    for part in split_top_level_text(initializer):
        match = re.search(rf"(?:^|\s)({_SIMPLE_LVALUE_TEXT})\s*=\s*(.+)$", part)
        if match:
            result[match.group(1)] = match.group(2).strip()
    return result


def extract_progress_dimensions(
    ast: Mapping[str, Any], initializer: str, step: str, body_update_expressions: Sequence[str]
) -> List[Dict[str, Any]]:
    update_records = _updates(split_top_level_text(step), "FOR_STEP") + _updates(body_update_expressions, "LOOP_BODY")
    by_variable: Dict[str, List[Dict[str, str]]] = {}
    for update in update_records:
        by_variable.setdefault(update["variable"], []).append(update)
    initializers = initializer_values(initializer)
    dimensions: List[Dict[str, Any]] = []
    seen = set()
    for relation in relation_leaves(ast):
        left = str(relation["left"]).strip()
        right = str(relation["right"]).strip()
        candidates: List[Tuple[str, str, str]] = []
        if _SIMPLE_LVALUE.fullmatch(left) and left in by_variable:
            candidates.append((left, right, "LEFT"))
        if _SIMPLE_LVALUE.fullmatch(right) and right in by_variable:
            candidates.append((right, left, "RIGHT"))
        for variable, bound, side in candidates:
            for update in by_variable[variable]:
                key = (tuple(relation["path"]), variable, update["step_expression"])
                if key in seen:
                    continue
                seen.add(key)
                dimensions.append({
                    "variable": variable,
                    "guard_relation": (
                        relation["operator"]
                        if side == "LEFT" else _FLIP_RELATION.get(str(relation["operator"]), str(relation["operator"]))
                    ),
                    "source_guard_relation": relation.get("source_operator", relation["operator"]),
                    "guard_negated": bool(relation.get("negated", False)),
                    "bound_expression": bound,
                    "variable_side": side,
                    "guard_expression": relation["expression"],
                    "guard_path": relation["path"],
                    "initializer_expression": initializers.get(variable, ""),
                    **update,
                    "confidence": "HIGH" if update["update_source"] == "FOR_STEP" else "MEDIUM",
                })
    dimensions.sort(key=lambda item: (item["guard_path"], item["variable"], item["step_expression"]))
    return dimensions

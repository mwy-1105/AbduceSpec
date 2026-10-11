"""Generic interface-closure helpers for AbduceSpec Stage D.

The helpers in this module are deliberately syntax/evidence driven.  They do
not inspect benchmark names or oracle specifications.  Their purpose is to
close recurring representation gaps between C source semantics and public ACSL
interfaces while retaining a fail-closed boundary when the source structure is
ambiguous.
"""
from __future__ import annotations

import copy
import itertools
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

from stage_d_types import CType, FunctionTypeContext, TypeEnvironment
from stage_d_utils import canonical_json
from typed_acsl_ir import clone_ast, node, node_type, render_expression


def _unwrap(expression: Mapping[str, Any]) -> Mapping[str, Any]:
    current = expression
    while current.get("node") == "PAREN":
        current = current.get("expression", {})
    return current


def _comparison_literal(expression: Mapping[str, Any], polarity: bool = True) -> Optional[Tuple[str, bool]]:
    current = _unwrap(expression)
    if current.get("node") == "UNARY" and current.get("operator") == "!":
        return _comparison_literal(current.get("operand", {}), not polarity)
    if current.get("node") == "BINARY" and current.get("operator") in {"==", "!=", "<", "<=", ">", ">="}:
        op = str(current.get("operator"))
        left = render_expression(current.get("left", {}))
        right = render_expression(current.get("right", {}))
        if op in {"==", "!="}:
            key = f"EQ:{left}:{right}"
            truth = op == "=="
        elif op in {"<", ">="}:
            key = f"LT:{left}:{right}"
            truth = op == "<"
        else:
            # a > b  <=> b < a; a <= b is its complement.
            key = f"LT:{right}:{left}"
            truth = op == ">"
        return key, truth if polarity else not truth
    text = render_expression(current)
    if not text:
        return None
    return f"ATOM:{text}", polarity


def guard_cube(expression: Mapping[str, Any], polarity: bool = True) -> Optional[Dict[str, bool]]:
    """Convert a conjunction guard into a Boolean cube.

    Only conjunction/negation/comparison structure is interpreted.  Disjunction
    remains fail-closed because a single path predicate containing ``||`` need
    not identify one control-flow partition leaf.
    """
    current = _unwrap(expression)
    if current.get("node") == "UNARY" and current.get("operator") == "!":
        return guard_cube(current.get("operand", {}), not polarity)
    if current.get("node") == "BINARY" and current.get("operator") == "&&" and polarity:
        left = guard_cube(current.get("left", {}), True)
        right = guard_cube(current.get("right", {}), True)
        if left is None or right is None:
            return None
        result = dict(left)
        for key, value in right.items():
            if key in result and result[key] != value:
                return None
            result[key] = value
        return result
    if current.get("node") == "BINARY" and current.get("operator") == "||":
        return None
    literal = _comparison_literal(current, polarity)
    return {literal[0]: literal[1]} if literal else None



def _flatten_guard_conjunction(expression: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    current = _unwrap(expression)
    if current.get("node") == "BINARY" and current.get("operator") == "&&":
        return _flatten_guard_conjunction(current.get("left", {})) + _flatten_guard_conjunction(current.get("right", {}))
    return [current]


def _resolve_equality_default_partition(
    alternatives: Sequence[Tuple[Mapping[str, Any], Mapping[str, Any]]],
) -> Optional[Dict[str, Any]]:
    """Recognize a C switch/else-if equality partition over one discriminator.

    Typical Stage-B switch guards are ``x == A``, ``x == B`` and
    ``x != A && x != B``.  Treating equality atoms as independent Booleans
    incorrectly admits the impossible valuation ``x==A && x==B``.  This helper
    uses only equality semantics and exact rendered expressions to prove that
    the case guards plus one default guard are mutually exclusive/exhaustive.
    """
    parsed: List[List[Tuple[str, str, str, Mapping[str, Any]]]] = []
    all_literals: List[Tuple[str, str, str, Mapping[str, Any]]] = []
    for guard, _value in alternatives:
        terms: List[Tuple[str, str, str, Mapping[str, Any]]] = []
        for atom in _flatten_guard_conjunction(guard):
            atom = _unwrap(atom)
            if atom.get("node") != "BINARY" or atom.get("operator") not in {"==", "!="}:
                return None
            left = render_expression(atom.get("left", {}))
            right = render_expression(atom.get("right", {}))
            if not left or not right or left == right:
                return None
            term = (str(atom.get("operator")), left, right, atom)
            terms.append(term)
            all_literals.append(term)
        if not terms:
            return None
        parsed.append(terms)

    # The discriminator must occur on one side of every equality/inequality.
    common: Optional[set[str]] = None
    for _op, left, right, _atom in all_literals:
        sides = {left, right}
        common = sides if common is None else common & sides
    if not common or len(common) != 1:
        return None
    discriminator = next(iter(common))

    case_values: List[str] = []
    case_items: List[Tuple[Mapping[str, Any], Mapping[str, Any], str]] = []
    default_item: Optional[Tuple[Mapping[str, Any], Mapping[str, Any], set[str]]] = None
    for (guard, value), terms in zip(alternatives, parsed):
        normalized: List[Tuple[str, str]] = []
        for op, left, right, _atom in terms:
            other = right if left == discriminator else left if right == discriminator else ""
            if not other:
                return None
            normalized.append((op, other))
        if len(normalized) == 1 and normalized[0][0] == "==":
            case_value = normalized[0][1]
            if case_value in case_values:
                return None
            case_values.append(case_value)
            case_items.append((guard, value, case_value))
        elif all(op == "!=" for op, _other in normalized):
            if default_item is not None:
                return None
            default_item = (guard, value, {other for _op, other in normalized})
        else:
            return None
    if default_item is None or not case_items:
        return None
    if default_item[2] != set(case_values):
        return None

    # Cases are mutually exclusive by equality to distinct values; the default
    # excludes exactly all case values, so the partition is exhaustive.
    result = clone_ast(default_item[1])
    for guard, value, _case_value in reversed(case_items):
        result = node(
            "CONDITIONAL",
            node_type(value),
            condition=clone_ast(guard),
            then_expression=clone_ast(value),
            else_expression=result,
        )
    return result


def resolve_guard_partition(
    alternatives: Sequence[Tuple[Mapping[str, Any], Mapping[str, Any]]],
    *,
    max_atoms: int = 10,
    max_alternatives: int = 12,
) -> Optional[Dict[str, Any]]:
    """Resolve mutually exclusive, exhaustive guarded assignments.

    Stage B path predicates commonly encode an if/else-if/else decision tree as
    cubes such as ``g1``, ``!g1 && g2``, ``!g1 && !g2``.  D3.4 only recognized
    a two-way complement.  This routine proves partition completeness by a
    bounded Boolean enumeration over the syntactic atoms.  If overlap,
    incompleteness, or excessive complexity is observed it returns ``None``.
    """
    if not alternatives or len(alternatives) > max_alternatives:
        return None

    equality_partition = _resolve_equality_default_partition(alternatives)
    if equality_partition is not None:
        return equality_partition

    cubes: List[Dict[str, bool]] = []
    for guard, _value in alternatives:
        cube = guard_cube(guard)
        if cube is None:
            return None
        cubes.append(cube)
    atoms = sorted({key for cube in cubes for key in cube})
    if len(atoms) > max_atoms:
        return None

    def matches(cube: Mapping[str, bool], valuation: Mapping[str, bool]) -> bool:
        return all(valuation.get(k) == v for k, v in cube.items())

    for bits in itertools.product((False, True), repeat=len(atoms)):
        valuation = dict(zip(atoms, bits))
        hits = [index for index, cube in enumerate(cubes) if matches(cube, valuation)]
        if len(hits) != 1:
            return None

    # Since exactly one guard holds for every valuation, source order is not
    # semantically relevant.  Still retain source order in the emitted nested
    # conditional for deterministic provenance/debugging.
    result = clone_ast(alternatives[-1][1])
    for guard, value in reversed(alternatives[:-1]):
        result = node(
            "CONDITIONAL",
            node_type(value),
            condition=clone_ast(guard),
            then_expression=clone_ast(value),
            else_expression=result,
        )
    return result


def syntactic_tautology(expression: Mapping[str, Any]) -> bool:
    """Recognize only indisputable AST-level tautologies.

    This filter is intentionally much narrower than logical simplification.  It
    removes candidates such as ``x == x``, ``1 == 1`` and quantified copies of
    the same tautology, which cannot contribute to specification recall but can
    reduce legacy precision.
    """
    current = _unwrap(expression)
    kind = current.get("node")
    if kind == "BOOLEAN_LITERAL":
        return bool(current.get("value"))
    if kind == "LITERAL" and str(current.get("text", "")).strip() in {"1", "1u", "1U"}:
        return True
    if kind == "BINARY":
        op = str(current.get("operator", ""))
        left = current.get("left", {})
        right = current.get("right", {})
        if op in {"==", "<==>"} and canonical_json(left) == canonical_json(right):
            return True
        if op == "==>" and syntactic_tautology(right):
            return True
        if op == "==>" and canonical_json(left) == canonical_json(right):
            return True
    if kind == "QUANTIFIER":
        return syntactic_tautology(current.get("body", {}))
    if kind == "PAREN":
        return syntactic_tautology(current.get("expression", {}))
    return False


def normalize_declared_lvalue_target(text: str) -> str:
    """Strip a declaration prefix from one assignment target when unambiguous."""
    value = str(text or "").strip()
    if not value or any(token in value for token in ("[", "]", ".", "->", "(", ")")):
        return value
    # Ordinary lvalues are already fine.
    if re.fullmatch(r"\*?\s*[A-Za-z_][A-Za-z0-9_]*", value):
        return value
    match = re.fullmatch(
        r"(?:[A-Za-z_][A-Za-z0-9_]*\s+|\*\s*)+([A-Za-z_][A-Za-z0-9_]*)",
        value,
    )
    return match.group(1) if match else value


def _split_top_level(text: str) -> List[str]:
    parts: List[str] = []
    start = 0
    depth = 0
    quote = ""
    escape = False
    for index, ch in enumerate(str(text or "")):
        if quote:
            if escape:
                escape = False
            elif ch == "\\":
                escape = True
            elif ch == quote:
                quote = ""
            continue
        if ch in {'"', "'"}:
            quote = ch
            continue
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            parts.append(text[start:index].strip())
            start = index + 1
    parts.append(text[start:].strip())
    return [x for x in parts if x]


def _aggregate_name(ctype: CType) -> str:
    current = ctype.dereference() if ctype.is_pointer else ctype
    if current.aggregate_name:
        return current.aggregate_name
    if current.base.startswith("struct ") or current.base.startswith("union "):
        return current.base.split(None, 1)[1]
    return ""


def compound_literal_field_texts(
    text: str,
    return_type: CType,
    env: TypeEnvironment,
) -> Optional[List[Tuple[str, str]]]:
    """Project one complete C aggregate compound literal to field RHS text.

    Only a single, complete top-level aggregate initializer is handled.  Mixed
    designated/positional forms, unions, incomplete positional lists and nested
    braced subaggregates remain fail-closed.
    """
    value = str(text or "").strip()
    match = re.fullmatch(r"\(\s*([^(){}]+?)\s*\)\s*\{(.*)\}", value, flags=re.S)
    if not match:
        return None
    type_text, body = match.group(1).strip(), match.group(2).strip()
    aggregate = _aggregate_name(return_type)
    fields = env.aggregates.get(aggregate, {}) if aggregate else {}
    if not fields or return_type.base.startswith("union "):
        return None
    try:
        literal_type = env.parse_type(type_text)
    except Exception:
        return None
    literal_aggregate = _aggregate_name(literal_type)
    if literal_aggregate and aggregate and literal_aggregate != aggregate:
        return None
    items = _split_top_level(body)
    if not items:
        return None
    designated = [re.fullmatch(r"\.\s*([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)", item, flags=re.S) for item in items]
    if all(designated):
        result: List[Tuple[str, str]] = []
        seen = set()
        for m in designated:
            assert m is not None
            field = m.group(1)
            if field not in fields or field in seen:
                return None
            seen.add(field)
            result.append((field, m.group(2).strip()))
        # A partial designated initializer also zero-initializes omitted fields,
        # but encoding typed zero/null for every C field category is intentionally
        # left to a later extension.  Require completeness here.
        return result if seen == set(fields) else None
    if any(designated) or len(items) != len(fields):
        return None
    return list(zip(fields.keys(), items))


def recover_preloop_initializer(
    source_excerpt: str,
    *,
    function_original_line: int,
    loop_original_line: int,
    variable: str,
) -> str:
    """Recover the nearest same-brace-depth scalar assignment before a loop."""
    if not variable or function_original_line <= 0 or loop_original_line <= function_original_line:
        return ""
    lines = str(source_excerpt or "").splitlines()
    relative = loop_original_line - function_original_line
    if relative < 0 or relative > len(lines):
        return ""
    depth = 0
    records: List[Tuple[int, int, str]] = []
    # Line-oriented, deliberately rejecting statements that contain control
    # keywords; this is a typing/projection aid, not a C parser.
    assignment = re.compile(
        rf"(?:^|;)\s*(?:[A-Za-z_][A-Za-z0-9_]*(?:\s+[A-Za-z_][A-Za-z0-9_]*)*\s+)?(?:\*\s*)?{re.escape(variable)}\s*=\s*([^;]+);"
    )
    for index, raw in enumerate(lines[:relative]):
        line = re.sub(r"//.*$", "", raw)
        depth_before = depth
        for match in assignment.finditer(line):
            if not re.search(r"\b(?:if|for|while|switch)\b", line[:match.start()]):
                records.append((index, depth_before, match.group(1).strip()))
        depth += line.count("{") - line.count("}")
    if not records:
        return ""
    target_depth = depth
    candidates = [item for item in records if item[1] == target_depth]
    return candidates[-1][2] if candidates else ""

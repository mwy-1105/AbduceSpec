"""Literal-aware predicate utilities for Stage C proof-demand extraction.

The module is intentionally descriptive rather than deductive.  It preserves
source predicates, produces deterministic structural shapes, identifies
program symbols without confusing C literal suffixes for identifiers, and
supports conservative caller-to-interface projection.
"""
from __future__ import annotations

import hashlib
import re
from typing import Dict, Iterable, List, Mapping, Sequence, Set, Tuple

# ACSL has two lexically distinct namespaces. Some words are ordinary
# annotation/logic keywords when written bare, while built-ins such as
# ``\\result`` and ``\\old`` are special only when introduced by a
# backslash. Treating ``result``/``old``/``valid`` as bare reserved words
# silently drops perfectly legal C identifiers with those names.
_ACSL_PLAIN_RESERVED = {
    "assert", "check", "requires", "ensures", "assigns", "terminates",
    "decreases", "loop", "invariant", "variant", "behavior", "complete",
    "disjoint", "integer", "real", "boolean",
    "true", "false", "from",
}
_ACSL_BACKSLASH_BUILTINS = {
    "forall", "exists", "result", "old", "at", "valid", "valid_read",
    "separated", "initialized", "fresh", "null", "nothing", "union", "inter",
}
_C_KEYWORDS = {
    "auto", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "float", "for", "goto", "if", "inline",
    "int", "long", "register", "restrict", "return", "short", "signed", "sizeof",
    "static", "struct", "switch", "typedef", "union", "unsigned", "void", "volatile",
    "while", "_Bool", "_Complex", "_Atomic", "_Generic", "_Alignof", "_Alignas",
}
_PREFIX_PATTERNS = (
    r"^\s*assert\s+(?:[A-Za-z_$][A-Za-z0-9_$]*\s*:\s*)?",
    r"^\s*check\s+(?:[A-Za-z_$][A-Za-z0-9_$]*\s*:\s*)?",
    r"^\s*loop\s+invariant\s+",
    r"^\s*loop\s+assigns\s+",
    r"^\s*loop\s+variant\s+",
    r"^\s*(?:requires|ensures|assigns|terminates|decreases)\s+",
)

_IDENTIFIER_RE = re.compile(r"[A-Za-z_$][A-Za-z0-9_$]*")
# Order matters: hexadecimal floating constants must precede hexadecimal ints.
_LITERAL_RE = re.compile(
    r'''(?x)
    (?P<string>"(?:\\.|[^"\\])*")
  | (?P<char>'(?:\\.|[^'\\])*')
  | (?P<hexfloat>
        0[xX](?:(?:[0-9A-Fa-f]+(?:\.[0-9A-Fa-f]*)?)|(?:\.[0-9A-Fa-f]+))
        [pP][+\-]?\d+[fFlL]?
    )
  | (?P<decfloat>
        (?:(?:\d+\.\d*)|(?:\.\d+))(?:[eE][+\-]?\d+)?[fFlL]?
      | \d+[eE][+\-]?\d+[fFlL]?
    )
  | (?P<hexint>0[xX][0-9A-Fa-f]+[uUlL]*)
  | (?P<binint>0[bB][01]+[uUlL]*)
  | (?P<octint>0[0-7]+[uUlL]*)
  | (?P<decint>\d+[uUlL]*)
    ''')


def stable_hash(*parts: object, prefix: str = "") -> str:
    payload = "\x1f".join(str(part) for part in parts)
    digest = hashlib.sha256(payload.encode("utf-8", errors="replace")).hexdigest()[:20]
    return f"{prefix}{digest}"


def strip_clause_prefix(text: str) -> str:
    value = str(text or "").strip().rstrip(";").strip()
    for pattern in _PREFIX_PATTERNS:
        updated = re.sub(pattern, "", value, count=1, flags=re.IGNORECASE)
        if updated != value:
            value = updated.strip()
            break
    return value


def normalize_predicate(text: str) -> str:
    """Normalize spacing without algebraic or type-changing rewriting."""
    value = strip_clause_prefix(text)
    value = value.replace("\r", " ").replace("\n", " ")
    value = re.sub(r"\s+", " ", value).strip()
    value = re.sub(r"\s*\.\.\s*", "..", value)
    value = re.sub(r"\s*(->|==>|<==>|&&|\|\||==|!=|<=|>=|[+\-*/%<>=?:,;()\[\]{}])\s*", r"\1", value)
    value = re.sub(r"(?<=[A-Za-z0-9_$]) (?=[A-Za-z0-9_$])", " ", value)
    value = re.sub(r"\(([A-Za-z_$][A-Za-z0-9_$]*)\)->", r"\1->", value)
    value = re.sub(r"\(([A-Za-z_$][A-Za-z0-9_$]*)\)\.", r"\1.", value)
    return value.strip()


def _balanced_outer_parentheses(value: str) -> bool:
    if len(value) < 2 or value[0] != "(" or value[-1] != ")":
        return False
    depth = 0
    escaped = False
    quote = ""
    for index, char in enumerate(value):
        if quote:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == quote:
                quote = ""
            continue
        if char in {'"', "'"}:
            quote = char
            continue
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0 and index != len(value) - 1:
                return False
            if depth < 0:
                return False
    return depth == 0 and not quote


def unwrap_parentheses(text: str) -> str:
    value = normalize_predicate(text)
    while _balanced_outer_parentheses(value):
        value = value[1:-1].strip()
    return value


def split_top_level(text: str, operators: Sequence[str]) -> List[Tuple[str, str]]:
    """Split into ``[(segment, following_operator), ...]`` at depth zero."""
    value = normalize_predicate(text)
    if not value:
        return []
    ordered = sorted(set(operators), key=len, reverse=True)
    result: List[Tuple[str, str]] = []
    start = 0
    index = 0
    paren = bracket = brace = 0
    quote = ""
    escaped = False
    while index < len(value):
        char = value[index]
        if quote:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == quote:
                quote = ""
            index += 1
            continue
        if char in {'"', "'"}:
            quote = char
            index += 1
            continue
        if char == "(": paren += 1
        elif char == ")": paren = max(0, paren - 1)
        elif char == "[": bracket += 1
        elif char == "]": bracket = max(0, bracket - 1)
        elif char == "{": brace += 1
        elif char == "}": brace = max(0, brace - 1)
        if paren == bracket == brace == 0:
            matched = next((op for op in ordered if value.startswith(op, index)), "")
            if matched:
                result.append((value[start:index].strip(), matched))
                index += len(matched)
                start = index
                continue
        index += 1
    result.append((value[start:].strip(), ""))
    return result


def predicate_atoms(text: str, max_atoms: int = 64) -> List[str]:
    """Return top-level conjuncts; alternatives and implications stay atomic."""
    root = unwrap_parentheses(text)
    if not root:
        return []
    parts = split_top_level(root, ("&&",))
    atoms: List[str] = []
    for segment, _ in parts:
        segment = unwrap_parentheses(segment)
        if segment:
            atoms.append(segment)
        if len(atoms) >= max_atoms:
            break
    return atoms or [root]


def literal_occurrences(text: str) -> List[Tuple[str, str, int, int]]:
    value = normalize_predicate(text)
    return [(m.lastgroup or "literal", m.group(0), m.start(), m.end()) for m in _LITERAL_RE.finditer(value)]


def _inside_spans(position: int, spans: Sequence[Tuple[int, int]]) -> bool:
    return any(start <= position < end for start, end in spans)


def identifier_occurrences(text: str) -> List[Tuple[str, int, int]]:
    value = normalize_predicate(text)
    literal_spans = [(start, end) for _, _, start, end in literal_occurrences(value)]
    return [
        (m.group(0), m.start(), m.end())
        for m in _IDENTIFIER_RE.finditer(value)
        if not _inside_spans(m.start(), literal_spans)
    ]


def identifier_roots(text: str) -> List[str]:
    value = normalize_predicate(text)
    roots: List[str] = []
    for name, start, end in identifier_occurrences(value):
        lower = name.lower().lstrip("$")
        if lower in _ACSL_PLAIN_RESERVED or name in _C_KEYWORDS:
            continue
        prefix = value[max(0, start - 2):start]
        if prefix.endswith("->") or prefix.endswith("."):
            continue
        if start > 0 and value[start - 1] == "\\":
            continue
        # Function and logic-function designators are not data roots.
        tail = value[end:].lstrip()
        if tail.startswith("("):
            continue
        if name not in roots:
            roots.append(name)
    return roots


def _zero_literal_pattern() -> str:
    return r"(?:[+\-]?0+(?:\.0*)?(?:[eE][+\-]?0+)?[fFlLuU]*)"


def has_order_relation_operator(text: str) -> bool:
    """Return whether *text* contains a genuine ordering relation operator.

    This scanner is intentionally operator-aware instead of using a bare
    ``[<>]`` regular expression.  In particular, C/ACSL expressions may contain
    member access (``->``), shifts (``<<``/``>>``), implications (``==>``) and
    equivalence (``<==>``).  None of those is an ordering relation.

    The function is descriptive only: it does not parse or prove the predicate.
    It merely distinguishes lexical operator roles while respecting quoted
    string/character literals.
    """
    value = normalize_predicate(text)
    index = 0
    quote = ""
    escaped = False
    while index < len(value):
        char = value[index]
        if quote:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == quote:
                quote = ""
            index += 1
            continue
        if char in {'"', "'"}:
            quote = char
            index += 1
            continue

        # Longest non-order operators first.  This prevents a constituent '<'
        # or '>' character from being misinterpreted as a relation.
        if value.startswith("<==>", index):
            index += 4
            continue
        if value.startswith("==>", index):
            index += 3
            continue
        if value.startswith("->", index) or value.startswith("<<", index) or value.startswith(">>", index):
            index += 2
            continue

        if value.startswith("<=", index) or value.startswith(">=", index):
            return True
        if char in {"<", ">"}:
            return True
        index += 1
    return False


def classify_atom(text: str) -> str:
    value = normalize_predicate(text)
    if not value:
        return "EMPTY"
    if "\\valid_read" in value: return "READ_VALIDITY"
    if "\\valid" in value: return "WRITE_VALIDITY"
    if "\\separated" in value: return "SEPARATION"
    if "\\initialized" in value: return "INITIALIZATION"
    if "\\fresh" in value: return "FRESHNESS"
    if "\\forall" in value or "\\exists" in value: return "QUANTIFIED"
    if "\\null" in value or re.search(r"(?:==|!=)NULL\b|\bNULL(?:==|!=)", value): return "NULLNESS"
    zero = _zero_literal_pattern()
    if re.search(rf"(?:==|!=){zero}(?![A-Za-z0-9_$])|(?<![A-Za-z0-9_$]){zero}(?:==|!=)", value):
        return "ZERO_EQUALITY"
    if "==>" in value or "<==>" in value: return "IMPLICATION"
    if "||" in value: return "DISJUNCTION"
    if "==" in value or "!=" in value: return "EQUALITY"
    if re.search(r"\[[^\]]*\.\.[^\]]*\]", value): return "MEMORY_RANGE"
    if has_order_relation_operator(value): return "ORDER"
    return "BOOLEAN_OR_RELATION"


def canonical_shape(text: str) -> str:
    """Create a deterministic literal-aware alpha-renamed predicate shape."""
    value = normalize_predicate(text)
    mapping: Dict[str, str] = {}
    next_id = 0
    output: List[str] = []
    cursor = 0
    while cursor < len(value):
        literal = _LITERAL_RE.match(value, cursor)
        if literal:
            kind = literal.lastgroup or "literal"
            output.append("$s" if kind == "string" else "$c" if kind == "char" else "$n")
            cursor = literal.end()
            continue
        ident = _IDENTIFIER_RE.match(value, cursor)
        if ident:
            name = ident.group(0)
            start = ident.start()
            end = ident.end()
            lower = name.lower().lstrip("$")
            prefix = value[max(0, start - 2):start]
            is_field = prefix.endswith("->") or prefix.endswith(".")
            is_builtin = (
                lower in _ACSL_PLAIN_RESERVED
                or name in _C_KEYWORDS
                or (
                    start > 0
                    and value[start - 1] == "\\"
                    and lower in _ACSL_BACKSLASH_BUILTINS
                )
            )
            is_call = value[end:].lstrip().startswith("(")
            if is_field or is_builtin or is_call:
                output.append(name)
            else:
                if name not in mapping:
                    mapping[name] = f"$v{next_id}"
                    next_id += 1
                output.append(mapping[name])
            cursor = end
            continue
        output.append(value[cursor])
        cursor += 1
    return "".join(output)


def substitute_identifier(text: str, name: str, replacement: str) -> Tuple[str, bool]:
    """Substitute a standalone non-member identifier conservatively."""
    value = normalize_predicate(text)
    if not name or not replacement:
        return value, False
    pattern = re.compile(rf"(?<![A-Za-z0-9_$]){re.escape(name)}(?![A-Za-z0-9_$])")
    pieces: List[str] = []
    cursor = 0
    changed = False
    literal_spans = [(start, end) for _, _, start, end in literal_occurrences(value)]
    for match in pattern.finditer(value):
        if _inside_spans(match.start(), literal_spans):
            continue
        prefix = value[max(0, match.start() - 2):match.start()]
        if prefix.endswith("->") or prefix.endswith(".") or (match.start() > 0 and value[match.start() - 1] == "\\"):
            continue
        pieces.append(value[cursor:match.start()])
        pieces.append(f"({normalize_predicate(replacement)})")
        cursor = match.end()
        changed = True
    if not changed:
        return value, False
    pieces.append(value[cursor:])
    return normalize_predicate("".join(pieces)), True


def substitute_expression(text: str, expression: str, replacement: str) -> Tuple[str, bool]:
    """Replace an exact normalized expression at syntactic token boundaries.

    This is a projection primitive, not an equivalence prover.  Quoted literals
    are never rewritten, a root identifier is not matched when it is merely a
    member name after ``.`` or ``->``, and replacement text is inserted
    literally so ACSL backslashes such as ``\result`` cannot be interpreted by
    Python's regular-expression replacement engine.
    """
    value = normalize_predicate(text)
    source = normalize_predicate(expression)
    target = normalize_predicate(replacement)
    if not value or not source or not target:
        return value, False
    pattern = re.compile(rf"(?<![A-Za-z0-9_$]){re.escape(source)}(?![A-Za-z0-9_$])")
    quoted_spans = [
        (start, end) for kind, _, start, end in literal_occurrences(value)
        if kind in {"string", "char"}
    ]
    source_starts_identifier = bool(_IDENTIFIER_RE.match(source, 0))
    pieces: List[str] = []
    cursor = 0
    changed = False
    for match in pattern.finditer(value):
        if _inside_spans(match.start(), quoted_spans):
            continue
        if source_starts_identifier:
            prefix = value[max(0, match.start() - 2):match.start()]
            if prefix.endswith("->") or prefix.endswith("."):
                continue
        pieces.append(value[cursor:match.start()])
        pieces.append(f"({target})")
        cursor = match.end()
        changed = True
    if not changed:
        return value, False
    pieces.append(value[cursor:])
    return normalize_predicate("".join(pieces)), True


def implication(path_predicates: Sequence[str], consequent: str) -> str:
    consequence = normalize_predicate(consequent)
    paths = [unwrap_parentheses(x) for x in path_predicates if normalize_predicate(x)]
    if not paths:
        return consequence
    antecedent = paths[0] if len(paths) == 1 else "&&".join(f"({x})" for x in paths)
    return normalize_predicate(f"({antecedent})==>({consequence})")


def expand_local_definitions(
    predicate: str,
    definitions: Mapping[str, str],
    *,
    max_depth: int = 12,
) -> Tuple[str, List[str]]:
    value = normalize_predicate(predicate)
    used: List[str] = []
    for _ in range(max_depth):
        changed = False
        for name in identifier_roots(value):
            replacement = definitions.get(name, "")
            if not replacement or name in identifier_roots(replacement):
                continue
            value, did_change = substitute_identifier(value, name, replacement)
            if did_change:
                changed = True
                if name not in used:
                    used.append(name)
        if not changed:
            break
    return value, used


def expressions_equivalent(left: str, right: str) -> bool:
    return unwrap_parentheses(left) == unwrap_parentheses(right)


def root_base(expression: str) -> str:
    roots = identifier_roots(expression)
    return roots[0] if roots else ""


def collect_shapes(atoms: Iterable[str]) -> List[str]:
    return [canonical_shape(atom) for atom in atoms if normalize_predicate(atom)]

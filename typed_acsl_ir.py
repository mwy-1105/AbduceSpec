"""Typed ACSL expression IR, parser, renderer, and static checks.

The parser deliberately accepts a conservative expression subset shared by C
and ACSL.  Unsupported constructs become explicit ``UNSUPPORTED`` nodes and
block a candidate instead of being emitted as plausible-looking text.
"""
from __future__ import annotations

from dataclasses import dataclass
import copy
import re
from typing import Any, Dict, Iterable, Iterator, List, Mapping, MutableMapping, Optional, Sequence, Tuple

from stage_d_types import CType, FunctionTypeContext, TypeEnvironment, bool_type, float_type, integer_type, unknown_type
from stage_d_utils import canonical_json, stable_hash, unique_preserve

_TOKEN_RE = re.compile(
    r'''(?x)
      (?P<WS>\s+)
    | (?P<ACSL>\\[A-Za-z_][A-Za-z0-9_]*)
    | (?P<HEX_FLOAT>0[xX](?:(?:[0-9A-Fa-f]+(?:\.[0-9A-Fa-f]*)?)|(?:\.[0-9A-Fa-f]+))[pP][+\-]?\d+[fFlL]?)
    | (?P<DEC_FLOAT>(?:(?:\d+\.\d*)|(?:\.\d+))(?:[eE][+\-]?\d+)?[fFlL]?|\d+[eE][+\-]?\d+[fFlL]?)
    | (?P<HEX_INT>0[xX][0-9A-Fa-f]+[uUlL]*)
    | (?P<BIN_INT>0[bB][01]+[uUlL]*)
    | (?P<OCT_INT>0[0-7]+[uUlL]*)
    | (?P<INT>\d+[uUlL]*)
    | (?P<STRING>"(?:\\.|[^"\\])*")
    | (?P<CHAR>'(?:\\.|[^'\\])*')
    | (?P<ID>[A-Za-z_$][A-Za-z0-9_$]*)
    | (?P<OP><==>|==>|->|&&|\|\||==|!=|<=|>=|<<|>>|\+\+|--|\.\.|[+\-*/%<>=!~&|^?:.,;()\[\]{}])
    | (?P<OTHER>.)
    '''
)

_BINARY_PRECEDENCE = {
    "<==>": 1,
    "==>": 2,
    "||": 3,
    "&&": 4,
    "|": 5,
    "^": 6,
    "&": 7,
    "==": 8, "!=": 8,
    "<": 9, "<=": 9, ">": 9, ">=": 9,
    "<<": 10, ">>": 10,
    "+": 11, "-": 11,
    "*": 12, "/": 12, "%": 12,
}
_RIGHT_ASSOC = {"==>", "<==>"}
_PREFIX_OPS = {"+", "-", "!", "~", "*", "&"}
_COMPARISONS = {"==", "!=", "<", "<=", ">", ">="}
_LOGICAL = {"&&", "||", "==>", "<==>"}
_ARITHMETIC = {"+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^"}


@dataclass(frozen=True)
class Token:
    kind: str
    text: str
    position: int


def tokenize(text: str) -> List[Token]:
    result: List[Token] = []
    for match in _TOKEN_RE.finditer(str(text or "")):
        kind = match.lastgroup or "OTHER"
        if kind == "WS":
            continue
        result.append(Token(kind=kind, text=match.group(0), position=match.start()))
    result.append(Token(kind="EOF", text="", position=len(str(text or ""))))
    return result


def type_dict(ctype: CType) -> Dict[str, Any]:
    return ctype.to_dict()


def node(kind: str, ctype: CType, **fields: Any) -> Dict[str, Any]:
    return {"node": kind, "type": type_dict(ctype), **fields}


def node_type(value: Mapping[str, Any]) -> CType:
    raw = value.get("type", {}) if isinstance(value, Mapping) else {}
    return CType(
        kind=str(raw.get("kind", "UNKNOWN")),
        spelling=str(raw.get("spelling", "<unknown>")),
        base=str(raw.get("base", "")),
        pointer_depth=int(raw.get("pointer_depth", 0) or 0),
        array_dimensions=tuple(str(x) for x in raw.get("array_dimensions", [])),
        qualifiers=tuple(str(x) for x in raw.get("qualifiers", [])),
        signedness=str(raw.get("signedness", "")),
        width=str(raw.get("width", "")),
        aggregate_name=str(raw.get("aggregate_name", "")),
        confidence=str(raw.get("confidence", "UNKNOWN")),
        const=bool(raw.get("const", False)),
    )


def literal_type(token: Token, env: TypeEnvironment) -> CType:
    if token.kind in {"DEC_FLOAT", "HEX_FLOAT"}:
        return float_type("float" if token.text.lower().endswith("f") else "double")
    if token.kind in {"HEX_INT", "BIN_INT", "OCT_INT", "INT"}:
        return integer_type("unsigned int" if re.search(r"[uU]", token.text) else "int")
    if token.kind == "CHAR":
        return integer_type("int")
    if token.kind == "STRING":
        return CType(kind="POINTER", spelling="const char*", base="char", pointer_depth=1, qualifiers=("const",), confidence="HIGH", const=True)
    return unknown_type(token.text)


def common_numeric_type(left: CType, right: CType) -> CType:
    if left.kind == "FLOAT" or right.kind == "FLOAT":
        if left.spelling == "double" or right.spelling == "double":
            return float_type("double", "MEDIUM")
        return float_type("float", "MEDIUM")
    if left.is_numeric and right.is_numeric:
        unsigned = left.signedness == "unsigned" or right.signedness == "unsigned"
        return integer_type("unsigned long" if unsigned else "long", "MEDIUM")
    return unknown_type(f"common({left.spelling},{right.spelling})")


class ExpressionParser:
    def __init__(self, text: str, context: FunctionTypeContext):
        self.text = str(text or "")
        self.tokens = tokenize(self.text)
        self.index = 0
        self.context = context
        self.errors: List[str] = []

    @property
    def current(self) -> Token:
        return self.tokens[self.index]

    def advance(self) -> Token:
        token = self.current
        if self.index < len(self.tokens) - 1:
            self.index += 1
        return token

    def accept(self, text: str) -> bool:
        if self.current.text == text:
            self.advance()
            return True
        return False

    def expect(self, text: str) -> bool:
        if self.accept(text):
            return True
        self.errors.append(f"expected {text!r} at {self.current.position}, got {self.current.text!r}")
        return False

    def parse(self) -> Dict[str, Any]:
        try:
            expression = self.parse_expression(0)
            if self.current.kind != "EOF":
                self.errors.append(f"trailing token {self.current.text!r} at {self.current.position}")
                return node("UNSUPPORTED", unknown_type(self.text), source=self.text, errors=list(self.errors))
            if self.errors:
                expression = copy.deepcopy(expression)
                expression.setdefault("diagnostics", []).extend(self.errors)
            return expression
        except Exception as exc:  # fail closed
            self.errors.append(f"parser exception: {type(exc).__name__}: {exc}")
            return node("UNSUPPORTED", unknown_type(self.text), source=self.text, errors=list(self.errors))

    def parse_expression(self, min_precedence: int) -> Dict[str, Any]:
        left = self.parse_prefix()
        left = self.parse_postfix(left)
        while True:
            token = self.current
            if token.text == "?" and min_precedence <= 2:
                self.advance()
                when_true = self.parse_expression(0)
                self.expect(":")
                when_false = self.parse_expression(2)
                result_type = common_numeric_type(node_type(when_true), node_type(when_false))
                if node_type(when_true).spelling == node_type(when_false).spelling:
                    result_type = node_type(when_true)
                left = node("CONDITIONAL", result_type, condition=left, then_expression=when_true, else_expression=when_false)
                continue
            precedence = _BINARY_PRECEDENCE.get(token.text)
            if precedence is None or precedence < min_precedence:
                break
            operator = self.advance().text
            next_min = precedence if operator in _RIGHT_ASSOC else precedence + 1
            right = self.parse_expression(next_min)
            left = self.make_binary(operator, left, right)
        return left

    def parse_prefix(self) -> Dict[str, Any]:
        token = self.current
        if token.text in _PREFIX_OPS:
            operator = self.advance().text
            operand = self.parse_expression(13)
            operand_type = node_type(operand)
            if operator == "!": result_type = bool_type()
            elif operator == "*": result_type = operand_type.dereference()
            elif operator == "&": result_type = operand_type.address_of()
            else: result_type = operand_type
            return node("UNARY", result_type, operator=operator, operand=operand)
        if token.text == "(":
            cast = self.try_parse_cast()
            if cast is not None:
                return cast
            self.advance()
            inner = self.parse_expression(0)
            self.expect(")")
            return node("PAREN", node_type(inner), expression=inner)
        if token.kind == "ACSL":
            name = self.advance().text
            if name in {"\\forall", "\\exists"}:
                # Conservative ACSL quantifier grammar: ``\forall integer k; P``
                # or a source-visible scalar C type followed by one bound name.
                type_tokens: List[str] = []
                while self.current.kind != "EOF" and self.current.text != ";":
                    if self.current.kind == "ID" and type_tokens:
                        # The final identifier before ';' is the bound variable.
                        lookahead = self.tokens[self.index + 1] if self.index + 1 < len(self.tokens) else Token("EOF", "", 0)
                        if lookahead.text == ";":
                            variable = self.advance().text
                            break
                    type_tokens.append(self.advance().text)
                else:
                    variable = ""
                if not variable or not self.expect(";"):
                    return node("UNSUPPORTED", unknown_type(name), source=self.text, errors=list(self.errors))
                type_text = " ".join(type_tokens).strip() or "integer"
                bound_type = integer_type("integer", "HIGH") if type_text == "integer" else self.context.env.parse_type(type_text)
                previous = self.context.symbols.get(variable)
                self.context.add_local(variable, bound_type)
                body = self.parse_expression(0)
                if previous is None:
                    self.context.symbols.pop(variable, None)
                else:
                    self.context.symbols[variable] = previous
                return node(
                    "QUANTIFIER", bool_type(), quantifier=name,
                    variable=variable, variable_type=bound_type.to_dict(), body=body,
                )
            if name == "\\result":
                return node("RESULT", self.context.return_type)
            if name in {"\\true", "\\false"}:
                return node("BOOLEAN_LITERAL", bool_type(), value=name == "\\true", text=name)
            if name == "\\null":
                return node("NULL", CType(kind="POINTER", spelling="void*", base="void", pointer_depth=1, confidence="HIGH"), text=name)
            if name in {"\\old", "\\at", "\\valid", "\\valid_read", "\\separated", "\\initialized", "\\fresh"}:
                if not self.accept("("):
                    self.errors.append(f"{name} requires parentheses")
                    return node("UNSUPPORTED", unknown_type(name), source=name)
                args = self.parse_arguments(")")
                if name == "\\old":
                    ctype = node_type(args[0]) if args else unknown_type(name)
                    return node("OLD", ctype, expression=args[0] if args else node("UNSUPPORTED", unknown_type(), source=""))
                return node("ACSL_PREDICATE", bool_type(), name=name, arguments=args)
            return node("LOGIC_SYMBOL", self.context.type_of(name.lstrip("\\")), name=name)
        if token.kind in {"DEC_FLOAT", "HEX_FLOAT", "HEX_INT", "BIN_INT", "OCT_INT", "INT", "STRING", "CHAR"}:
            self.advance()
            return node("LITERAL", literal_type(token, self.context.env), text=token.text, literal_kind=token.kind)
        if token.kind == "ID":
            self.advance()
            if token.text in {"true", "false"}:
                return node("BOOLEAN_LITERAL", bool_type(), value=token.text == "true", text=token.text)
            if token.text == "NULL":
                return node("NULL", CType(kind="POINTER", spelling="void*", base="void", pointer_depth=1, confidence="MEDIUM"), text="NULL")
            return node("SYMBOL", self.context.type_of(token.text), name=token.text)
        self.advance()
        self.errors.append(f"unsupported token {token.text!r} at {token.position}")
        return node("UNSUPPORTED", unknown_type(token.text), source=token.text)

    def try_parse_cast(self) -> Optional[Dict[str, Any]]:
        start = self.index
        if self.current.text != "(":
            return None
        depth = 0
        close = None
        for idx in range(start, len(self.tokens)):
            text = self.tokens[idx].text
            if text == "(": depth += 1
            elif text == ")":
                depth -= 1
                if depth == 0:
                    close = idx
                    break
            elif depth > 1:
                return None
        if close is None or close <= start + 1:
            return None
        inner = [token.text for token in self.tokens[start + 1:close]]
        if not self.context.env.is_type_name(inner):
            return None
        next_token = self.tokens[close + 1] if close + 1 < len(self.tokens) else Token("EOF", "", 0)
        if next_token.kind == "EOF" or next_token.text in {",", ")", "]", ":", ";"}:
            return None
        self.index = close + 1
        target = self.context.env.parse_type(" ".join(inner))
        expression = self.parse_expression(13)
        return node("CAST", target, target_type=target.to_dict(), expression=expression)

    def parse_postfix(self, left: Dict[str, Any]) -> Dict[str, Any]:
        while True:
            if self.accept("("):
                args = self.parse_arguments(")")
                function_name = left.get("name", "") if left.get("node") == "SYMBOL" else ""
                return_type = self.context.env.function_return_type(str(function_name)) if function_name else unknown_type("call")
                left = node("CALL", return_type, callee=left, arguments=args)
                continue
            if self.accept("["):
                if self.accept("]"):
                    index_expr = node("UNSUPPORTED", unknown_type("empty-index"), source="")
                else:
                    first = self.parse_expression(0)
                    if self.accept(".."):
                        second = self.parse_expression(0)
                        index_expr = node("RANGE", integer_type("integer", "MEDIUM"), lower=first, upper=second)
                    else:
                        index_expr = first
                    self.expect("]")
                left = node("INDEX", node_type(left).dereference(), base=left, index=index_expr)
                continue
            if self.current.text in {".", "->"}:
                operator = self.advance().text
                field = self.current
                if field.kind != "ID":
                    self.errors.append(f"expected field name at {field.position}")
                    return node("UNSUPPORTED", unknown_type("field"), source=self.text)
                self.advance()
                field_type = self.context.env.field_type(node_type(left), field.text)
                left = node("FIELD", field_type, base=left, field=field.text, access=operator)
                continue
            break
        return left

    def parse_arguments(self, closing: str) -> List[Dict[str, Any]]:
        args: List[Dict[str, Any]] = []
        if self.accept(closing):
            return args
        while self.current.kind != "EOF":
            args.append(self.parse_expression(0))
            if self.accept(closing):
                break
            if not self.expect(","):
                break
        return args

    def make_binary(self, operator: str, left: Dict[str, Any], right: Dict[str, Any]) -> Dict[str, Any]:
        left_type, right_type = node_type(left), node_type(right)
        if operator in _COMPARISONS or operator in _LOGICAL:
            result_type = bool_type()
        elif operator in {"+", "-"} and left_type.is_pointer and right_type.is_numeric:
            result_type = left_type
        elif operator == "-" and left_type.is_pointer and right_type.is_pointer:
            result_type = integer_type("ptrdiff_t", "MEDIUM")
        else:
            result_type = common_numeric_type(left_type, right_type)
        return node("BINARY", result_type, operator=operator, left=left, right=right)


def parse_expression(text: str, context: FunctionTypeContext) -> Dict[str, Any]:
    return ExpressionParser(text, context).parse()


def walk_ast(value: Mapping[str, Any]) -> Iterator[Mapping[str, Any]]:
    if not isinstance(value, Mapping) or "node" not in value:
        return
    yield value
    for key, child in value.items():
        if key in {"type", "target_type"}:
            continue
        if isinstance(child, Mapping) and "node" in child:
            yield from walk_ast(child)
        elif isinstance(child, list):
            for item in child:
                if isinstance(item, Mapping) and "node" in item:
                    yield from walk_ast(item)


def ast_size(value: Mapping[str, Any]) -> int:
    return sum(1 for _ in walk_ast(value))


def free_symbols(value: Mapping[str, Any]) -> List[str]:
    """Return free C/logic symbols, respecting ACSL quantifier binders."""
    result: List[str] = []

    def visit(current: Mapping[str, Any], bound: set[str]) -> None:
        if not isinstance(current, Mapping) or "node" not in current:
            return
        kind = str(current.get("node", ""))
        if kind == "SYMBOL":
            name = str(current.get("name", ""))
            if name and name not in bound and name not in result:
                result.append(name)
            return
        next_bound = set(bound)
        if kind == "QUANTIFIER":
            variable = str(current.get("variable", ""))
            if variable:
                next_bound.add(variable)
        for key, child in current.items():
            if key in {"type", "target_type", "variable_type"}:
                continue
            if isinstance(child, Mapping) and "node" in child:
                visit(child, next_bound)
            elif isinstance(child, list):
                for item in child:
                    if isinstance(item, Mapping) and "node" in item:
                        visit(item, next_bound)

    visit(value, set())
    return result


def contains_node(value: Mapping[str, Any], kind: str) -> bool:
    return any(current.get("node") == kind for current in walk_ast(value))


def type_completeness(value: Mapping[str, Any]) -> float:
    nodes = list(walk_ast(value))
    if not nodes:
        return 0.0
    known = sum(1 for current in nodes if str(current.get("type", {}).get("kind", "UNKNOWN")) != "UNKNOWN")
    return known / len(nodes)


def is_lvalue(value: Mapping[str, Any]) -> bool:
    kind = value.get("node")
    return kind in {"SYMBOL", "FIELD", "INDEX"} or (kind == "UNARY" and value.get("operator") == "*")


def is_memory_access(value: Mapping[str, Any]) -> bool:
    kind = value.get("node")
    return kind in {"FIELD", "INDEX"} or (kind == "UNARY" and value.get("operator") == "*")


def render_expression(value: Mapping[str, Any]) -> str:
    kind = str(value.get("node", "UNSUPPORTED"))
    if kind == "LITERAL": return str(value.get("text", ""))
    if kind == "BOOLEAN_LITERAL": return "\\true" if value.get("value") else "\\false"
    if kind == "NULL": return "\\null"
    if kind in {"SYMBOL", "LOGIC_SYMBOL"}: return str(value.get("name", ""))
    if kind == "RESULT": return "\\result"
    if kind == "PAREN": return f"({render_expression(value.get('expression', {}))})"
    if kind == "CAST":
        spelling = str(value.get("target_type", {}).get("spelling", ""))
        return f"(({spelling}){render_expression(value.get('expression', {}))})"
    if kind == "UNARY": return f"({value.get('operator','')}{render_expression(value.get('operand', {}))})"
    if kind == "BINARY":
        return f"({render_expression(value.get('left', {}))}{value.get('operator','')}{render_expression(value.get('right', {}))})"
    if kind == "CONDITIONAL":
        return f"({render_expression(value.get('condition', {}))}?{render_expression(value.get('then_expression', {}))}:{render_expression(value.get('else_expression', {}))})"
    if kind == "FIELD":
        return f"{render_expression(value.get('base', {}))}{value.get('access','->')}{value.get('field','')}"
    if kind == "INDEX": return f"{render_expression(value.get('base', {}))}[{render_expression(value.get('index', {}))}]"
    if kind == "RANGE": return f"{render_expression(value.get('lower', {}))}..{render_expression(value.get('upper', {}))}"
    if kind == "POINTER_RANGE":
        return f"{render_expression(value.get('base', {}))}+({render_expression(value.get('lower', {}))}..{render_expression(value.get('upper', {}))})"
    if kind == "CALL":
        return f"{render_expression(value.get('callee', {}))}({','.join(render_expression(x) for x in value.get('arguments', []))})"
    if kind == "OLD": return f"\\old({render_expression(value.get('expression', {}))})"
    if kind == "QUANTIFIER":
        q = str(value.get("quantifier", "\\forall"))
        variable = str(value.get("variable", ""))
        vtype = str(value.get("variable_type", {}).get("spelling", "integer")) or "integer"
        if vtype in {"int", "long", "short", "unsigned int", "unsigned long", "unsigned short"}:
            # ACSL mathematical integer avoids C-overflow semantics for binders.
            vtype = "integer"
        return f"{q} {vtype} {variable}; {render_expression(value.get('body', {}))}"
    if kind == "ACSL_PREDICATE":
        return f"{value.get('name','')}({','.join(render_expression(x) for x in value.get('arguments', []))})"
    return str(value.get("source", "<unsupported>"))


def render_clause(clause_kind: str, expression: Mapping[str, Any] | None = None, assigns_targets: Sequence[Mapping[str, Any]] = ()) -> str:
    if clause_kind in {"ASSIGNS", "LOOP_ASSIGNS"}:
        keyword = "loop assigns" if clause_kind == "LOOP_ASSIGNS" else "assigns"
        if not assigns_targets:
            return f"{keyword} \\nothing;"
        def render_location(target: Mapping[str, Any]) -> str:
            if target.get("node") == "POINTER_RANGE":
                return f"{render_expression(target.get('base', {}))}[{render_expression(target.get('lower', {}))}..{render_expression(target.get('upper', {}))}]"
            return render_expression(target)
        return keyword + " " + ", ".join(render_location(x) for x in assigns_targets) + ";"
    keyword = {
        "REQUIRES": "requires",
        "ENSURES": "ensures",
        "LOOP_INVARIANT": "loop invariant",
        "LOOP_VARIANT": "loop variant",
    }.get(clause_kind, clause_kind.lower())
    return f"{keyword} {render_expression(expression or {})};"


def clone_ast(value: Mapping[str, Any]) -> Dict[str, Any]:
    return copy.deepcopy(dict(value))


def make_old(expression: Mapping[str, Any]) -> Dict[str, Any]:
    if expression.get("node") == "OLD":
        return clone_ast(expression)
    return node("OLD", node_type(expression), expression=clone_ast(expression))


def ast_key(value: Mapping[str, Any]) -> str:
    return canonical_json(value)


def replace_ast(value: Mapping[str, Any], replacer) -> Dict[str, Any]:
    replaced = replacer(value)
    if replaced is not None:
        return clone_ast(replaced)
    result: Dict[str, Any] = {}
    for key, child in value.items():
        if isinstance(child, Mapping) and "node" in child:
            result[key] = replace_ast(child, replacer)
        elif isinstance(child, list):
            result[key] = [replace_ast(item, replacer) if isinstance(item, Mapping) and "node" in item else copy.deepcopy(item) for item in child]
        else:
            result[key] = copy.deepcopy(child)
    return result


def substitute_symbols(value: Mapping[str, Any], mapping: Mapping[str, Mapping[str, Any]]) -> Dict[str, Any]:
    def repl(current: Mapping[str, Any]):
        if current.get("node") == "SYMBOL" and str(current.get("name", "")) in mapping:
            return mapping[str(current.get("name", ""))]
        return None
    return replace_ast(value, repl)


def oldify_memory_reads(value: Mapping[str, Any], state: Mapping[str, Mapping[str, Any]], local_values: Mapping[str, Mapping[str, Any]]) -> Dict[str, Any]:
    """Translate a C RHS at function entry/post-state boundary.

    Exact lvalues already updated in ``state`` use their symbolic current value.
    Other memory reads are wrapped in ``\\old``.  Local scalar temporaries are
    replaced using ``local_values``.  This is intentionally syntactic and
    records alias risk in the generator rather than claiming a proof.
    """
    def repl(current: Mapping[str, Any]):
        if current.get("node") == "SYMBOL":
            name = str(current.get("name", ""))
            if name in local_values:
                return local_values[name]
            return None
        if is_memory_access(current):
            key = render_expression(current)
            if key in state:
                return state[key]
            return make_old(current)
        return None
    return replace_ast(value, repl)


def inline_calls(value: Mapping[str, Any], models: Mapping[str, Mapping[str, Any]], context: FunctionTypeContext, *, max_depth: int = 4) -> Tuple[Dict[str, Any], List[str], List[str]]:
    """Inline deterministic pure return models into an expression.

    ``max_depth`` limits nested function-model expansion, not ordinary AST
    nesting.  Deeply parenthesized expressions therefore remain inlineable.
    """
    used: List[str] = []
    blocked: List[str] = []

    def visit(current: Mapping[str, Any], inline_depth: int) -> Dict[str, Any]:
        if current.get("node") == "CALL":
            callee = current.get("callee", {})
            name = str(callee.get("name", "")) if isinstance(callee, Mapping) else ""
            model = models.get(name)
            if not model or inline_depth >= max_depth:
                blocked.append(name or render_expression(current))
                return clone_ast(current)
            params = list(model.get("parameters", []))
            args = [visit(x, inline_depth) for x in current.get("arguments", [])]
            if len(params) != len(args):
                blocked.append(name)
                return clone_ast(current)
            mapping = {str(p): arg for p, arg in zip(params, args)}
            body = substitute_symbols(model.get("expression", {}), mapping)
            used.append(name)
            return visit(body, inline_depth + 1)
        result: Dict[str, Any] = {}
        for key, child in current.items():
            if isinstance(child, Mapping) and "node" in child:
                result[key] = visit(child, inline_depth)
            elif isinstance(child, list):
                result[key] = [visit(x, inline_depth) if isinstance(x, Mapping) and "node" in x else copy.deepcopy(x) for x in child]
            else:
                result[key] = copy.deepcopy(child)
        return result

    return visit(value, 0), unique_preserve(used), unique_preserve(blocked)


def static_expression_checks(
    expression: Mapping[str, Any],
    context: FunctionTypeContext,
    *,
    clause_kind: str,
    allow_calls: bool = False,
) -> Dict[str, Any]:
    symbols = free_symbols(expression)
    allowed = context.allowed_interface_symbols()
    if clause_kind in {"LOOP_VARIANT", "LOOP_INVARIANT", "LOOP_ASSIGNS"}:
        allowed = allowed | set(context.symbols)
    unresolved = sorted(x for x in symbols if x not in allowed)
    unsupported = [render_expression(x) for x in walk_ast(expression) if x.get("node") == "UNSUPPORTED"]
    calls = [render_expression(x) for x in walk_ast(expression) if x.get("node") == "CALL"]
    result_used = contains_node(expression, "RESULT")
    old_used = contains_node(expression, "OLD")
    type_score = type_completeness(expression)
    failures: List[str] = []
    if unresolved: failures.append("FREE_SYMBOL_OUT_OF_INTERFACE_SCOPE")
    if unsupported: failures.append("UNSUPPORTED_EXPRESSION_NODE")
    if calls and not allow_calls: failures.append("C_CALL_NOT_ALLOWED_IN_ACSL_TERM")
    if result_used and (clause_kind != "ENSURES" or context.return_type.is_void):
        failures.append("RESULT_USED_OUTSIDE_NONVOID_POSTCONDITION")
    if old_used and clause_kind not in {"ENSURES", "ASSIGNS"}:
        failures.append("OLD_USED_OUTSIDE_POSTSTATE_CONTEXT")
    if ast_size(expression) == 0:
        failures.append("EMPTY_EXPRESSION")
    return {
        "passed": not failures,
        "failures": failures,
        "free_symbols": symbols,
        "unresolved_symbols": unresolved,
        "unsupported_nodes": unsupported,
        "residual_calls": calls,
        "type_completeness": type_score,
        "ast_nodes": ast_size(expression),
    }

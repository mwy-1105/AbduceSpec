"""Conservative semantic normalization for AbduceSpec StageE.12.14.

This module is deliberately small and fail-closed.  It canonicalizes the ACSL
expression subset emitted by Stages C/D/E without invoking an oracle or an SMT
solver.  The purpose is *not* to prove arbitrary formula equivalence; it is to
prevent Stage E from spending WP budget on formatting/grouping variants of a
selected Stage-D clause and to support safe same-host portfolio refinement.

Safety principles:
- arithmetic operand order and association are preserved;
- casts are preserved;
- only redundant grouping parentheses are normalized;
- symmetric equality/inequality/equivalence operands may be reordered;
- boolean &&/|| may be flattened and deterministically reordered because they
  are side-effect-free logical connectives in ACSL;
- implication-based dominance is accepted only for a narrow structural subset.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import re
from typing import Any, Iterable, List, Mapping, Sequence, Tuple

COMPONENT_REVISION = "StageE.12.14"

# Longest operators first.  ACSL backslash identifiers are tokens of their own.
_TOKEN_RE = re.compile(
    r"\\[A-Za-z_]\w*|"
    r"'(?:\\.|[^'\\])*'|\"(?:\\.|[^\"\\])*\"|"
    r"(?:0[xX][0-9A-Fa-f]+|(?:\d+\.\d*|\.\d+|\d+)(?:[eE][+-]?\d+)?[fFlLuU]*)|"
    r"<==>|==>|<==|->|&&|\|\||==|!=|<=|>=|<<|>>|\.\.|"
    r"[A-Za-z_]\w*|."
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
_RIGHT_ASSOC = {"==>"}
_UNARY = {"!", "~", "+", "-", "*", "&"}


def _normalize_literal(tok: str) -> str:
    if tok == "true": return r"\true"
    if tok == "false": return r"\false"
    if tok == "NULL": return r"\null"
    return tok


def tokenize(text: str) -> List[str]:
    return [_normalize_literal(t) for t in _TOKEN_RE.findall(str(text or "")) if not t.isspace()]


@dataclass(frozen=True)
class Node:
    tag: str
    value: str = ""
    children: Tuple["Node", ...] = ()


class ParseError(ValueError):
    pass


class Parser:
    def __init__(self, tokens: Sequence[str]):
        self.toks = list(tokens)
        self.i = 0

    def peek(self, off: int = 0) -> str:
        j = self.i + off
        return self.toks[j] if 0 <= j < len(self.toks) else ""

    def pop(self) -> str:
        if self.i >= len(self.toks): raise ParseError("unexpected end")
        t = self.toks[self.i]; self.i += 1; return t

    def parse(self) -> Node:
        n = self.expr(0)
        if self.i != len(self.toks): raise ParseError(f"trailing token {self.peek()}")
        return n

    def expr(self, min_prec: int) -> Node:
        left = self.prefix()
        while True:
            # Ternary conditional is lower than all ordinary binary operators,
            # but higher than implication/equivalence for our emitted subset.
            if self.peek() == "?" and min_prec <= 2:
                self.pop(); yes = self.expr(0)
                if self.pop() != ":": raise ParseError("missing ':'")
                no = self.expr(2)
                left = Node("cond", "?:", (left, yes, no)); continue
            op = self.peek()
            prec = _BINARY_PRECEDENCE.get(op)
            if prec is None or prec < min_prec: break
            self.pop()
            rhs = self.expr(prec if op in _RIGHT_ASSOC else prec + 1)
            left = Node("bin", op, (left, rhs))
        return left

    def prefix(self) -> Node:
        t = self.peek()
        if not t: raise ParseError("missing expression")
        if t in _UNARY:
            self.pop(); return Node("un", t, (self.expr(13),))
        if t == "(":
            # Conservative cast recognizer: (type-name) unary-expression.
            close = self._matching_close(self.i)
            if close > self.i + 1 and close < len(self.toks) - 1:
                inside = self.toks[self.i+1:close]
                if self._looks_like_type(inside):
                    self.i = close + 1
                    base = Node("cast", " ".join(inside), (self.expr(13),))
                    return self.postfix(base)
            self.pop(); inner = self.expr(0)
            if self.pop() != ")": raise ParseError("missing ')'")
            return self.postfix(inner)
        self.pop()
        return self.postfix(Node("atom", t))

    def postfix(self, base: Node) -> Node:
        while True:
            t = self.peek()
            if t == "(":
                self.pop(); args: List[Node] = []
                if self.peek() != ")":
                    while True:
                        args.append(self.expr(0))
                        if self.peek() != ",": break
                        self.pop()
                if self.pop() != ")": raise ParseError("missing call ')'")
                base = Node("call", "", (base, *args)); continue
            if t == "[":
                self.pop(); idx = self.expr(0)
                if self.pop() != "]": raise ParseError("missing ']'")
                base = Node("index", "", (base, idx)); continue
            if t in {".", "->"}:
                op = self.pop(); fld = self.pop()
                if not re.match(r"^[A-Za-z_]\w*$", fld): raise ParseError("bad field")
                base = Node("field", op + fld, (base,)); continue
            break
        return base

    def _matching_close(self, pos: int) -> int:
        depth = 0
        for j in range(pos, len(self.toks)):
            if self.toks[j] == "(": depth += 1
            elif self.toks[j] == ")":
                depth -= 1
                if depth == 0: return j
        return -1

    @staticmethod
    def _looks_like_type(ts: Sequence[str]) -> bool:
        if not ts or len(ts) > 8:
            return False
        qualifiers = {"const", "volatile", "restrict"}
        builtin = {"signed", "unsigned", "short", "long", "char", "int", "float", "double", "void", "_Bool"}
        aggregate = {"struct", "union", "enum"}
        if any(x in {"+", "-", "/", "%", "&&", "||", "==", "!=", "<", ">", "<=", ">=", "?", ":", "&"} for x in ts):
            return False
        if not all(x == "*" or x in qualifiers | builtin | aggregate or re.match(r"^[A-Za-z_]\w*$", x) for x in ts):
            return False

        core = [x for x in ts if x not in qualifiers and x != "*"]
        if not core:
            return False
        # Built-in C type combinations, e.g. (unsigned long *).
        if any(x in builtin for x in core):
            return all(x in builtin for x in core)
        # Tagged aggregate casts, e.g. (struct node *).
        if core[0] in aggregate:
            return len(core) == 2 and bool(re.match(r"^[A-Za-z_]\w*$", core[1]))
        # Unknown typedef pointer casts are recognizable without confusing
        # ordinary parenthesized multiplication such as (x*x): after removing
        # qualifiers/stars there must be exactly one identifier and at least one
        # pointer star.  A bare unknown identifier stays fail-closed.
        if len(core) == 1 and re.match(r"^[A-Za-z_]\w*$", core[0]) and "*" in ts:
            return True
        return False


def parse_expr(text: str) -> Node | None:
    try:
        return Parser(tokenize(text)).parse()
    except Exception:
        return None


def _render(n: Node) -> str:
    if n.tag == "atom": return n.value
    if n.tag == "un": return n.value + _wrap(n.children[0], 13)
    if n.tag == "cast": return "(" + re.sub(r"\s+", " ", n.value.strip()) + ")" + _wrap(n.children[0], 13)
    if n.tag == "field": return _wrap(n.children[0], 14) + n.value
    if n.tag == "index": return _wrap(n.children[0], 14) + "[" + _render(n.children[1]) + "]"
    if n.tag == "call": return _wrap(n.children[0], 14) + "(" + ",".join(_render(x) for x in n.children[1:]) + ")"
    if n.tag == "cond": return _wrap(n.children[0], 2) + "?" + _render(n.children[1]) + ":" + _render(n.children[2])
    if n.tag == "bin":
        op=n.value
        # Canonical comparison orientation; swapping >/>= is exact and does
        # not change arithmetic evaluation order inside either operand.
        if op in {">",">="}:
            rev="<" if op==">" else "<="
            return _wrap(n.children[1],_BINARY_PRECEDENCE[op])+rev+_wrap(n.children[0],_BINARY_PRECEDENCE[op]+1)
        if op in {"==","!=","<==>"}:
            p=_BINARY_PRECEDENCE[op]
            parts=sorted(_wrap(child,p+1) for child in n.children)
            return parts[0]+op+parts[1]
        if op in {"&&","||"}:
            parts=sorted(_wrap(x,_BINARY_PRECEDENCE[op]) for x in _flatten(n,op))
            return op.join(parts)
        p=_BINARY_PRECEDENCE[op]
        left=_wrap(n.children[0],p)
        right=_wrap(n.children[1],p + (0 if op in _RIGHT_ASSOC else 1))
        return left+op+right
    return n.value


def _prec(n: Node) -> int:
    if n.tag in {"atom","call","field","index"}: return 15
    if n.tag in {"un","cast"}: return 13
    if n.tag == "cond": return 2
    if n.tag == "bin": return _BINARY_PRECEDENCE.get(n.value,0)
    return 0


def _wrap(n: Node, parent_prec: int) -> str:
    s=_render(n)
    return "("+s+")" if _prec(n) < parent_prec else s


def _flatten(n: Node, op: str) -> List[Node]:
    if n.tag == "bin" and n.value == op:
        return _flatten(n.children[0],op)+_flatten(n.children[1],op)
    return [n]


def _split_clause(rendered: str) -> Tuple[str,str]:
    s=str(rendered or "").strip()
    prefixes=("loop invariant","loop assigns","loop variant","ensures","requires","assigns","assert")
    for p in prefixes:
        if s.startswith(p):
            body=s[len(p):].strip()
            if body.endswith(";"): body=body[:-1].strip()
            return p.upper().replace(" ","_"), body
    return "", s.rstrip(";").strip()


def canonical_expression(expr: str) -> str:
    ast=parse_expr(str(expr or ""))
    return _render(ast) if ast is not None else "".join(tokenize(str(expr or "")))


def canonical_clause(rendered: str) -> str:
    kind, body=_split_clause(rendered)
    if not kind: return "".join(tokenize(body))
    if kind in {"ASSIGNS","LOOP_ASSIGNS"}:
        # Location sets are not arithmetic formulas. Token normalization catches
        # whitespace/parenthesis noise without inventing alias equivalences.
        return kind+":"+"".join(tokenize(body))
    ast=parse_expr(body)
    if ast is None:
        return kind+":"+"".join(tokenize(body))
    return kind+":"+_render(ast)


def semantic_key(candidate: Mapping[str,Any] | str) -> str:
    if isinstance(candidate, Mapping):
        rendered=str(candidate.get("rendered_acsl", ""))
        fn=str(candidate.get("target_function","") or candidate.get("function",""))
        entity=str(candidate.get("target_entity_id","") or candidate.get("target_function_id",""))
        kind=str(candidate.get("clause_kind","")).upper()
        insertion=candidate.get("insertion",{}) if isinstance(candidate.get("insertion",{}),Mapping) else {}
        placement=str(insertion.get("placement",""))
        host=entity or fn or str(insertion.get("entity_original_line","") or insertion.get("function_original_line",""))
        payload="\x1f".join((host,placement,kind,canonical_clause(rendered)))
    else:
        payload=canonical_clause(str(candidate))
    return hashlib.sha256(payload.encode("utf-8",errors="replace")).hexdigest()


def _semantic_host(candidate: Mapping[str, Any]) -> Tuple[str, str, str]:
    fn = str(candidate.get("target_function", "") or candidate.get("function", ""))
    entity = str(candidate.get("target_entity_id", "") or candidate.get("target_function_id", ""))
    insertion = candidate.get("insertion", {}) if isinstance(candidate.get("insertion", {}), Mapping) else {}
    placement = str(insertion.get("placement", ""))
    host = entity or fn or str(insertion.get("entity_original_line", "") or insertion.get("function_original_line", ""))
    return host, fn, placement


def _literal_like(node: Node) -> bool:
    if node.tag != "atom":
        return False
    value = str(node.value)
    return bool(re.fullmatch(r"(?:0[xX][0-9A-Fa-f]+|\d+(?:\.\d*)?(?:[eE][+-]?\d+)?[fFlLuU]*|\\true|\\false|\\null)", value))


def _observable_side(left: Node, right: Node) -> str:
    """Choose a deterministic caller-visible side for semantic-role grouping.

    The choice is *not* used as a proof rule.  It only places clauses in a
    conservative comparison bucket before an independent implication/equivalence
    check decides whether pruning is legal.
    """
    l = _render(left); r = _render(right)
    if l == r:
        return l
    if l == r"\result" or r == r"\result":
        return r"\result"
    l_old = r"\old" in l; r_old = r"\old" in r
    if l_old != r_old:
        return r if l_old else l
    if _literal_like(left) != _literal_like(right):
        return r if _literal_like(left) else l

    def score(text: str) -> int:
        value = str(text)
        return (
            (6 if r"\result" in value else 0)
            + (4 if "->" in value else 0)
            + (3 if "[" in value and "]" in value else 0)
            + (2 if value.startswith("*") else 0)
            + (1 if "." in value else 0)
            - (2 if r"\old" in value else 0)
        )

    ls, rs = score(l), score(r)
    if ls != rs:
        return l if ls > rs else r
    # Ambiguous relational roles retain both sides; this prevents unrelated
    # formulas from being coarsely merged merely because their operators match.
    return "PAIR{" + "|".join(sorted((l, r))) + "}"


def _role_from_formula(node: Node) -> Tuple[str, str]:
    """Return ``(observable, relation_family)`` for one postcondition formula."""
    if node.tag == "bin" and node.value in {"==", "!=", "<", "<=", ">", ">=", "<==>"}:
        return _observable_side(node.children[0], node.children[1]), "RELATIONAL"
    if node.tag == "bin" and node.value == "&&":
        parts: List[Tuple[str, str]] = []
        stack = [node]
        while stack:
            current = stack.pop()
            if current.tag == "bin" and current.value == "&&":
                stack.extend(reversed(current.children))
            else:
                parts.append(_role_from_formula(current))
        observables = sorted(set(x[0] for x in parts))
        families = sorted(set(x[1] for x in parts))
        if len(observables) == 1:
            family = families[0] if len(families) == 1 else "COMPOSITE"
            return observables[0], family
        return "MULTI{" + "|".join(observables) + "}", "COMPOSITE:" + "+".join(families)
    if node.tag == "bin" and node.value == "||":
        return "FORMULA{" + _render(node) + "}", "DISJUNCTION"
    if node.tag == "un" and node.value == "!":
        return "FORMULA{" + _render(node.children[0]) + "}", "BOOLEAN"
    return "FORMULA{" + _render(node) + "}", "BOOLEAN_OR_OTHER"


def semantic_role_profile(candidate: Mapping[str, Any]) -> Mapping[str, str]:
    """Describe the host/guard/observable role of a candidate clause.

    Semantic roles are deliberately coarser than :func:`semantic_key`: clauses
    such as ``\\result == 0`` and ``\\result >= 0`` share a role, while clauses
    under different path guards do not.  A shared role never by itself licenses
    pruning; equivalence or conservative implication must still be proved by the
    existing structural logic.
    """
    host, fn, placement = _semantic_host(candidate)
    kind = str(candidate.get("clause_kind", "")).upper()
    if kind == "POSTCONDITION":
        kind = "ENSURES"
    rendered = str(candidate.get("rendered_acsl", ""))
    clause_kind, body = _split_clause(rendered)
    ast = parse_expr(body) if clause_kind == "ENSURES" else None
    if kind == "ENSURES" or clause_kind == "ENSURES":
        host = fn or host
        placement = "FUNCTION_CONTRACT"
    guard = "TRUE"
    observable = canonical_clause(rendered)
    relation_family = clause_kind or kind or "UNKNOWN"
    if ast is not None:
        consequent = ast
        if ast.tag == "bin" and ast.value == "==>":
            guard = _render(ast.children[0])
            consequent = ast.children[1]
        observable, relation_family = _role_from_formula(consequent)
    return {
        "host": host,
        "function": fn,
        "placement": placement,
        "clause_kind": kind or clause_kind,
        "guard": guard,
        "observable": observable,
        "relation_family": relation_family,
    }


def semantic_role_key(candidate: Mapping[str, Any]) -> str:
    profile = semantic_role_profile(candidate)
    payload = "\x1f".join(
        str(profile.get(field, ""))
        for field in ("host", "placement", "clause_kind", "guard", "observable", "relation_family")
    )
    return hashlib.sha256(payload.encode("utf-8", errors="replace")).hexdigest()


def clause_equivalent(a: Mapping[str,Any] | str, b: Mapping[str,Any] | str) -> bool:
    if isinstance(a,Mapping) and isinstance(b,Mapping):
        # equivalence is host-local for portfolio purposes
        return semantic_key(a)==semantic_key(b)
    return canonical_clause(str(a))==canonical_clause(str(b))


def _ensures_ast(candidate: Mapping[str,Any]) -> Node | None:
    if str(candidate.get("clause_kind","")).upper() not in {"ENSURES","POSTCONDITION"}: return None
    kind,body=_split_clause(str(candidate.get("rendered_acsl","")))
    if kind!="ENSURES": return None
    return parse_expr(body)


def _eq_result(n: Node) -> Tuple[Node,bool] | None:
    if n.tag!="bin" or n.value not in {"==","<==>"}: return None
    a,b=n.children
    if a.tag=="atom" and a.value==r"\result": return b,True
    if b.tag=="atom" and b.value==r"\result": return a,True
    return None


def _literal_bool(n: Node) -> bool | None:
    if n.tag!="atom": return None
    if n.value in {r"\true","1"}: return True
    if n.value in {r"\false","0"}: return False
    return None


def _node_eq(a: Node,b: Node) -> bool: return _render(a)==_render(b)


def _looks_boolean_formula(n: Node) -> bool:
    if _literal_bool(n) is not None: return True
    if n.tag=="un" and n.value=="!": return True
    if n.tag=="bin" and n.value in {"&&","||","==>","<==>","==","!=","<","<=",">",">="}: return True
    return False


def _comparison_parts(n: Node):
    if n.tag=="bin" and n.value in {"<","<=",">",">=","==","!="}:
        return n.value, _render(n.children[0]), _render(n.children[1])
    return None


def _comparison_disjoint(a: Node, b: Node) -> bool:
    pa=_comparison_parts(a); pb=_comparison_parts(b)
    if not pa or not pb: return False
    oa,la,ra=pa; ob,lb,rb=pb
    if (la,ra)==(lb,rb):
        pass
    elif (la,ra)==(rb,lb):
        ob={"<":">","<=":">=",">":"<",">=":"<=","==":"==","!=":"!="}[ob]
    else:
        return False
    disjoint={
        ("<",">="),("<",">"),("<","=="),
        ("<=",">"),
        (">","<="),(">","<"),(">","=="),
        (">=","<"),
        ("==","<"),("==",">") ,("==","!="),
        ("!=","=="),
    }
    return (oa,ob) in disjoint


def _structural_disjoint(g: Node, f: Node) -> bool:
    """Sound, incomplete check that G and F cannot both hold."""
    if g.tag=="un" and g.value=="!" and _node_eq(g.children[0],f): return True
    if f.tag=="un" and f.value=="!" and _node_eq(f.children[0],g): return True
    if _comparison_disjoint(g,f): return True
    if g.tag=="bin" and g.value=="&&":
        return _structural_disjoint(g.children[0],f) or _structural_disjoint(g.children[1],f)
    if g.tag=="bin" and g.value=="||":
        return _structural_disjoint(g.children[0],f) and _structural_disjoint(g.children[1],f)
    if f.tag=="bin" and f.value=="||":
        return _structural_disjoint(g,f.children[0]) and _structural_disjoint(g,f.children[1])
    if f.tag=="bin" and f.value=="&&":
        return _structural_disjoint(g,f.children[0]) or _structural_disjoint(g,f.children[1])
    return False


def _structural_implies(g: Node, f: Node) -> bool:
    """Very small, sound implication checker over identical subformulae.

    It intentionally does not reason about arithmetic inequalities.  Supported
    rules: identity, conjunction elimination, disjunction introduction, and
    recursive composition.  These are enough to reject common branch fragments
    of an already-selected exact boolean result formula.
    """
    if _node_eq(g,f): return True
    if g.tag=="bin" and g.value=="&&":
        # G1&&G2 entails either conjunct and anything entailed by either.
        return _structural_implies(g.children[0],f) or _structural_implies(g.children[1],f)
    if f.tag=="bin" and f.value=="||":
        return _structural_implies(g,f.children[0]) or _structural_implies(g,f.children[1])
    if f.tag=="bin" and f.value=="&&":
        return _structural_implies(g,f.children[0]) and _structural_implies(g,f.children[1])
    return False



def _generic_conditional_equality(n: Node):
    """Return (lhs, condition, yes, no) for an exact conditional equality.

    The observable on the non-conditional side may be ``\\result`` or any
    caller-visible state expression.  This is intentionally structural: no
    algebraic rewriting or alias reasoning is attempted.
    """
    if n.tag != "bin" or n.value not in {"==", "<==>"}:
        return None
    a, b = n.children
    if b.tag == "cond":
        return a, b.children[0], b.children[1], b.children[2]
    if a.tag == "cond":
        return b, a.children[0], a.children[1], a.children[2]
    return None


def _generic_equality(n: Node):
    if n.tag != "bin" or n.value not in {"==", "<==>"}:
        return None
    return n.children[0], n.children[1]


def _same_equality(n: Node, lhs: Node, rhs: Node) -> bool:
    eq = _generic_equality(n)
    if not eq:
        return False
    a, b = eq
    return (_node_eq(a, lhs) and _node_eq(b, rhs)) or (_node_eq(b, lhs) and _node_eq(a, rhs))


def clause_propositionally_equivalent(a: Mapping[str,Any], b: Mapping[str,Any], *, max_atoms: int=11) -> Tuple[bool,str]:
    """Sound propositional-abstraction equivalence for same-host ENSURES.

    Arithmetic/comparison subexpressions remain opaque atoms.  A successful
    result therefore certifies only boolean proof-shape equivalence; it never
    invents arithmetic identities.  This is useful for TIMEOUT-only repair,
    where Stage E may change proof shape but must not silently weaken semantics.
    """
    afn=str(a.get("target_function","") or a.get("function","")); bfn=str(b.get("target_function","") or b.get("function",""))
    if afn and bfn and afn != bfn:
        return False,""
    if str(a.get("clause_kind","")).upper() not in {"ENSURES","POSTCONDITION"}:
        return False,""
    if str(b.get("clause_kind","")).upper() not in {"ENSURES","POSTCONDITION"}:
        return False,""
    aa=_ensures_ast(a); bb=_ensures_ast(b)
    if aa is None or bb is None:
        return False,""
    atoms:set[str]=set(); _prop_atoms(aa,atoms); _prop_atoms(bb,atoms)
    if len(atoms)>max_atoms:
        return False,""
    names=sorted(atoms)
    for mask in range(1<<len(names)):
        env={name:bool((mask>>i)&1) for i,name in enumerate(names)}
        if _prop_eval(aa,env) != _prop_eval(bb,env):
            return False,""
    return True,"PROPOSITIONAL_PROOF_SHAPE_EQUIVALENCE"


def complete_conditional_partition_replacement(parent: Mapping[str,Any], replacements: Sequence[Mapping[str,Any]]) -> Tuple[bool,str]:
    """Recognize a complete two-arm decomposition of ``L == (C ? A : B)``.

    Both guarded arms must be present with the exact same observable/value
    expressions.  This gives Stage E a generic way to replace a proof-hard
    conditional postcondition with two WP-friendly implications without losing
    caller-visible semantics.  Partial one-arm repairs intentionally fail.
    """
    p=_ensures_ast(parent)
    if p is None:
        return False,""
    parts=_generic_conditional_equality(p)
    if not parts:
        return False,""
    lhs,cond,yes,no=parts
    have_yes=False; have_no=False
    for repl in replacements:
        c=_ensures_ast(repl)
        if c is None or c.tag!="bin" or c.value!="==>":
            continue
        guard,rhs=c.children
        if _node_eq(guard,cond) and _same_equality(rhs,lhs,yes):
            have_yes=True
        if guard.tag=="un" and guard.value=="!" and _node_eq(guard.children[0],cond) and _same_equality(rhs,lhs,no):
            have_no=True
    if have_yes and have_no:
        return True,"COMPLETE_EXACT_CONDITIONAL_PARTITION"
    return False,""

def baseline_dominates_candidate(baseline: Mapping[str,Any], candidate: Mapping[str,Any]) -> Tuple[bool,str]:
    """Return whether a selected-D clause conservatively entails an E clause."""
    if clause_equivalent(baseline,candidate): return True,"SEMANTIC_EQUIVALENCE"
    # Same function/kind only. Never compare unrelated hosts. Function-level
    # fallback covers benign metadata differences between Stage-D candidates and
    # source-recovered E candidates; loop clauses still require entity identity.
    bfn=str(baseline.get("target_function","") or baseline.get("function","")); cfn=str(candidate.get("target_function","") or candidate.get("function",""))
    if bfn and cfn and bfn!=cfn: return False,""
    bkind=str(baseline.get("clause_kind","")).upper(); ckind=str(candidate.get("clause_kind","")).upper()
    if bkind!=ckind: return False,""
    if bkind.startswith("LOOP_"):
        be=str(baseline.get("target_entity_id","")); ce=str(candidate.get("target_entity_id",""))
        if be and ce and be!=ce: return False,""
    if canonical_clause(str(baseline.get("rendered_acsl","")))==canonical_clause(str(candidate.get("rendered_acsl",""))):
        return True,"SEMANTIC_EQUIVALENCE"
    b=_ensures_ast(baseline); c=_ensures_ast(candidate)
    if b is None or c is None: return False,""
    beq=_eq_result(b)
    # Exact conditional result entails its matching guarded branch.
    if beq and c.tag=="bin" and c.value=="==>":
        rhs= _eq_result(c.children[1])
        if rhs:
            bval,_=beq; cval,_=rhs; guard=c.children[0]
            if bval.tag=="cond":
                cond,yes,no=bval.children
                if _node_eq(guard,cond) and _node_eq(cval,yes): return True,"EXACT_CONDITIONAL_ENTAILS_BRANCH"
                if guard.tag=="un" and guard.value=="!" and _node_eq(guard.children[0],cond) and _node_eq(cval,no): return True,"EXACT_CONDITIONAL_ENTAILS_BRANCH"
            # Exact boolean result relation entails a true branch whenever the
            # branch guard structurally entails the result formula.
            cb=_literal_bool(cval)
            if cb is True and _looks_boolean_formula(bval) and _structural_implies(guard,bval): return True,"EXACT_BOOLEAN_RELATION_ENTAILS_TRUE_BRANCH"
            if cb is False and _looks_boolean_formula(bval) and _structural_disjoint(guard,bval): return True,"EXACT_BOOLEAN_RELATION_ENTAILS_FALSE_BRANCH"

    # Generic observable conditional equality, e.g.
    #   state == (cond ? new_state : \old(state))
    # conservatively entails either exact guarded arm and the finite outcome
    # disjunction.  These are strict weakenings unless both guarded arms are
    # retained as a complete partition.
    gparts=_generic_conditional_equality(b)
    if gparts:
        lhs,cond,yes,no=gparts
        if c.tag=="bin" and c.value=="==>":
            guard,rhs=c.children
            if _node_eq(guard,cond) and _same_equality(rhs,lhs,yes):
                return True,"EXACT_CONDITIONAL_EQUALITY_ENTAILS_BRANCH"
            if guard.tag=="un" and guard.value=="!" and _node_eq(guard.children[0],cond) and _same_equality(rhs,lhs,no):
                return True,"EXACT_CONDITIONAL_EQUALITY_ENTAILS_BRANCH"
        if c.tag=="bin" and c.value=="||":
            a,b2=c.children
            if (_same_equality(a,lhs,yes) and _same_equality(b2,lhs,no)) or (_same_equality(a,lhs,no) and _same_equality(b2,lhs,yes)):
                return True,"EXACT_CONDITIONAL_EQUALITY_ENTAILS_OUTCOME_SET"
    return False,""


def candidate_dominates_baseline(candidate: Mapping[str,Any], baseline: Mapping[str,Any]) -> Tuple[bool,str]:
    # For now replacement is intentionally conservative: semantic equivalence
    # is enough to choose one representative.  Stronger non-equivalent E->D
    # replacement can be enabled later when an explicit implication witness is
    # available; we do not infer it from syntax alone.
    if clause_equivalent(candidate,baseline): return True,"SEMANTIC_EQUIVALENCE"
    return False,""

def exact_result_entails_return_atom(candidate: Mapping[str,Any], expression: str, path_predicates: Sequence[str]) -> Tuple[bool,str]:
    """Conservatively credit a selected exact-result clause for a source return case."""
    b=_ensures_ast(candidate)
    if b is None: return False,""
    beq=_eq_result(b)
    if not beq: return False,""
    bval,_=beq
    val=parse_expr(str(expression or ""))
    if val is None: return False,""
    vb=_literal_bool(val)
    if vb is None: return False,""
    preds=[parse_expr(str(x)) for x in path_predicates if str(x).strip()]
    if not preds or any(x is None for x in preds): return False,""
    guard=preds[0]
    for p in preds[1:]: guard=Node("bin","&&",(guard,p))
    if vb is True and _looks_boolean_formula(bval) and _structural_implies(guard,bval):
        return True,"EXACT_RESULT_RELATION_ENTAILS_RETURN_PATH"
    if vb is False and _looks_boolean_formula(bval) and _structural_disjoint(guard,bval):
        return True,"EXACT_RESULT_RELATION_ENTAILS_FALSE_RETURN_PATH"
    if bval.tag=="cond":
        cond,yes,no=bval.children
        if _node_eq(guard,cond) and _node_eq(val,yes): return True,"EXACT_CONDITIONAL_ENTAILS_RETURN_PATH"
        if guard.tag=="un" and guard.value=="!" and _node_eq(guard.children[0],cond) and _node_eq(val,no): return True,"EXACT_CONDITIONAL_ENTAILS_RETURN_PATH"
    return False,""

def _prop_atoms(n: Node, out: set[str]) -> None:
    if n.tag=="un" and n.value=="!":
        _prop_atoms(n.children[0],out); return
    if n.tag=="bin" and n.value in {"&&","||","==>","<==>"}:
        _prop_atoms(n.children[0],out); _prop_atoms(n.children[1],out); return
    if _literal_bool(n) is not None: return
    out.add(_render(n))


def _prop_eval(n: Node, env: Mapping[str,bool]) -> bool:
    lit=_literal_bool(n)
    if lit is not None: return lit
    if n.tag=="un" and n.value=="!": return not _prop_eval(n.children[0],env)
    if n.tag=="bin":
        a,b=n.children; op=n.value
        if op=="&&": return _prop_eval(a,env) and _prop_eval(b,env)
        if op=="||": return _prop_eval(a,env) or _prop_eval(b,env)
        if op=="==>": return (not _prop_eval(a,env)) or _prop_eval(b,env)
        if op=="<==>": return _prop_eval(a,env)==_prop_eval(b,env)
    return bool(env[_render(n)])


def baseline_theory_dominates_candidate(baselines: Sequence[Mapping[str,Any]], candidate: Mapping[str,Any], *, max_atoms: int=11) -> Tuple[bool,str]:
    """Sound propositional-abstraction entailment for same-host ENSURES theory.

    Arithmetic/comparison predicates are opaque independent atoms. Therefore a
    successful entailment is conservative: it remains valid when those atoms
    have additional semantic relationships. The atom cap prevents exponential
    blow-up and makes the check a cheap pre-WP novelty filter.
    """
    if str(candidate.get("clause_kind","")).upper() not in {"ENSURES","POSTCONDITION"}: return False,""
    cfn=str(candidate.get("target_function","") or candidate.get("function",""))
    c=_ensures_ast(candidate)
    if c is None: return False,""
    theory=[]
    for d in baselines:
        if str(d.get("clause_kind","")).upper() not in {"ENSURES","POSTCONDITION"}: continue
        dfn=str(d.get("target_function","") or d.get("function",""))
        if cfn and dfn and cfn!=dfn: continue
        da=_ensures_ast(d)
        if da is not None: theory.append(da)
    if not theory: return False,""
    atoms:set[str]=set(); _prop_atoms(c,atoms)
    for d in theory: _prop_atoms(d,atoms)
    if len(atoms)>max_atoms: return False,""
    names=sorted(atoms)
    for mask in range(1<<len(names)):
        env={name:bool((mask>>i)&1) for i,name in enumerate(names)}
        if all(_prop_eval(d,env) for d in theory) and not _prop_eval(c,env):
            return False,""
    return True,"SELECTED_D_PROPOSITIONAL_THEORY_ENTAILS_CANDIDATE"


# ---------------------------------------------------------------------------
# StageE.12.14 metric-oriented semantic-retention diagnostics
# ---------------------------------------------------------------------------

def _symbol_inventory(candidate: Mapping[str, Any]) -> set[str]:
    """Return a conservative caller-visible token inventory for one ENSURES.

    The inventory is not a semantic oracle.  It is only used as a late fallback
    when the structural dominance recognizers above cannot classify a repair.
    C/ACSL keywords, literals and clause keywords are excluded so the score is
    driven by observables (parameters, fields, ``\\result``, ``\\old`` targets,
    etc.) rather than formula length.
    """
    _kind, body = _split_clause(str(candidate.get("rendered_acsl", "")))
    toks = tokenize(body)
    ignored = {
        "ensures", "requires", "assigns", "assert", "loop", "invariant", "variant",
        "true", "false", r"\true", r"\false", r"\null",
    }
    out: set[str] = set()
    for t in toks:
        if t in ignored:
            continue
        if re.fullmatch(r"(?:0[xX][0-9A-Fa-f]+|\d+(?:\.\d*)?(?:[eE][+-]?\d+)?[fFlLuU]*)", t):
            continue
        if re.fullmatch(r"[A-Za-z_]\w*", t) or t.startswith("\\"):
            out.add(t)
    return out


def _observable_anchor_preserved(parent: Mapping[str, Any], candidate: Mapping[str, Any]) -> bool:
    """Whether a weakening still talks about the parent's primary observable."""
    ptxt = canonical_clause(str(parent.get("rendered_acsl", "")))
    ctxt = canonical_clause(str(candidate.get("rendered_acsl", "")))
    # Keep this textual fast-path before AST parsing: ACSL contracts frequently
    # contain typedef casts (e.g. uint8_t) that the deliberately conservative
    # expression parser leaves opaque.
    if r"\result" in ptxt:
        return r"\result" in ctxt
    p = _ensures_ast(parent); c = _ensures_ast(candidate)
    if p is not None and c is not None:
        pp = _generic_conditional_equality(p)
    else:
        pp = None
    if pp and c is not None:
        lhs = pp[0]
        if c.tag == "bin" and c.value == "==>":
            if _same_equality(c.children[1], lhs, pp[2]) or _same_equality(c.children[1], lhs, pp[3]):
                return True
        eq = _generic_equality(c)
        if eq and (_node_eq(eq[0], lhs) or _node_eq(eq[1], lhs)):
            return True
    # Parser fallback for aggregate/typedef-heavy state relations: require a
    # substantial shared observable-symbol set and equality structure on both
    # sides.  This is stricter than mere token overlap but still handles casts.
    ps = _symbol_inventory(parent); cs = _symbol_inventory(candidate)
    coverage = len(ps & cs) / max(1, len(ps)) if ps else 0.0
    return bool(coverage >= 0.55 and "==" in ptxt and "==" in ctxt)


def semantic_retention_profile(parent: Mapping[str, Any], candidate: Mapping[str, Any]) -> Mapping[str, Any]:
    """Estimate information retained by a WP-certified repair, oracle-free.

    The score is deliberately *not* used as a correctness proof; WP remains the
    proof authority.  It is a metric-utility heuristic for the special case where
    the parent is proof-hard (TIMEOUT/UNKNOWN) rather than explicitly false.
    E12.11 treated every strict weakening as non-metric, which suppressed useful
    repairs.  E12.12 instead admits only high-retention weakenings while retaining
    the conservative equivalence/complete-partition fast paths.
    """
    if clause_equivalent(parent, candidate):
        return {"score": 1.0, "reason": "SEMANTIC_EQUIVALENCE", "observable_anchor_preserved": True, "symbol_coverage": 1.0}
    peq, preason = clause_propositionally_equivalent(parent, candidate)
    if peq:
        return {"score": 0.99, "reason": preason or "PROPOSITIONAL_EQUIVALENCE", "observable_anchor_preserved": True, "symbol_coverage": 1.0}

    dominates, dreason = baseline_dominates_candidate(parent, candidate)
    anchor = _observable_anchor_preserved(parent, candidate)
    ps = _symbol_inventory(parent); cs = _symbol_inventory(candidate)
    symbol_coverage = (len(ps & cs) / max(1, len(ps))) if ps else 0.0

    # Known structural weakenings receive calibrated retention scores.  These
    # values encode information shape, not benchmark identity.
    mapped = {
        "EXACT_CONDITIONAL_EQUALITY_ENTAILS_BRANCH": 0.74,
        "EXACT_CONDITIONAL_ENTAILS_BRANCH": 0.74,
        "EXACT_BOOLEAN_RELATION_ENTAILS_TRUE_BRANCH": 0.70,
        "EXACT_BOOLEAN_RELATION_ENTAILS_FALSE_BRANCH": 0.70,
        "EXACT_CONDITIONAL_EQUALITY_ENTAILS_OUTCOME_SET": 0.68,
    }
    if dominates and dreason in mapped:
        score = mapped[dreason] + (0.03 if anchor else -0.08)
        return {
            "score": max(0.0, min(0.95, score)), "reason": dreason,
            "observable_anchor_preserved": bool(anchor), "symbol_coverage": round(symbol_coverage, 4),
        }

    reform = candidate.get("reformulation", {}) if isinstance(candidate.get("reformulation", {}), Mapping) else {}
    rkind = str(reform.get("kind", "")).upper()
    rmap = {
        "TERNARY_TRUE_BRANCH": 0.74, "TERNARY_FALSE_BRANCH": 0.74,
        "BICONDITIONAL_FORWARD": 0.72, "BICONDITIONAL_REVERSE": 0.72,
        "IMPLICATION_CONJUNCT": 0.64, "CONJUNCT": 0.62,
    }
    if rkind in rmap:
        score = rmap[rkind] + (0.03 if anchor else -0.08)
        return {
            "score": max(0.0, min(0.92, score)), "reason": f"REFORMULATION_{rkind}",
            "observable_anchor_preserved": bool(anchor), "symbol_coverage": round(symbol_coverage, 4),
        }

    # Fallback: reward preservation of the same caller-visible symbols and an
    # explicit observable anchor, while keeping the score below exact branch
    # recognition.  This lets source-exact LLM rewrites survive superficial
    # proof-shape changes without making arbitrary short consequences attractive.
    score = 0.30 + 0.45 * symbol_coverage + (0.12 if anchor else 0.0)
    if r"\old" in canonical_clause(str(parent.get("rendered_acsl", ""))) and r"\old" in canonical_clause(str(candidate.get("rendered_acsl", ""))):
        score += 0.04
    return {
        "score": round(max(0.0, min(0.86, score)), 4), "reason": "SYMBOL_AND_OBSERVABLE_RETENTION",
        "observable_anchor_preserved": bool(anchor), "symbol_coverage": round(symbol_coverage, 4),
    }

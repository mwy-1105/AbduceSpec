"""Semantics-preserving proof-shape reformulation for Stage E.

Stage E never weakens the verifier acceptance criterion.  This module derives a
small lattice of logical consequences from an already source-grounded ENSURES
candidate so WP can try proof shapes that are easier than one monolithic formula.
Every emitted clause is entailed by the parent candidate; no new precondition,
frame, loop contract, oracle fact, or benchmark-specific rule is introduced.
"""
from __future__ import annotations

COMPONENT_REVISION = "StageE.12.14"

import hashlib
import re
from typing import Any, Dict, List, Mapping, Sequence, Tuple

from stage_e_utils import as_mapping


def _sid(prefix: str, *parts: Any) -> str:
    blob = "\x1f".join(str(x) for x in parts)
    return f"{prefix}:{hashlib.sha256(blob.encode('utf-8', errors='replace')).hexdigest()[:20]}"


def _strip_outer(text: str) -> str:
    s = str(text or "").strip()
    changed = True
    while changed and len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        changed = False
        depth = 0
        quote = ""
        esc = False
        ok = True
        for i, ch in enumerate(s):
            if quote:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == quote:
                    quote = ""
                continue
            if ch in {'"', "'"}:
                quote = ch
            elif ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(s) - 1:
                    ok = False
                    break
        if ok and depth == 0:
            s = s[1:-1].strip()
            changed = True
    return s




def _quantifier_prefix(expr: str) -> Tuple[str, str]:
    """Split one ACSL quantifier binder from its predicate body.

    The binder semicolon is part of the logical expression.  Reformulating the
    body without preserving it can move bound variables out of scope, so every
    consequence transformation carries the exact binder prefix forward.
    """
    s = _strip_outer(expr)
    m = re.match(r"^(\\(?:forall|exists)\b[^;]*;\s*)(.+)$", s, re.S)
    if not m:
        return "", s
    return m.group(1), m.group(2).strip()


def _with_prefix(prefix: str, body: str) -> str:
    return f"{prefix}{body}" if prefix else body


def _contains_quantifier(expr: str) -> bool:
    return bool(re.search(r"\\(?:forall|exists)\b", str(expr or "")))


def _guarded_quantified_conjuncts(left: str, right: str, outer_prefix: str) -> List[Tuple[str, str]]:
    """Split G ==> Q.(A && B) without allowing Q's binders to escape.

    Both forall and exists distribute *as logical consequences* from a conjunction
    in the quantified body: Q.(A && B) entails Q.A and Q.B.  We only perform the
    split when the binder is syntactically explicit at the start of the RHS.
    """
    qprefix, qbody = _quantifier_prefix(_strip_outer(right))
    if not qprefix:
        return []
    parts = _split_top(qbody, "&&")
    if len(parts) <= 1:
        return []
    return [
        ("IMPLICATION_QUANTIFIED_CONJUNCT", _with_prefix(outer_prefix, f"({left}) ==> ({_with_prefix(qprefix, part)})"))
        for part in parts
    ]

def _split_top(expr: str, token: str) -> List[str]:
    s = str(expr or "")
    out: List[str] = []
    start = 0
    par = br = brc = 0
    quote = ""
    esc = False
    i = 0
    while i < len(s):
        ch = s[i]
        if quote:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == quote:
                quote = ""
            i += 1
            continue
        if ch in {'"', "'"}:
            quote = ch; i += 1; continue
        if ch == "(": par += 1
        elif ch == ")": par = max(0, par - 1)
        elif ch == "[": br += 1
        elif ch == "]": br = max(0, br - 1)
        elif ch == "{": brc += 1
        elif ch == "}": brc = max(0, brc - 1)
        elif par == 0 and br == 0 and brc == 0 and s.startswith(token, i):
            out.append(s[start:i].strip())
            i += len(token)
            start = i
            continue
        i += 1
    if out:
        out.append(s[start:].strip())
    return [x for x in out if x]


def _top_ternary(expr: str) -> Tuple[str, str, str] | None:
    s = _strip_outer(expr)
    par = br = brc = 0
    quote = ""; esc = False
    qpos = -1; nested = 0
    for i, ch in enumerate(s):
        if quote:
            if esc: esc = False
            elif ch == "\\": esc = True
            elif ch == quote: quote = ""
            continue
        if ch in {'"', "'"}: quote = ch; continue
        if ch == "(": par += 1
        elif ch == ")": par = max(0, par - 1)
        elif ch == "[": br += 1
        elif ch == "]": br = max(0, br - 1)
        elif ch == "{": brc += 1
        elif ch == "}": brc = max(0, brc - 1)
        elif par == br == brc == 0:
            if ch == "?":
                if qpos < 0: qpos = i
                else: nested += 1
            elif ch == ":" and qpos >= 0:
                if nested:
                    nested -= 1
                else:
                    return s[:qpos].strip(), s[qpos + 1:i].strip(), s[i + 1:].strip()
    return None


def _top_equality(expr: str) -> Tuple[str, str] | None:
    s = _strip_outer(expr)
    par = br = brc = 0
    quote = ""; esc = False
    i = 0
    while i < len(s) - 1:
        ch = s[i]
        if quote:
            if esc: esc = False
            elif ch == "\\": esc = True
            elif ch == quote: quote = ""
            i += 1; continue
        if ch in {'"', "'"}: quote = ch; i += 1; continue
        if ch == "(": par += 1
        elif ch == ")": par = max(0, par - 1)
        elif ch == "[": br += 1
        elif ch == "]": br = max(0, br - 1)
        elif ch == "{": brc += 1
        elif ch == "}": brc = max(0, brc - 1)
        elif par == br == brc == 0 and s.startswith("==", i):
            # Do not confuse implication/equivalence tokens.
            if i > 0 and s[i-1] in "<>=!":
                i += 1; continue
            return s[:i].strip(), s[i+2:].strip()
        i += 1
    return None


def _clone(parent: Mapping[str, Any], predicate: str, tag: str, rank: int) -> Dict[str, Any]:
    c = dict(parent)
    rendered = f"ensures {predicate.rstrip(';')};"
    c["candidate_id"] = _sid("e125rf", parent.get("candidate_id", ""), tag, rendered)
    c["rendered_acsl"] = rendered
    c["generation_strategy"] = f"CERTIFIED_CONSEQUENCE_{tag}"
    channels = list(parent.get("generation_channels", []) or [])
    if "PROOF_SHAPE_REFORMULATION" not in channels:
        channels.append("PROOF_SHAPE_REFORMULATION")
    c["generation_channels"] = channels
    c["parent_candidate_id"] = str(parent.get("candidate_id", ""))
    c["reformulation"] = {
        "policy": "BINDER_SAFE_LOGICALLY_ENTAILED_CONSEQUENCE_LATTICE_V2",
        "kind": tag,
        "parent_candidate_id": str(parent.get("candidate_id", "")),
        "rank": int(rank),
        "entailment_direction": "PARENT_IMPLIES_CHILD",
    }
    sr = dict(as_mapping(parent.get("source_recovery")))
    sr["priority"] = max(0.0, float(sr.get("priority", 0.0) or 0.0) - 0.15 * rank)
    c["source_recovery"] = sr
    return c


def expand_candidate_consequences(candidate: Mapping[str, Any], *, max_variants: int = 6) -> List[Dict[str, Any]]:
    if str(candidate.get("clause_kind", "")).upper() != "ENSURES":
        return []
    text = str(candidate.get("rendered_acsl", "") or "").strip()
    m = re.match(r"^\s*ensures\s+(.+);\s*$", text, re.S)
    if not m:
        return []
    pred = _strip_outer(m.group(1))
    prefix, body = _quantifier_prefix(pred)
    variants: List[Tuple[str, str]] = []

    # P && Q entails P and Q.  An outer quantifier is preserved exactly.  If a
    # nested binder occurs in a top-level term, _split_top keeps it intact when
    # parenthesized; an unparenthesized nested binder is left monolithic.
    if prefix or not _contains_quantifier(body):
        parts = _split_top(body, "&&")
        if len(parts) > 1:
            variants.extend(("CONJUNCT", _with_prefix(prefix, p)) for p in parts)

    # P <==> Q entails both implication directions.  Handle biconditional
    # BEFORE looking for ==> because the token <==> contains ==> as a suffix;
    # E12.3 could therefore emit malformed children such as ``P < ==> Q``.
    iff = _split_top(body, "<==>")
    if len(iff) == 2:
        left, right = iff
        variants.append(("BICONDITIONAL_FORWARD", _with_prefix(prefix, f"({left}) ==> ({right})")))
        variants.append(("BICONDITIONAL_REVERSE", _with_prefix(prefix, f"({right}) ==> ({left})")))
    else:
        # G ==> (A && B) entails each guarded conjunct.  If RHS starts with a
        # quantifier, split *inside that binder* and reattach it to every child.
        impl = _split_top(body, "==>")
        if len(impl) == 2:
            left, right = impl
            quantified = _guarded_quantified_conjuncts(left, right, prefix)
            if quantified:
                variants.extend(quantified)
            elif not _contains_quantifier(right):
                rparts = _split_top(_strip_outer(right), "&&")
                if len(rparts) > 1:
                    variants.extend(("IMPLICATION_CONJUNCT", _with_prefix(prefix, f"({left}) ==> ({p})")) for p in rparts)

    # x == (g ? a : b) entails guarded branch equalities.  Do not transform an
    # equality whose operands contain a binder we do not parse structurally.
    if not _contains_quantifier(body):
        eq = _top_equality(body)
        if eq is not None:
            lhs, rhs = eq
            ter = _top_ternary(rhs)
            ternary_side = "RHS"
            other = lhs
            if ter is None:
                ter = _top_ternary(lhs)
                ternary_side = "LHS"
                other = rhs
            if ter is not None:
                guard, yes, no = ter
                if ternary_side == "RHS":
                    variants.append(("TERNARY_TRUE_BRANCH", _with_prefix(prefix, f"({guard}) ==> ({other} == ({yes}))")))
                    variants.append(("TERNARY_FALSE_BRANCH", _with_prefix(prefix, f"!({guard}) ==> ({other} == ({no}))")))
                else:
                    variants.append(("TERNARY_TRUE_BRANCH", _with_prefix(prefix, f"({guard}) ==> (({yes}) == {other})")))
                    variants.append(("TERNARY_FALSE_BRANCH", _with_prefix(prefix, f"!({guard}) ==> (({no}) == {other})")))

    out: List[Dict[str, Any]] = []
    seen = set()
    for rank, (tag, child) in enumerate(variants, 1):
        key = re.sub(r"\s+", "", child)
        if not key or key in seen or key == re.sub(r"\s+", "", pred):
            continue
        # Final syntactic fail-close: a child containing a quantified variable
        # must retain the binder text that introduced it; we never invent names.
        if re.search(r"\\(?:forall|exists)\b", pred) and not re.search(r"\\(?:forall|exists)\b", child):
            continue
        seen.add(key)
        out.append(_clone(candidate, child, tag, rank))
        if len(out) >= max(0, int(max_variants)):
            break
    return out

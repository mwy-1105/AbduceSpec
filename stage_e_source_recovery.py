"""Deterministic observable-contract recovery for AbduceSpec StageE.12.14.

This module does not use an oracle or an LLM.  It mines only externally
observable consequences from Stage-D target packs and their source excerpts:
return identities/finite return sets, bounded-counter returns, pointer-output
relations, and externally visible state deltas.  By-value parameter preservation
facts are intentionally outside the candidate language.
"""
from __future__ import annotations

from collections import defaultdict
import hashlib
import re
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, MutableMapping, Optional, Sequence, Set, Tuple

from stage_e_build import SOURCE_RECOVERY_POLICY_VERSION, EVIDENCE_BRIDGE_POLICY_VERSION, C_KEYWORDS
from stage_e_evidence_bridge import stage_b_function_facts, transition_stage_b_support
from stage_e_utils import as_list, as_mapping, sorted_unique

COMPONENT_REVISION = "StageE.12.14"

_IDENT = re.compile(r"(?<![\\.>])\b[A-Za-z_]\w*\b")
_CALL = re.compile(r"(?<![\\\w])([A-Za-z_]\w*)\s*\(")
_SIMPLE_ATOM = re.compile(r"^[A-Za-z_]\w*(?:\s*(?:->|\.)\s*[A-Za-z_]\w*|\s*\[[^\]]+\])*$")


def _sid(prefix: str, *parts: Any) -> str:
    blob = "\x1f".join(str(x) for x in parts)
    return f"{prefix}:{hashlib.sha256(blob.encode('utf-8', errors='replace')).hexdigest()[:20]}"


def _compact(text: str) -> str:
    return re.sub(r"\s+", "", str(text or ""))


def _norm(text: str) -> str:
    return " ".join(str(text or "").split())

def _strip_outer_parens(expr: str) -> str:
    text=str(expr or "").strip()
    while len(text)>=2 and text[0]=="(" and text[-1]==")":
        depth=0; ok=True
        for i,ch in enumerate(text):
            if ch=="(": depth+=1
            elif ch==")":
                depth-=1
                if depth==0 and i!=len(text)-1: ok=False; break
                if depth<0: ok=False; break
        if not ok or depth!=0: break
        text=text[1:-1].strip()
    return text

def _ensures_body(text: str) -> str:
    m=re.match(r"^\s*ensures\s+(.+?)\s*;\s*$",str(text or ""),re.S)
    return m.group(1).strip() if m else str(text or "").strip()


def _strip_c_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    return re.sub(r"//[^\n]*", " ", text)


def _translate_literals(expr: str) -> str:
    value = str(expr or "").strip()
    value = re.sub(r"\btrue\b", r"\\true", value)
    value = re.sub(r"\bfalse\b", r"\\false", value)
    value = re.sub(r"\bNULL\b", r"\\null", value)
    return value


def _function_packs(stage_d: Mapping[str, Any]) -> Dict[str, List[Mapping[str, Any]]]:
    by_fn: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
    for pack in as_list(stage_d.get("target_packs")):
        if isinstance(pack, Mapping) and str(pack.get("target_function", "")):
            by_fn[str(pack.get("target_function"))].append(pack)
    return dict(by_fn)


def _choose_pack(packs: Sequence[Mapping[str, Any]]) -> Mapping[str, Any]:
    for pack in packs:
        if str(pack.get("interface_slot", "")).upper() == "ENSURES":
            return pack
    return packs[0] if packs else {}


def _parameter_records(pack: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    fn = as_mapping(pack.get("function"))
    values = as_list(fn.get("parameters")) or as_list(as_mapping(pack.get("function_summary")).get("parameters"))
    return [x for x in values if isinstance(x, Mapping)]


def _parameter_names(pack: Mapping[str, Any]) -> Set[str]:
    return {str(x.get("name", "")) for x in _parameter_records(pack) if str(x.get("name", ""))}


def _pointer_parameter_names(pack: Mapping[str, Any]) -> Set[str]:
    out: Set[str] = set()
    for rec in _parameter_records(pack):
        name = str(rec.get("name", ""))
        try:
            depth = int(rec.get("pointer_depth", 0) or 0)
        except (TypeError, ValueError):
            depth = 0
        decl = str(rec.get("declaration", ""))
        if name and (depth > 0 or "*" in decl or bool(rec.get("array", False))):
            out.add(name)
    return out


def _by_value_parameter_names(pack: Mapping[str, Any]) -> Set[str]:
    return _parameter_names(pack) - _pointer_parameter_names(pack)


def _local_names(pack: Mapping[str, Any]) -> Set[str]:
    return {str(x) for x in as_list(as_mapping(pack.get("function_summary")).get("local_symbols")) if str(x)}


def _reserved_identifiers(expr: str) -> Set[str]:
    # Field names after . / -> are deliberately not returned by _IDENT because
    # of its negative look-behind.  Type names in casts remain; tolerate common
    # primitive/typedef-looking forms conservatively in _expression_is_closed.
    return set(_IDENT.findall(expr))


def _has_residual_c_call(expr: str) -> bool:
    for name in _CALL.findall(expr):
        if name not in {"old", "at", "sizeof"}:
            return True
    return False


def _expression_is_closed(expr: str, pack: Mapping[str, Any], *, allow_locals: bool = False) -> bool:
    value = str(expr or "").strip()
    if not value or ";" in value or "{" in value or "}" in value:
        return False
    if _has_residual_c_call(value):
        return False
    locals_ = _local_names(pack)
    if not allow_locals and any(re.search(rf"\b{re.escape(x)}\b", value) for x in locals_):
        return False
    params = _parameter_names(pack)
    tolerated = set(C_KEYWORDS) | {
        "size_t", "ssize_t", "uint8_t", "uint16_t", "uint32_t", "uint64_t",
        "int8_t", "int16_t", "int32_t", "int64_t", "uintptr_t", "intptr_t",
        "time_t", "bool", "integer", "Pre",
    }
    # Upper-case identifiers are normally compile-time macros/constants and are
    # safe to leave to Frama-C.  Unknown lower-case names are treated as locals.
    for ident in _reserved_identifiers(value):
        if ident in params or ident in tolerated or ident.startswith("\\"):
            continue
        if ident in locals_:
            return False
        if ident.isupper() or re.match(r"^[A-Z][A-Z0-9_]*$", ident):
            continue
        # Struct/typedef names occur primarily in casts.  Accept an identifier
        # if immediately preceded by "struct " or followed by pointer stars in
        # a parenthesized cast.
        if re.search(rf"\bstruct\s+{re.escape(ident)}\b", value):
            continue
        if re.search(rf"\(\s*(?:unsigned\s+|signed\s+)?{re.escape(ident)}\s*\*?\s*\)", value):
            continue
        # Field identifiers were filtered above; remaining unknown names fail.
        return False
    return True


def _simple_local_environment(pack: Mapping[str, Any]) -> Dict[str, str]:
    """Collect path-independent single-assignment local definitions."""
    locals_ = _local_names(pack)
    defs: Dict[str, List[str]] = defaultdict(list)
    for tr in as_list(pack.get("semantic_transitions")):
        if not isinstance(tr, Mapping) or str(tr.get("fact_type", "")).upper() != "WRITE":
            continue
        if as_list(tr.get("path_predicates")):
            continue
        target = str(tr.get("target", "")).strip()
        value = str(tr.get("value", "")).strip()
        if target in locals_ and value:
            defs[target].append(value)
    env: Dict[str, str] = {}
    source = _strip_c_comments(str(pack.get("source_excerpt", "")))
    for name, values in defs.items():
        unique = sorted_unique(values)
        # A local is substitutable only when source syntax also indicates one
        # definition and no later assignment/increment.  This prevents a loop
        # counter's initializer (n=0) from being substituted into `return n`.
        lhs_assigns = len(re.findall(rf"\b{re.escape(name)}\s*(?:=|\+=|-=|\+\+|--)", source))
        prefix_inc = len(re.findall(rf"(?:\+\+|--)\s*\b{re.escape(name)}\b", source))
        if len(unique) == 1 and name not in unique[0] and lhs_assigns + prefix_inc <= 1:
            env[name] = unique[0]
    # Resolve acyclic chains with a small fixed point.
    for _ in range(max(1, len(env))):
        changed = False
        for name, value in list(env.items()):
            new = value
            for other, replacement in env.items():
                if other == name:
                    continue
                new = re.sub(rf"\b{re.escape(other)}\b", f"({replacement})", new)
            if new != value:
                env[name] = new
                changed = True
        if not changed:
            break
    return env


def _resolve_locals(expr: str, env: Mapping[str, str], pack: Mapping[str, Any]) -> Optional[str]:
    value = str(expr or "").strip()
    if not value:
        return None
    for _ in range(max(1, len(env) + 1)):
        changed = False
        for name, replacement in env.items():
            new = re.sub(rf"\b{re.escape(name)}\b", f"({replacement})", value)
            if new != value:
                value = new
                changed = True
        if not changed:
            break
    value = _translate_literals(value)
    return value if _expression_is_closed(value, pack) else None


def _insertion_for(pack: Mapping[str, Any], source_path: str) -> Dict[str, Any]:
    fn = as_mapping(pack.get("function"))
    line = int(fn.get("original_line", fn.get("line", 0)) or 0)
    fid = str(pack.get("target_function_id", "") or fn.get("function_id", "") or fn.get("entity_id", ""))
    return {
        "source_path": source_path,
        "anchor_entity_id": fid,
        "function_original_line": line,
        "entity_original_line": line,
        "placement": "BEFORE_FUNCTION_DEFINITION",
    }


def _candidate(pack: Mapping[str, Any], source_path: str, expression: str, *, strategy: str, evidence: Sequence[str], priority: float) -> Dict[str, Any]:
    fname = str(pack.get("target_function", ""))
    fid = str(pack.get("target_function_id", ""))
    rendered = f"ensures {expression.strip().rstrip(';')};"
    cid = _sid("e80legacy", fid, rendered, strategy)
    return {
        "candidate_id": cid,
        "target_pack_id": str(pack.get("target_pack_id", "")),
        "target_function_id": fid,
        "target_function": fname,
        "target_entity_id": str(pack.get("target_entity_id", "") or fid),
        "target_entity_kind": "FUNCTION",
        "clause_kind": "ENSURES",
        "rendered_acsl": rendered,
        "insertion": _insertion_for(pack, source_path),
        "status": "STATICALLY_ADMISSIBLE",
        "certification_state": "UNCERTIFIED",
        "generation_strategy": strategy,
        "generation_channels": ["RESIDUAL_SOURCE_RECOVERY"],
        "source_recovery": {
            "policy_version": SOURCE_RECOVERY_POLICY_VERSION,
            "strategy": strategy,
            "evidence_ids": sorted_unique(evidence),
            "priority": float(priority),
            "interface_observable": True,
        },
    }


def _return_cases(pack: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    cases = [x for x in as_list(as_mapping(pack.get("function_summary")).get("return_cases")) if isinstance(x, Mapping)]
    if cases:
        return cases
    out = []
    for tr in as_list(pack.get("semantic_transitions")):
        if isinstance(tr, Mapping) and str(tr.get("fact_type", "")).upper() == "RETURN":
            out.append({
                "expression": str(tr.get("expression", "") or tr.get("value", "")),
                "path_predicate": " && ".join(str(x) for x in as_list(tr.get("path_predicates")) if str(x)) or "1",
                "return_fact_id": str(tr.get("relation_id", "") or tr.get("transition_id", "")),
                "original_line": tr.get("original_line"),
            })
    return out


def _finite_return_candidate(pack: Mapping[str, Any], source_path: str) -> Optional[Dict[str, Any]]:
    env = _simple_local_environment(pack)
    values: List[str] = []
    evidence: List[str] = []
    for case in _return_cases(pack):
        expr = _resolve_locals(str(case.get("expression", "")), env, pack)
        if not expr:
            return None
        values.append(expr)
        evidence.append(str(case.get("return_fact_id", "")))
    unique: List[str] = []
    seen = set()
    for value in values:
        key = _compact(value)
        if key not in seen:
            seen.add(key); unique.append(value)
    if not unique or len(unique) > 4:
        return None
    # One exact return expression is especially valuable for pointer-return APIs.
    if len(unique) == 1:
        expr = unique[0]
        # Reject identity of a by-value input.  Pointer identity (e.g. strcpy)
        # is externally observable and retained.
        if _compact(expr) in {_compact(x) for x in _by_value_parameter_names(pack)}:
            return None
        return _candidate(pack, source_path, f"\\result == ({expr})", strategy="EXACT_RETURN_EXPRESSION", evidence=evidence, priority=9.0)
    # Avoid encoding the complete boolean domain as a vacuous return-set fact.
    normalized = {_compact(_translate_literals(x)) for x in unique}
    if ({r"\\true", r"\\false"} <= normalized) or ({"0", "1"} <= normalized):
        return None
    disj = " || ".join(f"(\\result == ({x}))" for x in unique)
    return _candidate(pack, source_path, f"({disj})", strategy="FINITE_RETURN_SET", evidence=evidence, priority=10.0 - 0.5 * len(unique))


def _full_function_source(pack: Mapping[str, Any], source_path: str) -> str:
    """Recover the complete original function text for source-level lifting.

    Stage-D ``source_excerpt`` is intentionally bounded and can omit declarations
    or loop tails in larger functions.  Residual recovery is allowed to read the
    original C input already supplied to Stage E, so prefer exact function line
    spans and fall back to a brace-aware name search.  No generated preview C is
    consulted.
    """
    fallback = str(pack.get("source_excerpt", "") or "")
    try:
        raw = Path(source_path).read_text(encoding="utf-8", errors="replace")
    except Exception:
        return fallback
    fn = as_mapping(pack.get("function"))
    try:
        start = int(fn.get("original_line", fn.get("line", 0)) or 0)
    except (TypeError, ValueError):
        start = 0
    end = 0
    for key in ("original_end_line", "end_line", "original_body_end_line", "body_end_line"):
        try:
            end = max(end, int(fn.get(key, 0) or 0))
        except (TypeError, ValueError):
            pass
    if start > 0 and end >= start:
        lines = raw.splitlines()
        lo, hi = max(0, start - 1), min(len(lines), end)
        if lo < hi:
            return "\n".join(lines[lo:hi])

    name = str(pack.get("target_function", "") or "").strip()
    if not name:
        return fallback
    pat = re.compile(r"\b" + re.escape(name) + r"\s*\(")
    for m in pat.finditer(raw):
        brace = raw.find("{", m.end())
        semi = raw.find(";", m.end())
        if brace < 0 or (semi >= 0 and semi < brace):
            continue
        line_start = raw.rfind("\n", 0, m.start()) + 1
        i, depth, state, escaped = brace, 0, "CODE", False
        while i < len(raw):
            ch = raw[i]; nxt = raw[i+1] if i + 1 < len(raw) else ""
            if state == "LINE":
                if ch == "\n": state = "CODE"
            elif state == "BLOCK":
                if ch == "*" and nxt == "/": state = "CODE"; i += 1
            elif state in {"STR", "CHR"}:
                if escaped: escaped = False
                elif ch == "\\": escaped = True
                elif (state == "STR" and ch == '"') or (state == "CHR" and ch == "'"): state = "CODE"
            else:
                if ch == "/" and nxt == "/": state = "LINE"; i += 1
                elif ch == "/" and nxt == "*": state = "BLOCK"; i += 1
                elif ch == '"': state = "STR"
                elif ch == "'": state = "CHR"
                elif ch == "{": depth += 1
                elif ch == "}":
                    depth -= 1
                    if depth == 0:
                        return raw[line_start:i+1]
            i += 1
    return fallback


def _bounded_counter_candidate(pack: Mapping[str, Any], source_path: str) -> Optional[Dict[str, Any]]:
    text = _strip_c_comments(_full_function_source(pack, source_path))
    # Require that the returned expression is exactly the loop counter.
    returns = _return_cases(pack)
    if len(returns) != 1:
        return None
    returned = str(returns[0].get("expression", "")).strip()
    if not re.match(r"^[A-Za-z_]\w*$", returned):
        return None
    name = returned
    scalar_type = r"(?:size_t|ssize_t|ptrdiff_t|u?int(?:8|16|32|64)_t|[A-Za-z_]\w*_t|unsigned(?:\s+(?:char|short|int|long|long\s+long))?|signed(?:\s+(?:char|short|int|long|long\s+long))?|int|long(?:\s+long)?|short)"
    init = re.search(rf"\b(?:const\s+)?{scalar_type}\s+{re.escape(name)}\s*=\s*(0|1)\s*;", text)
    if not init:
        return None
    loop = re.search(rf"\b(?:while|for)\s*\([^;{{}}]*?\b{re.escape(name)}\s*<\s*\(?\s*([^;&|)]+?)\s*\)?(?:\s*&&|\s*\)|\s*;)", text)
    if not loop:
        return None
    bound = loop.group(1).strip()
    if not bound or not _expression_is_closed(bound, pack):
        return None
    if not re.search(rf"(?:\b{re.escape(name)}\s*\+\+|\+\+\s*{re.escape(name)}\b|\b{re.escape(name)}\s*\+=\s*1\b)", text):
        return None
    initial = int(init.group(1))
    upper = f"({bound})"
    # At exit after unit increments from an invariant counter < bound, counter
    # may equal bound.  This is deliberately <= rather than <.
    expr = f"\\result >= {initial} && \\result <= {upper}"
    return _candidate(pack, source_path, expr, strategy="BOUNDED_COUNTER_RETURN_RANGE", evidence=[str(returns[0].get("return_fact_id", ""))], priority=8.5)


def _oldify_pointer_reads(expr: str, pointer_params: Set[str]) -> str:
    value = str(expr or "")
    # Oldify maximal pointer-rooted lvalues.  This intentionally handles common
    # field/array paths without rewriting scalar parameters/constants.
    pattern = re.compile(r"\b(" + "|".join(re.escape(x) for x in sorted(pointer_params, key=len, reverse=True)) + r")\s*(?:->\s*[A-Za-z_]\w*|\[[^\]]+\])+(?:\s*(?:->|\.)\s*[A-Za-z_]\w*|\[[^\]]+\])*" ) if pointer_params else None
    if pattern:
        value = pattern.sub(lambda m: f"\\old({m.group(0)})", value)
    return value


def _simple_pointer_output_candidates(pack: Mapping[str, Any], source_path: str) -> List[Dict[str, Any]]:
    out: List[Dict[str, Any]] = []
    ptrs = _pointer_parameter_names(pack)
    if not ptrs:
        return out
    env = _simple_local_environment(pack)
    returns = _return_cases(pack)
    # Only use a success guard when the function has an explicit true/1 return.
    success_values = set()
    for case in returns:
        resolved = _resolve_locals(str(case.get("expression", "")), env, pack)
        if resolved:
            success_values.add(_compact(resolved))
    success_guard = "\\result" if (r"\\true" in success_values or "1" in success_values) else ""
    for tr in as_list(pack.get("semantic_transitions")):
        if not isinstance(tr, Mapping) or str(tr.get("fact_type", "")).upper() != "WRITE":
            continue
        target = str(tr.get("target", "")).strip()
        value = str(tr.get("value", "")).strip()
        if not target or not value:
            continue
        # Dereferenced pointer output: *out or out[...]
        root = ""
        m = re.match(r"^\(?\*\s*([A-Za-z_]\w*)\)?$", target)
        if m:
            root = m.group(1)
        else:
            m = re.match(r"^([A-Za-z_]\w*)\s*\[", target)
            if m:
                root = m.group(1)
        if root not in ptrs:
            continue
        resolved = _resolve_locals(value, env, pack)
        if not resolved:
            continue
        paths = [str(x) for x in as_list(tr.get("path_predicates")) if str(x)]
        # A conditional output write cannot be lifted to an unconditional
        # interface fact unless an externally observable success result guards
        # it.  Local/path predicates are deliberately not exported.
        if paths and not success_guard:
            continue
        rhs = _oldify_pointer_reads(resolved, ptrs)
        lhs = f"*{root}" if target.startswith("*") or target.startswith("(*") else target
        relation = f"({lhs} == ({rhs}))"
        if success_guard:
            relation = f"({success_guard} ==> {relation})"
        ev = [str(tr.get("relation_id", "") or tr.get("transition_id", ""))]
        out.append(_candidate(pack, source_path, relation, strategy="POINTER_OUTPUT_RELATION", evidence=ev, priority=7.5))
    return out


def _simple_external_state_candidates(pack: Mapping[str, Any], source_path: str) -> List[Dict[str, Any]]:
    """Recover compact success-guarded pointer-field assignments.

    Only direct pointer-rooted field targets are considered; array contents and
    by-value parameters are excluded.  This channel is intentionally narrow
    because it exists to give proof scaffolding a useful state-transition target,
    not to recreate the full Stage-D search lattice.
    """
    out: List[Dict[str, Any]] = []
    ptrs = _pointer_parameter_names(pack)
    if not ptrs:
        return out
    env = _simple_local_environment(pack)
    success_values = set()
    for case in _return_cases(pack):
        resolved = _resolve_locals(str(case.get("expression", "")), env, pack)
        if resolved:
            success_values.add(_compact(resolved))
    success_guard = "\\result" if (r"\\true" in success_values or "1" in success_values) else ""
    for tr in as_list(pack.get("semantic_transitions")):
        if not isinstance(tr, Mapping) or str(tr.get("fact_type", "")).upper() != "WRITE":
            continue
        target = str(tr.get("target", "")).strip()
        value = str(tr.get("value", "")).strip()
        root_match = re.match(r"^([A-Za-z_]\w*)\s*->\s*[A-Za-z_]\w*$", target)
        if not root_match or root_match.group(1) not in ptrs:
            continue
        resolved = _resolve_locals(value, env, pack)
        if not resolved:
            continue
        # If RHS reads the target object, describe it in pre-state.  This is a
        # conservative substitution for direct assignment transitions.
        rhs = _oldify_pointer_reads(resolved, ptrs)
        relation = f"({target} == ({rhs}))"
        paths = [str(x) for x in as_list(tr.get("path_predicates")) if str(x)]
        if success_guard:
            relation = f"({success_guard} ==> {relation})"
        elif paths:
            # Path predicates often refer to locals and are therefore avoided;
            # a candidate without an externally observable success discriminator
            # would overstate the transition.
            continue
        ev = [str(tr.get("relation_id", "") or tr.get("transition_id", ""))]
        out.append(_candidate(pack, source_path, relation, strategy="EXTERNAL_STATE_RELATION", evidence=ev, priority=6.5))
    return out



def _resolved_return_records(pack: Mapping[str, Any]) -> List[Dict[str, Any]]:
    env = _simple_local_environment(pack)
    out: List[Dict[str, Any]] = []
    for case in _return_cases(pack):
        expr = _resolve_locals(str(case.get("expression", "")), env, pack)
        if not expr:
            continue
        out.append({
            "value": expr,
            "key": _compact(_translate_literals(expr)),
            "original_line": int(case.get("original_line", 0) or 0),
            "fact_id": str(case.get("return_fact_id", "")),
            "path_predicate": str(case.get("path_predicate", "") or "1"),
        })
    return out


def _failure_preservation_candidates(
    pack: Mapping[str, Any], source_path: str, *, stage_b_facts: Sequence[Mapping[str, Any]] = ()
) -> List[Dict[str, Any]]:
    """Recover no-effect-on-early-return relations for pointer-rooted fields.

    This is safe as a *candidate* because WP remains the truth authority.  The
    syntactic gate is conservative: a return value is used only if every source
    return carrying that value occurs before the first write to the field.
    """
    ptrs = _pointer_parameter_names(pack)
    returns = _resolved_return_records(pack)
    if not ptrs or len(returns) < 2:
        return []
    writes: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
    for tr in as_list(pack.get("semantic_transitions")):
        if not isinstance(tr, Mapping) or str(tr.get("fact_type", "")).upper() != "WRITE":
            continue
        target = str(tr.get("target", "")).strip()
        m = re.match(r"^([A-Za-z_]\w*)\s*->\s*[A-Za-z_]\w*$", target)
        if not m or m.group(1) not in ptrs:
            continue
        writes[target].append(tr)
    out: List[Dict[str, Any]] = []
    by_value: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    for ret in returns:
        by_value[ret["key"]].append(ret)
    for target, transitions in writes.items():
        lines = [int(t.get("original_line", 0) or 0) for t in transitions if int(t.get("original_line", 0) or 0) > 0]
        if not lines:
            continue
        first_write = min(lines)
        for key, records in by_value.items():
            rlines = [int(r.get("original_line", 0) or 0) for r in records]
            if not rlines or any(x <= 0 or x >= first_write for x in rlines):
                continue
            # Do not emit a guard for a value that is the only possible return.
            if len(by_value) <= 1:
                continue
            value = records[0]["value"]
            relation = f"((\\result == ({value})) ==> ({target} == \\old({target})))"
            evidence = [str(r.get("fact_id", "")) for r in records]
            for tr in transitions:
                evidence.append(str(tr.get("relation_id", "") or tr.get("transition_id", "")))
                evidence.extend(transition_stage_b_support(tr, stage_b_facts))
            cand = _candidate(
                pack, source_path, relation,
                strategy="EARLY_RETURN_STATE_PRESERVATION",
                evidence=sorted_unique(evidence), priority=8.2,
            )
            cand["source_recovery"]["guard_return_value"] = value
            cand["source_recovery"]["preserved_target"] = target
            cand["source_recovery"]["stage_b_bridge_policy"] = EVIDENCE_BRIDGE_POLICY_VERSION
            out.append(cand)
    return out


def _loop_insertion_for(pack: Mapping[str, Any], source_path: str, loop_line: int) -> Dict[str, Any]:
    fn = as_mapping(pack.get("function"))
    fline = int(fn.get("original_line", fn.get("line", 0)) or 0)
    return {
        "source_path": source_path,
        "anchor_entity_id": str(pack.get("target_entity_id", "") or pack.get("target_function_id", "")),
        "function_original_line": fline,
        "entity_original_line": int(loop_line),
        "placement": "BEFORE_LOOP",
    }


def _loop_prefix_copy_candidates(pack: Mapping[str, Any], source_path: str) -> List[Dict[str, Any]]:
    """Recover a generic prefix-copy invariant for simple indexed copy loops."""
    if str(pack.get("interface_slot", "")).upper().replace(" ", "_") not in {"LOOP_INVARIANT", "INVARIANT"}:
        return []
    excerpt = _strip_c_comments(str(pack.get("source_excerpt", "")))
    fn = as_mapping(pack.get("function"))
    base_line = int(fn.get("original_line", fn.get("line", 0)) or 0)
    if not excerpt or base_line <= 0:
        return []
    ptrs = _pointer_parameter_names(pack)
    init = re.search(r"\b(?:size_t|ssize_t|unsigned(?:\s+\w+)?|signed(?:\s+\w+)?|int|long(?:\s+long)?|short)\s+([A-Za-z_]\w*)\s*=\s*0\s*;", excerpt)
    if not init:
        return []
    idx = init.group(1)
    header = re.search(rf"\b(?:while|for)\s*\([^)]*\b{re.escape(idx)}\s*<\s*([^;&|)]+)", excerpt)
    if not header:
        return []
    if not re.search(rf"(?:\b{re.escape(idx)}\s*\+\+|\+\+\s*{re.escape(idx)}\b|\b{re.escape(idx)}\s*\+=\s*1\b)", excerpt):
        return []
    # Keep this channel to direct indexed assignments A[i] = expr(B[i]).
    assign = re.search(rf"\b([A-Za-z_]\w*)\s*\[\s*{re.escape(idx)}\s*\]\s*=\s*([^;]+);", excerpt)
    if not assign:
        return []
    dst, rhs = assign.group(1), assign.group(2).strip()
    if dst not in ptrs:
        return []
    if _has_residual_c_call(rhs) or "?" in rhs:
        return []
    rhs_k = re.sub(rf"\b{re.escape(idx)}\b", "k", rhs)
    # Pre-state every pointer-rooted indexed read except the destination.  WP
    # rejects the candidate if aliasing makes the invariant unjustified.
    for root in sorted(ptrs - {dst}, key=len, reverse=True):
        rhs_k = re.sub(
            rf"\b{re.escape(root)}\s*\[\s*k\s*\]",
            lambda m: f"\\at({m.group(0)},Pre)", rhs_k,
        )
    bound = header.group(1).strip()
    if not bound:
        return []
    # We intentionally use the loop index itself as the prefix boundary.  This
    # form is reusable across memcpy-like loops, array transforms, and simple
    # copy kernels without naming any benchmark or function.
    pred = f"\\forall integer k; 0 <= k < {idx} ==> {dst}[k] == ({rhs_k})"
    loop_line = int(as_mapping(pack.get("loop")).get("original_line", 0) or 0)
    if loop_line <= 0:
        loop_line = base_line + excerpt[:header.start()].count("\n")
    rendered = f"loop invariant {pred};"
    cid = _sid("e80loopcopy", str(pack.get("target_pack_id", "")), rendered)
    return [{
        "candidate_id": cid,
        "target_pack_id": str(pack.get("target_pack_id", "")),
        "target_function_id": str(pack.get("target_function_id", "")),
        "target_function": str(pack.get("target_function", "")),
        "target_entity_id": str(pack.get("target_entity_id", "") or pack.get("target_function_id", "")),
        "target_entity_kind": "LOOP",
        "clause_kind": "LOOP_INVARIANT",
        "rendered_acsl": rendered,
        "insertion": _loop_insertion_for(pack, source_path, loop_line),
        "status": "STATICALLY_ADMISSIBLE",
        "certification_state": "UNCERTIFIED",
        "generation_strategy": "PREFIX_COPY_LOOP_INVARIANT",
        "generation_channels": ["RESIDUAL_SOURCE_RECOVERY", "LOOP_STRUCTURE"],
        "source_recovery": {
            "policy_version": SOURCE_RECOVERY_POLICY_VERSION,
            "strategy": "PREFIX_COPY_LOOP_INVARIANT",
            "priority": 8.8,
            "interface_observable": False,
            "proof_relevant_loop_summary": True,
            "index": idx,
            "bound": bound,
            "destination": dst,
        },
    }]

def _semantic_key(candidate: Mapping[str, Any]) -> str:
    ins = as_mapping(candidate.get("insertion"))
    host = str(ins.get("anchor_entity_id", "") or candidate.get("target_function_id", ""))
    return _compact(host + "\x1f" + str(candidate.get("clause_kind", "")) + "\x1f" + str(candidate.get("rendered_acsl", "")))


def build_source_recovery_candidates(
    *,
    stage_d: Mapping[str, Any],
    source_path: str,
    baseline_candidate_ids: Sequence[str],
    stage_b: Mapping[str, Any] | None = None,
    residual_map: Mapping[str, Any] | None = None,
    max_candidates: int = 64,
) -> Dict[str, Any]:
    """Build an oracle-free, residual-role-directed semantic candidate basis."""
    stage_d_candidates = {
        str(x.get("candidate_id", "")): x for x in as_list(stage_d.get("candidates"))
        if isinstance(x, Mapping) and str(x.get("candidate_id", ""))
    }
    baseline_keys = {_semantic_key(stage_d_candidates[cid]) for cid in baseline_candidate_ids if cid in stage_d_candidates}
    def loose_clause_key(c: Mapping[str, Any]) -> str:
        ins = as_mapping(c.get("insertion"))
        host = str(ins.get("anchor_entity_id", "") or c.get("target_function_id", ""))
        rendered = re.sub(r"[\s()]", "", str(c.get("rendered_acsl", "")))
        return host + "\x1f" + str(c.get("clause_kind", "")).upper() + "\x1f" + rendered
    baseline_loose_keys = {loose_clause_key(stage_d_candidates[cid]) for cid in baseline_candidate_ids if cid in stage_d_candidates}

    residual_functions: Set[str] = set()
    residual_slots_by_fn: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
    if residual_map:
        residual_ids = set(str(x) for x in as_list(residual_map.get("residual_completion_slot_ids")) if str(x))
        for rec in as_list(residual_map.get("completion_records")):
            if not isinstance(rec, Mapping):
                continue
            if str(rec.get("completion_slot_id", "")) in residual_ids:
                fn = str(rec.get("function", ""))
                if fn:
                    residual_functions.add(fn)
                    residual_slots_by_fn[fn].append(rec)
        for rec in as_list(residual_map.get("demand_records")):
            if isinstance(rec, Mapping) and not bool(rec.get("covered_by_stage_d", False)):
                fn = str(rec.get("function", "") or rec.get("target_function", ""))
                if fn:
                    residual_functions.add(fn)

    stage_b_by_fn = stage_b_function_facts(stage_b or {})
    generated: List[Dict[str, Any]] = []
    diagnostics: List[Dict[str, Any]] = []
    by_fn = _function_packs(stage_d)
    for fname in sorted(by_fn):
        if residual_functions and fname not in residual_functions:
            continue
        packs = by_fn[fname]
        fn_pack = _choose_pack(packs)
        if not fn_pack or int(as_mapping(fn_pack.get("function")).get("original_line", 0) or 0) <= 0:
            continue
        facts = stage_b_by_fn.get(fname, [])
        raw: List[Optional[Dict[str, Any]]] = [
            _finite_return_candidate(fn_pack, source_path),
            _bounded_counter_candidate(fn_pack, source_path),
        ]
        raw.extend(_simple_pointer_output_candidates(fn_pack, source_path))
        raw.extend(_simple_external_state_candidates(fn_pack, source_path))
        raw.extend(_failure_preservation_candidates(fn_pack, source_path, stage_b_facts=facts))
        for pack in packs:
            raw.extend(_loop_prefix_copy_candidates(pack, source_path))
        for cand in raw:
            if not cand:
                continue
            key = _semantic_key(cand)
            if key in baseline_keys or loose_clause_key(cand) in baseline_loose_keys:
                diagnostics.append({"candidate_id": cand["candidate_id"], "target_function": fname, "status": "EXACT_OR_LOOSE_BASELINE_DUPLICATE"})
                continue
            rendered = str(cand.get("rendered_acsl", ""))
            kind = str(cand.get("clause_kind", "")).upper()
            observable = bool("\\result" in rendered or any(re.search(rf"(?:\*\s*{re.escape(p)}\b|\b{re.escape(p)}\s*->|\b{re.escape(p)}\s*\[)", rendered) for p in _pointer_parameter_names(fn_pack)))
            if kind != "LOOP_INVARIANT" and not observable:
                diagnostics.append({"candidate_id": cand["candidate_id"], "target_function": fname, "status": "NON_OBSERVABLE_REJECTED"})
                continue
            ev = as_mapping(cand.get("source_recovery"))
            cand["source_recovery"] = {**dict(ev), "stage_b_bridge_policy": EVIDENCE_BRIDGE_POLICY_VERSION, "stage_b_function_fact_count": len(facts)}
            generated.append(cand)

    uniq: Dict[str, Dict[str, Any]] = {}
    for cand in generated:
        key = _semantic_key(cand)
        current = uniq.get(key)
        if current is None or float(as_mapping(cand.get("source_recovery")).get("priority", 0.0)) > float(as_mapping(current.get("source_recovery")).get("priority", 0.0)):
            uniq[key] = cand
    ordered = sorted(
        uniq.values(),
        key=lambda c: (-float(as_mapping(c.get("source_recovery")).get("priority", 0.0)), str(c.get("target_function", "")), str(c.get("candidate_id", ""))),
    )[: max(0, int(max_candidates))]
    return {
        "policy_version": SOURCE_RECOVERY_POLICY_VERSION,
        "evidence_bridge_policy_version": EVIDENCE_BRIDGE_POLICY_VERSION,
        "candidates": ordered,
        "candidate_ids": [str(c.get("candidate_id")) for c in ordered],
        "num_candidates": len(ordered),
        "num_functions_considered": len(residual_functions or by_fn),
        "num_stage_b_bridge_facts": sum(len(v) for v in stage_b_by_fn.values()),
        "diagnostics": diagnostics,
        "llm_used": False,
        "oracle_used": False,
        "by_value_parameter_preservation_allowed": False,
    }


# ---------------------------------------------------------------------------
# StageE.12.14 evidence-atom recovery additions
# ---------------------------------------------------------------------------

def _e8_function_return_type(pack: Mapping[str, Any]) -> str:
    fn = as_mapping(pack.get("function"))
    for key in ("return_type", "result_type", "type"):
        v = str(fn.get(key, "") or "").strip()
        if v: return v
    decl = str(fn.get("declaration", "") or fn.get("signature", ""))
    m = re.match(r"^\s*(.*?)\s+[A-Za-z_]\w*\s*\(", decl)
    return m.group(1).strip() if m else ""


def _e8_returns_void(pack: Mapping[str, Any]) -> bool:
    typ = _e8_function_return_type(pack)
    if typ: return bool(re.match(r"^\s*void\s*$", typ))
    decl = str(as_mapping(pack.get("function")).get("declaration", "") or as_mapping(pack.get("function")).get("signature", ""))
    return bool(re.match(r"^\s*void\b", decl))


def _e8_generic_candidate(pack: Mapping[str, Any], source_path: str, rendered: str, *, kind: str, strategy: str, evidence: Sequence[str], priority: float, atom_ids: Sequence[str], completion_ids: Sequence[str], entity_line: int = 0, entity_id: str = "") -> Dict[str, Any]:
    kind = str(kind).upper()
    rendered = str(rendered).strip()
    fid = str(pack.get("target_function_id", "")); fn = str(pack.get("target_function", ""))
    if kind == "ENSURES" and not rendered.startswith("ensures "): rendered = f"ensures {rendered.rstrip(';')};"
    if kind == "LOOP_INVARIANT" and not rendered.startswith("loop invariant "): rendered = f"loop invariant {rendered.rstrip(';')};"
    if kind == "LOOP_ASSIGNS" and not rendered.startswith("loop assigns "): rendered = f"loop assigns {rendered.rstrip(';')};"
    if kind == "ASSIGNS" and not rendered.startswith("assigns "): rendered = f"assigns {rendered.rstrip(';')};"
    cid = _sid("e80src", fid, entity_id, kind, rendered, strategy)
    ins = _insertion_for(pack, source_path)
    if kind.startswith("LOOP_"):
        line = int(entity_line or as_mapping(pack.get("loop")).get("original_line", 0) or 0)
        if line > 0: ins = _loop_insertion_for(pack, source_path, line)
        if entity_id: ins["anchor_entity_id"] = entity_id
    return {
        "candidate_id": cid, "target_pack_id": str(pack.get("target_pack_id", "")),
        "target_function_id": fid, "target_function": fn,
        "target_entity_id": entity_id or str(pack.get("target_entity_id", "") or fid),
        "target_entity_kind": "LOOP" if kind.startswith("LOOP_") else "FUNCTION",
        "clause_kind": kind, "rendered_acsl": rendered, "insertion": ins,
        "status": "STATICALLY_ADMISSIBLE", "certification_state": "UNCERTIFIED",
        "generation_strategy": strategy,
        "generation_channels": ["SEMANTIC_GAP_RECOVERY", "CROSS_STAGE_EVIDENCE"],
        "semantic_gap": {"atom_ids": sorted_unique(atom_ids), "completion_slot_ids": sorted_unique(completion_ids)},
        "source_recovery": {"policy_version": SOURCE_RECOVERY_POLICY_VERSION, "strategy": strategy, "evidence_ids": sorted_unique(evidence), "priority": float(priority), "interface_observable": kind in {"ENSURES","ASSIGNS"}},
    }


def _e8_pack_index(stage_d: Mapping[str, Any]) -> Dict[Tuple[str, str], Mapping[str, Any]]:
    out: Dict[Tuple[str,str], Mapping[str,Any]] = {}
    for p in as_list(stage_d.get("target_packs")):
        if not isinstance(p, Mapping): continue
        fn = str(p.get("target_function", "")); entity = str(p.get("target_entity_id", "") or p.get("target_function_id", "")); slot = str(p.get("interface_slot", "")).upper().replace(" ","_")
        if fn:
            out.setdefault((fn, entity), p)
            out.setdefault((fn, slot), p)
            out.setdefault((fn, ""), p)
    return out


def _e8_find_pack(stage_d: Mapping[str, Any], atom: Mapping[str, Any]) -> Mapping[str, Any]:
    fn = str(atom.get("function", "")); entity = str(atom.get("target_entity_id", "")); ak = str(atom.get("atom_kind", ""))
    desired = {"RETURN":"ENSURES", "WRITE":"ENSURES", "PATH_STABILITY":"ENSURES", "LOOP_FRAME":"LOOP_ASSIGNS", "LOOP_CONTROL":"LOOP_INVARIANT", "FUNCTION_FRAME":"ASSIGNS"}.get(ak, "")
    packs = [p for p in as_list(stage_d.get("target_packs")) if isinstance(p, Mapping) and str(p.get("target_function", ""))==fn]
    for p in packs:
        if entity and str(p.get("target_entity_id", "")) == entity and (not desired or str(p.get("interface_slot","")).upper().replace(" ","_")==desired): return p
    for p in packs:
        if not desired or str(p.get("interface_slot","")).upper().replace(" ","_")==desired: return p
    return packs[0] if packs else {}


def _e8_pointer_offset_return(pack: Mapping[str, Any], source_path: str, atom: Mapping[str, Any]) -> Optional[Dict[str, Any]]:
    text = _strip_c_comments(str(pack.get("source_excerpt", "")))
    # Handles APIs returning NULL or base + loop_index without exporting a local.
    rets = re.findall(r"\breturn\s+([^;]+);", text)
    null_seen = any((_compact(x) in {"NULL", "0"}) or (_compact(_translate_literals(x)) in {r"\null", r"\\null"}) for x in rets)
    for expr in rets:
        m = re.match(r"\s*\(?\s*([A-Za-z_]\w*)\s*\+\s*([A-Za-z_]\w*)\s*\)?\s*$", expr)
        if not m: continue
        base, idx = m.groups()
        if base not in _pointer_parameter_names(pack): continue
        hm = re.search(rf"\b(?:while|for)\s*\([^)]*\b{re.escape(idx)}\s*<\s*([^;&|)]+)", text)
        if not hm: continue
        bound = hm.group(1).strip()
        if not _expression_is_closed(bound, pack): continue
        core = f"(\\exists integer k; 0 <= k < ({bound}) && \\result == {base} + k)"
        pred = f"(\\result == \\null || {core})" if null_seen else core
        return _e8_generic_candidate(pack, source_path, pred, kind="ENSURES", strategy="POINTER_RETURN_OFFSET_DOMAIN", evidence=as_list(atom.get("evidence_ids")), priority=8.9, atom_ids=[str(atom.get("atom_id"))], completion_ids=as_list(atom.get("completion_slot_ids")))
    return None



# ---------------------------------------------------------------------------
# StageE.12.14 exit-state / temporal projection helpers
# ---------------------------------------------------------------------------

def _e93_transition_line(tr: Mapping[str, Any]) -> int:
    for key in ("original_line", "line", "source_line"):
        try:
            v = int(tr.get(key, 0) or 0)
        except (TypeError, ValueError):
            v = 0
        if v > 0:
            return v
    raw = as_mapping(tr.get("raw"))
    for key in ("original_line", "line"):
        try:
            v = int(raw.get(key, 0) or 0)
        except (TypeError, ValueError):
            v = 0
        if v > 0:
            return v
    return 0


def _e93_write_transitions(pack: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    out: List[Mapping[str, Any]] = []
    for tr in as_list(pack.get("semantic_transitions")):
        if isinstance(tr, Mapping) and str(tr.get("fact_type", tr.get("kind", ""))).upper() == "WRITE":
            out.append(tr)
    return out


def _e93_transition_target(tr: Mapping[str, Any]) -> str:
    return str(tr.get("target", tr.get("subject", "")) or "").strip()


def _e93_transition_value(tr: Mapping[str, Any]) -> str:
    return str(tr.get("value", tr.get("expression", "")) or "").strip()


def _e93_transition_paths(tr: Mapping[str, Any]) -> List[str]:
    return [str(x) for x in as_list(tr.get("path_predicates")) if str(x)]


def _e93_last_unconditional_write(pack: Mapping[str, Any], target: str, before_line: int) -> Optional[Mapping[str, Any]]:
    key = _compact(target)
    matches = [
        tr for tr in _e93_write_transitions(pack)
        if _compact(_e93_transition_target(tr)) == key
        and 0 < _e93_transition_line(tr) < int(before_line or 0)
        and not _e93_transition_paths(tr)
        and _e93_transition_value(tr)
    ]
    return max(matches, key=_e93_transition_line) if matches else None


def _e93_later_unconditional_write(pack: Mapping[str, Any], target: str, after_line: int) -> Optional[Mapping[str, Any]]:
    key = _compact(target)
    matches = [
        tr for tr in _e93_write_transitions(pack)
        if _compact(_e93_transition_target(tr)) == key
        and _e93_transition_line(tr) > int(after_line or 0)
        and not _e93_transition_paths(tr)
    ]
    return min(matches, key=_e93_transition_line) if matches else None


def _e93_unconditionally_killed_write(pack: Mapping[str, Any], atom: Mapping[str, Any]) -> bool:
    """True only for an unguarded later write to the exact same observable lvalue.

    This intentionally under-approximates kills.  Ambiguous/path-conditioned
    overwrites remain for WP; obvious intermediate assignments are not exported
    as function-exit relations.
    """
    if [x for x in as_list(atom.get("path_predicates")) if str(x)]:
        return False
    subject = str(atom.get("subject", "")).strip()
    line = int(atom.get("original_line", 0) or 0)
    return bool(subject and line > 0 and _e93_later_unconditional_write(pack, subject, line))


def _e93_has_early_exit_before(pack: Mapping[str, Any], line: int) -> bool:
    if line <= 0:
        return False
    for case in _return_cases(pack):
        try:
            rline = int(case.get("original_line", case.get("line", 0)) or 0)
        except (TypeError, ValueError):
            rline = 0
        if 0 < rline < line:
            return True
    return False


def _e93_write_exit_safe(pack: Mapping[str, Any], atom: Mapping[str, Any]) -> Tuple[bool, str]:
    if _e93_unconditionally_killed_write(pack, atom):
        return False, "INTERMEDIATE_WRITE_KILLED_BEFORE_EXIT"
    paths = [str(x) for x in as_list(atom.get("path_predicates")) if str(x)]
    line = int(atom.get("original_line", 0) or 0)
    if not paths and _e93_has_early_exit_before(pack, line):
        # An unguarded source-event record after an early return is not a
        # universal function post-state relation. A dormant/selected path-aware
        # D hypothesis can still be salvaged independently.
        return False, "WRITE_NOT_ON_ALL_EXIT_PATHS"
    return True, ""


def _e93_pointer_lvalue_pattern(pointer_params: Set[str]) -> Optional[re.Pattern[str]]:
    if not pointer_params:
        return None
    roots = "|".join(re.escape(x) for x in sorted(pointer_params, key=len, reverse=True))
    return re.compile(r"\b(?:" + roots + r")\s*(?:->\s*[A-Za-z_]\w*|\[[^\]]+\])+(?:\s*(?:->|\.)\s*[A-Za-z_]\w*|\[[^\]]+\])*")


def _e93_expr_at_point(expr: str, pack: Mapping[str, Any], point_line: int, *, bound_vars: Sequence[str] = ()) -> str:
    """Project pointer-rooted reads to their value at a source program point.

    A dominating unconditional simple write is substituted first. Remaining
    pointer-rooted reads are function-prestate values and are oldified. This is
    deliberately a small reaching-definition abstraction, not a second source
    semantics engine.
    """
    value = _translate_literals(str(expr or "").strip())
    ptrs = _pointer_parameter_names(pack)
    pat = _e93_pointer_lvalue_pattern(ptrs)
    if not pat or point_line <= 0:
        return _oldify_pointer_reads(value, ptrs)
    for _ in range(3):
        changed = False
        pieces: List[str] = []
        last = 0
        for m in pat.finditer(value):
            # Avoid re-processing an already oldified expression.
            prefix = value[max(0, m.start()-5):m.start()]
            if prefix.endswith("\\old("):
                continue
            target = m.group(0)
            tr = _e93_last_unconditional_write(pack, target, point_line)
            if tr is None:
                continue
            rhs = _e93_transition_value(tr)
            if not rhs or _has_residual_c_call(rhs):
                continue
            # Do not introduce source locals into a function contract unless the
            # local expression itself can be eliminated by the existing env.
            env = _simple_local_environment(pack)
            rhs = _e92_substitute_local_env_raw(rhs, env, excluded=bound_vars)
            if not _e92_expression_is_closed_with_bound(rhs, pack, bound_vars):
                continue
            pieces.append(value[last:m.start()]); pieces.append(f"({rhs})"); last=m.end(); changed=True
        if not changed:
            break
        pieces.append(value[last:]); value="".join(pieces)
    return _oldify_pointer_reads(value, ptrs)


def _e93_stabilize_lvalue_at_exit(subject: str, pack: Mapping[str, Any], write_line: int) -> str:
    """Freeze address components whose values change after the source write.

    Example: ``buf->data[buf->head] = x; buf->head++`` becomes an exit relation
    over ``buf->data[\\old(buf->head)]``. If ``head`` had a dominating simple
    assignment before the write, that reaching definition is used instead.
    """
    value = str(subject or "").strip()
    if not value or write_line <= 0:
        return value
    ptrs = _pointer_parameter_names(pack)

    def repl(m: re.Match[str]) -> str:
        inner = m.group(1).strip()
        # Stabilize maximal pointer-rooted terms inside the index.
        pat = _e93_pointer_lvalue_pattern(ptrs)
        if not pat:
            return m.group(0)
        changed = inner
        for pm in list(pat.finditer(inner))[::-1]:
            term = pm.group(0)
            if not _e93_later_unconditional_write(pack, term, write_line):
                continue
            prior = _e93_last_unconditional_write(pack, term, write_line)
            if prior is not None:
                rhs = _e93_transition_value(prior)
                env = _simple_local_environment(pack)
                rhs = _e92_substitute_local_env_raw(rhs, env)
                replacement = f"({rhs})" if rhs and _expression_is_closed(rhs, pack) else f"\\old({term})"
            else:
                replacement = f"\\old({term})"
            changed = changed[:pm.start()] + replacement + changed[pm.end():]
        return "[" + changed + "]"

    return re.sub(r"\[([^\]]+)\]", repl, value)


def _e8_direct_atom_candidate(pack: Mapping[str, Any], source_path: str, atom: Mapping[str, Any]) -> List[Dict[str, Any]]:
    ak = str(atom.get("atom_kind", "")); atom_id = str(atom.get("atom_id", "")); completion = as_list(atom.get("completion_slot_ids")); evidence = as_list(atom.get("evidence_ids")); expr = str(atom.get("expression", "")).strip(); subject = str(atom.get("subject", "")).strip(); paths = [str(x) for x in as_list(atom.get("path_predicates")) if str(x)]
    out: List[Dict[str, Any]] = []
    if ak == "RETURN":
        if _e8_returns_void(pack): return []
        env = _simple_local_environment(pack); resolved = _resolve_locals(expr, env, pack)
        if resolved:
            pred = f"\\result == ({resolved})"
            # Export only closed path guards; otherwise WP-test the unconditional
            # equality only when this is the sole source return.
            closed_paths = [p for p in paths if _expression_is_closed(_translate_literals(p), pack)]
            if closed_paths:
                guard = " && ".join(f"({_translate_literals(p)})" for p in closed_paths)
                pred = f"(({guard}) ==> ({pred}))"
            elif len(_return_cases(pack)) > 1:
                # Prefer finite-set/pointer-domain aggregations for multi-return APIs.
                return [_e8_pointer_offset_return(pack, source_path, atom)] if _e8_pointer_offset_return(pack, source_path, atom) else []
            out.append(_e8_generic_candidate(pack, source_path, pred, kind="ENSURES", strategy="EVIDENCE_ATOM_RETURN_EQUALITY", evidence=evidence, priority=9.5, atom_ids=[atom_id], completion_ids=completion))
        else:
            p = _e8_pointer_offset_return(pack, source_path, atom)
            if p: out.append(p)
    elif ak == "WRITE":
        safe, _reason = _e93_write_exit_safe(pack, atom)
        if not safe:
            return []
        env = _simple_local_environment(pack); resolved = _resolve_locals(expr, env, pack)
        if not resolved or not subject: return []
        line = int(atom.get("original_line", 0) or 0)
        lhs = _e93_stabilize_lvalue_at_exit(subject, pack, line)
        rhs = _e93_expr_at_point(resolved, pack, line)
        pred = f"{lhs} == ({rhs})"
        closed_paths = [p for p in paths if _expression_is_closed(_translate_literals(p), pack)]
        if closed_paths:
            guard = " && ".join(f"({_translate_literals(p)})" for p in closed_paths)
            pred = f"(({guard}) ==> ({pred}))"
        elif paths:
            # Do not erase an unexportable path condition.
            return []
        c = _e8_generic_candidate(pack, source_path, pred, kind="ENSURES", strategy="EXIT_REACHING_WRITE_EQUALITY", evidence=evidence, priority=9.2, atom_ids=[atom_id], completion_ids=completion)
        c["exit_state_projection"] = {"write_original_line": line, "source_subject": subject, "stabilized_subject": lhs, "policy": "KILL_AND_SNAPSHOT_AWARE_V1"}
        out.append(c)
    elif ak == "PATH_STABILITY":
        if _e8_returns_void(pack): return []
        guard = str(atom.get("guard_value", "")).strip(); target = str(atom.get("subject", "")).strip()
        if not guard or not target or "[" in target: return []
        # The semantic-gap builder only creates this atom when every return of
        # the guard value precedes the first external write to the target.
        pred = f"((\\result == ({guard})) ==> ({target} == \\old({target})))"
        out.append(_e8_generic_candidate(pack, source_path, pred, kind="ENSURES", strategy="EVIDENCE_EARLY_RETURN_STATE_STABILITY", evidence=evidence, priority=8.8, atom_ids=[atom_id], completion_ids=[]))
    elif ak == "FUNCTION_FRAME":
        summary = as_mapping(pack.get("function_summary")); writes = [str(x) for x in as_list(summary.get("effect_write_expressions")) if str(x)] or [str(x) for x in as_list(summary.get("abstract_effect_write_expressions")) if str(x)]
        nonlocal_writes = []
        locals_ = _local_names(pack); params = _parameter_names(pack); ptrs = _pointer_parameter_names(pack)
        for w in writes:
            root = re.match(r"^\s*(?:\(\s*\*\s*)?([A-Za-z_]\w*)", w)
            b = root.group(1) if root else ""
            if b in locals_ or (b in params and b not in ptrs): continue
            nonlocal_writes.append(w)
        clause = ", ".join(sorted_unique(nonlocal_writes)) if nonlocal_writes else r"\nothing"
        out.append(_e8_generic_candidate(pack, source_path, clause, kind="ASSIGNS", strategy="EVIDENCE_FUNCTION_FRAME", evidence=evidence, priority=6.5, atom_ids=[atom_id], completion_ids=completion))
    elif ak == "LOOP_FRAME":
        text = _strip_c_comments(str(pack.get("source_excerpt", ""))); loop = as_mapping(pack.get("loop")); line = int(atom.get("original_line",0) or loop.get("original_line",0) or 0); entity = str(atom.get("target_entity_id", ""))
        names: List[str] = []
        # Control variables modified by ++/--/compound assignment.
        for m in re.finditer(r"\b([A-Za-z_]\w*)\s*(?:\+\+|--|\+=|-=)", text): names.append(m.group(1))
        for m in re.finditer(r"(?:\+\+|--)\s*\b([A-Za-z_]\w*)", text): names.append(m.group(1))
        summary = as_mapping(pack.get("function_summary")); names.extend(str(x) for x in as_list(summary.get("effect_write_expressions")) if str(x))
        names = [x for x in sorted_unique(names) if x and not x.startswith("__retres")]
        if names:
            out.append(_e8_generic_candidate(pack, source_path, ", ".join(names), kind="LOOP_ASSIGNS", strategy="EVIDENCE_LOOP_FRAME", evidence=evidence, priority=8.5, atom_ids=[atom_id], completion_ids=completion, entity_line=line, entity_id=entity))
    elif ak == "LOOP_CONTROL":
        text = _strip_c_comments(str(pack.get("source_excerpt", ""))); subject_name = str(atom.get("subject", "")).strip(); line = int(atom.get("original_line",0) or as_mapping(pack.get("loop")).get("original_line",0) or 0); entity=str(atom.get("target_entity_id", ""))
        if subject_name and re.match(r"^[A-Za-z_]\w*$", subject_name):
            if re.search(rf"\b{re.escape(subject_name)}\s*>=\s*0", text) and re.search(rf"(?:\b{re.escape(subject_name)}\s*--|--\s*{re.escape(subject_name)}\b|\b{re.escape(subject_name)}\s*-=\s*1)", text):
                # Prefer a relative invariant derived from the actual initializer.
                # ``i >= -1`` is not valid for arbitrary signed bounds when the
                # source initializes ``i = bound - 1`` and bound may be negative.
                init = re.search(rf"\b{re.escape(subject_name)}\s*=\s*([^;]+?)\s*-\s*1\s*;", text)
                if init:
                    bound0 = init.group(1).strip()
                    if _expression_is_closed(bound0, pack):
                        out.append(_e8_generic_candidate(pack, source_path, f"{subject_name} < ({bound0})", kind="LOOP_INVARIANT", strategy="DECREASING_LOOP_RELATIVE_UPPER_BOUND", evidence=evidence, priority=8.75, atom_ids=[atom_id], completion_ids=completion, entity_line=line, entity_id=entity))
                else:
                    lit = re.search(rf"\b{re.escape(subject_name)}\s*=\s*([0-9]+)\s*;", text)
                    if lit:
                        out.append(_e8_generic_candidate(pack, source_path, f"{subject_name} >= -1", kind="LOOP_INVARIANT", strategy="DECREASING_LOOP_LITERAL_LOWER_BOUND", evidence=evidence, priority=8.6, atom_ids=[atom_id], completion_ids=completion, entity_line=line, entity_id=entity))
            hm = re.search(rf"\b{re.escape(subject_name)}\s*<\s*([^;&|)]+)", text)
            if hm and re.search(rf"(?:\b{re.escape(subject_name)}\s*\+\+|\+\+\s*{re.escape(subject_name)}\b|\b{re.escape(subject_name)}\s*\+=\s*1)", text):
                bound=hm.group(1).strip()
                if _expression_is_closed(bound, pack): out.append(_e8_generic_candidate(pack, source_path, f"0 <= {subject_name} && {subject_name} <= ({bound})", kind="LOOP_INVARIANT", strategy="INCREASING_LOOP_CONTROL_BOUND", evidence=evidence, priority=8.7, atom_ids=[atom_id], completion_ids=completion, entity_line=line, entity_id=entity))
    return [x for x in out if x]


def _e8_substitute_params(expr: str, params: Sequence[str], args: Sequence[str]) -> str:
    out = str(expr)
    for p, a in sorted(zip(params,args), key=lambda x: len(x[0]), reverse=True): out = re.sub(rf"\b{re.escape(p)}\b", f"({a})", out)
    return out


def _e8_interprocedural_wrapper_candidates(*, stage_d: Mapping[str, Any], baseline_candidate_ids: Sequence[str], source_path: str, semantic_gap: Mapping[str, Any]) -> List[Dict[str, Any]]:
    """Compose exact selected callee result summaries through direct wrapper assignments.

    Generic pattern: lhs = callee(args); ... return local;
    A selected callee clause `ensures \result.f == E` becomes caller clause
    `ensures \result.<lhs-suffix>.f == E[args/params]` when lhs is rooted at the
    returned local object.  The generated caller clause is still independently WP-tested.
    """
    cmap = {str(c.get("candidate_id","")):c for c in as_list(stage_d.get("candidates")) if isinstance(c,Mapping)}
    selected = [cmap[x] for x in baseline_candidate_ids if x in cmap]
    selected_by_fn: Dict[str,List[Mapping[str,Any]]] = defaultdict(list)
    for c in selected: selected_by_fn[str(c.get("target_function",""))].append(c)
    packs_by_fn = _function_packs(stage_d)
    gap_atoms = {str(a.get("atom_id")):a for a in as_list(semantic_gap.get("atoms")) if isinstance(a,Mapping) and not bool(a.get("covered_by_stage_d",False))}
    out: List[Dict[str,Any]]=[]
    for atom in gap_atoms.values():
        if atom.get("atom_kind") != "RETURN": continue
        fn=str(atom.get("function","")); pack=_e8_find_pack(stage_d,atom)
        if not pack or _e8_returns_void(pack): continue
        text=_strip_c_comments(str(pack.get("source_excerpt","")))
        # determine returned local name
        returns=re.findall(r"\breturn\s+([A-Za-z_]\w*)\s*;",text)
        if len(set(returns))!=1: continue
        retlocal=returns[0]
        for m in re.finditer(r"\b([A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*)\s*=\s*([A-Za-z_]\w*)\s*\(([^;()]*)\)\s*;",text):
            lhs,callee,argtxt=m.group(1),m.group(2),m.group(3)
            if not (lhs==retlocal or lhs.startswith(retlocal+".")): continue
            cpacks=packs_by_fn.get(callee,[])
            if not cpacks: continue
            cpack=_choose_pack(cpacks); params=[str(r.get("name","")) for r in _parameter_records(cpack) if str(r.get("name",""))]; args=[x.strip() for x in argtxt.split(",")]
            if len(params)!=len(args): continue
            suffix=lhs[len(retlocal):]  # '', '.ts', ...
            for cc in selected_by_fn.get(callee,[]):
                if str(cc.get("clause_kind","")).upper()!="ENSURES": continue
                rendered=str(cc.get("rendered_acsl",""))
                mm=re.match(r"^\s*ensures\s+(.+);\s*$",rendered,re.S)
                if not mm or "==>" in rendered: continue
                body=mm.group(1)
                if r"\result" not in body: continue
                body=body.replace(r"\result", r"\result"+suffix)
                body=_e8_substitute_params(body,params,args)
                if _has_residual_c_call(body): continue
                out.append(_e8_generic_candidate(pack,source_path,body,kind="ENSURES",strategy="INTERPROCEDURAL_WRAPPER_SUMMARY",evidence=[str(cc.get("candidate_id",""))]+as_list(atom.get("evidence_ids")),priority=9.4,atom_ids=[str(atom.get("atom_id"))],completion_ids=as_list(atom.get("completion_slot_ids"))))
    return out




def _e92_selected_candidates_by_function(stage_d: Mapping[str, Any], baseline_candidate_ids: Sequence[str]) -> Dict[str, List[Mapping[str, Any]]]:
    cmap = {str(c.get("candidate_id", "")): c for c in as_list(stage_d.get("candidates")) if isinstance(c, Mapping)}
    out: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
    for cid in baseline_candidate_ids:
        c = cmap.get(str(cid))
        if c is not None:
            out[str(c.get("target_function", ""))].append(c)
    return dict(out)


def _e92_deterministic_summary_candidates(stage_d: Mapping[str, Any], baseline_candidate_ids: Sequence[str]) -> Dict[str, List[Mapping[str, Any]]]:
    selected=_e92_selected_candidates_by_function(stage_d,baseline_candidate_ids)
    selected_ids={str(c.get("candidate_id","")) for cs in selected.values() for c in cs}
    out: Dict[str,List[Mapping[str,Any]]]=defaultdict(list)
    for fn,cs in selected.items(): out[fn].extend(cs)
    for c in as_list(stage_d.get("candidates")):
        if not isinstance(c,Mapping): continue
        cid=str(c.get("candidate_id","")); fn=str(c.get("target_function",""))
        if not cid or not fn or cid in selected_ids or "LLM" in (str(c.get("generation_strategy",""))+" "+" ".join(str(x) for x in as_list(c.get("generation_channels")))).upper(): continue
        if str(c.get("status","STATICALLY_ADMISSIBLE")) not in {"STATICALLY_ADMISSIBLE",""}: continue
        if str(c.get("clause_kind","")).upper()!="ENSURES": continue
        out[fn].append(c)
    return dict(out)


def _e92_split_args(argtxt: str) -> Optional[List[str]]:
    text = str(argtxt or "").strip()
    if not text:
        return []
    out: List[str] = []
    start = 0
    depth = 0
    for i, ch in enumerate(text):
        if ch in "([{": depth += 1
        elif ch in ")]}": depth -= 1
        elif ch == "," and depth == 0:
            out.append(text[start:i].strip()); start = i + 1
        if depth < 0:
            return None
    if depth != 0:
        return None
    out.append(text[start:].strip())
    return out if all(out) else None


def _e92_substitute_params_safe(expr: str, params: Sequence[str], args: Sequence[str]) -> str:
    out=str(expr)
    for p,a in sorted(zip(params,args),key=lambda x:len(x[0]),reverse=True):
        out=re.sub(rf"(?<![.\w>]){re.escape(p)}\b",f"({a})",out)
    return out


def _e92_selected_exact_result_rhs(stage_d: Mapping[str, Any], baseline_candidate_ids: Sequence[str]) -> Dict[str, Tuple[List[str], str]]:
    """Index deterministic selected exact scalar/boolean result summaries.

    Only an unconditional `ensures \\result == E;` is used for call-site guard
    normalization.  This keeps helper-call elimination relational and fail-closed.
    """
    packs = _function_packs(stage_d)
    selected = _e92_selected_candidates_by_function(stage_d, baseline_candidate_ids)
    pool = _e92_deterministic_summary_candidates(stage_d, baseline_candidate_ids)
    out: Dict[str, Tuple[List[str], str]] = {}
    for fn, cs_all in pool.items():
        cs = selected.get(fn, []) or cs_all
        ps = packs.get(fn, [])
        if not ps:
            continue
        pack = _choose_pack(ps)
        params = [str(r.get("name", "")) for r in _parameter_records(pack) if str(r.get("name", ""))]
        rhss: List[str] = []
        for c in cs:
            if str(c.get("clause_kind", "")).upper() != "ENSURES":
                continue
            body = _ensures_body(str(c.get("rendered_acsl", "")))
            if "==>" in body:
                continue
            m = re.match(r"^\(?\s*\\result\s*==\s*(.+?)\s*\)?$", body, re.S)
            if not m:
                continue
            rhs = _strip_outer_parens(m.group(1))
            if rhs and not _has_residual_c_call(rhs):
                rhss.append(rhs)
        keys = {_compact(x): x for x in rhss}
        if len(keys) == 1:
            out[fn] = (params, next(iter(keys.values())))
    return out


def _e92_substitute_local_env_raw(expr: str, env: Mapping[str, str], *, excluded: Sequence[str] = ()) -> str:
    value = str(expr or "").strip()
    blocked = set(str(x) for x in excluded)
    for _ in range(max(1, len(env) + 1)):
        changed = False
        for name, replacement in env.items():
            if name in blocked:
                continue
            new = re.sub(rf"\b{re.escape(name)}\b", f"({replacement})", value)
            if new != value:
                value = new; changed = True
        if not changed:
            break
    return _translate_literals(value)


def _e92_inline_selected_calls(expr: str, summary_index: Mapping[str, Tuple[Sequence[str], str]]) -> Optional[str]:
    """Replace simple C helper calls by selected Stage-D exact result relations."""
    value = str(expr or "").strip()
    for _ in range(4):
        changed = False
        # Innermost call only; nested calls are resolved from the inside out.
        for m in list(re.finditer(r"\b([A-Za-z_]\w*)\s*\(([^()]*)\)", value))[::-1]:
            fn, argtxt = m.group(1), m.group(2)
            if fn not in summary_index:
                continue
            args = _e92_split_args(argtxt)
            params, rhs = summary_index[fn]
            if args is None or len(args) != len(params):
                continue
            replacement = _e92_substitute_params_safe(rhs, params, args)
            if _has_residual_c_call(replacement):
                continue
            value = value[:m.start()] + f"({replacement})" + value[m.end():]
            changed = True
        if not changed:
            break
    return value if not _has_residual_c_call(value) else None


def _e92_resolve_contract_expr(expr: str, pack: Mapping[str, Any], summary_index: Mapping[str, Tuple[Sequence[str], str]], *, excluded_locals: Sequence[str] = ()) -> Optional[str]:
    raw = _e92_substitute_local_env_raw(expr, _simple_local_environment(pack), excluded=excluded_locals)
    inlined = _e92_inline_selected_calls(raw, summary_index)
    if not inlined:
        return None
    return inlined if _expression_is_closed(inlined, pack) else None


def _e96_substitute_env(expr: str, env: Mapping[str, str]) -> str:
    value = str(expr or "").strip()
    for _ in range(max(1, len(env) + 1)):
        changed = False
        for name, replacement in sorted(env.items(), key=lambda kv: len(kv[0]), reverse=True):
            new = re.sub(rf"\b{re.escape(name)}\b", f"({replacement})", value)
            if new != value:
                value = new
                changed = True
        if not changed:
            break
    return value


def _e96_straightline_environment(pack: Mapping[str, Any]) -> Dict[str, str]:
    """Build a conservative symbolic environment for control-free local code.

    This is deliberately not a general C symbolic executor.  It is used only
    for residual RETURN atoms whose source function has one return and no
    branch/loop/goto before that return.  Sequential scalar assignments and
    compound assignments are folded so a local temporary can be projected to
    the function boundary.  Calls remain as calls and are handled separately by
    deterministic Stage-D summary composition.
    """
    text = _strip_c_comments(str(pack.get("source_excerpt", "") or ""))
    brace = text.find("{")
    if brace < 0:
        return {}
    body = text[brace + 1:]
    returns = list(re.finditer(r"\breturn\s+([^;]+);", body))
    if len(returns) != 1:
        return {}
    prefix = body[:returns[0].start()]
    # Any explicit control transfer makes a single sequential environment
    # unsound.  Ternary expressions are still ordinary RHS expressions and are
    # intentionally permitted.
    if re.search(r"\b(?:if|for|while|switch|goto|do)\b", prefix):
        return {}
    env: Dict[str, str] = {}
    for raw_stmt in prefix.split(";"):
        stmt = raw_stmt.strip()
        if not stmt or stmt.startswith("#"):
            continue
        # Local declaration with initializer. Require at least one type/name
        # separator before the declared identifier so plain ``x = e`` does not
        # enter this branch.
        dm = re.match(
            r"^(?:const\s+|volatile\s+|register\s+|unsigned\s+|signed\s+|static\s+)*"
            r"(?:struct\s+[A-Za-z_]\w*|union\s+[A-Za-z_]\w*|enum\s+[A-Za-z_]\w*|[A-Za-z_]\w*)"
            r"(?:\s+[A-Za-z_]\w*)*?\s+(?:\*+\s*)?([A-Za-z_]\w*)\s*=\s*(.+)$",
            stmt, re.S,
        )
        if dm:
            name, rhs = dm.group(1), dm.group(2).strip()
            if "{" in rhs or "}" in rhs:
                continue
            env[name] = _e96_substitute_env(rhs, env)
            continue
        am = re.match(r"^([A-Za-z_]\w*)\s*(<<=|>>=|\+=|-=|\*=|/=|%=|\^=|\|=|&=|=)\s*(.+)$", stmt, re.S)
        if am:
            name, op, rhs = am.group(1), am.group(2), am.group(3).strip()
            rhs = _e96_substitute_env(rhs, env)
            if op == "=":
                env[name] = rhs
            elif name in env:
                bop = op[:-1]
                env[name] = f"(({env[name]}) {bop} ({rhs}))"
            else:
                env.pop(name, None)
            continue
        um = re.match(r"^(?:\+\+|--)?\s*([A-Za-z_]\w*)\s*(?:\+\+|--)$", stmt)
        if um:
            name = um.group(1)
            if name in env:
                delta = "- 1" if "--" in stmt else "+ 1"
                env[name] = f"(({env[name]}) {delta})"
            continue
    return env


def _e96_resolve_return_expression(
    expr: str,
    pack: Mapping[str, Any],
    summary_index: Mapping[str, Tuple[Sequence[str], str]],
) -> Optional[str]:
    """Project a residual return expression through local SSA and D summaries."""
    raw = str(expr or "").strip()
    if not raw:
        return None
    env = dict(_simple_local_environment(pack))
    # The straight-line environment is strictly more precise for sequential
    # temporaries; merge it only for names it can derive conservatively.
    env.update(_e96_straightline_environment(pack))
    raw = _e92_substitute_local_env_raw(raw, env)
    # Only relationally stable callee summaries may be composed at the caller
    # boundary.  A callee-local ``\old``/``\at`` label cannot be reinterpreted
    # as the caller pre-state without an explicit call-state label.
    stable_summaries = {
        fn: rec for fn, rec in summary_index.items()
        if r"\old" not in str(rec[1]) and r"\at" not in str(rec[1])
    }
    inlined = _e92_inline_selected_calls(raw, stable_summaries)
    if not inlined:
        return None
    inlined = _translate_literals(inlined)
    return inlined if _expression_is_closed(inlined, pack) else None


def _e96_composed_return_expression_candidates(*, stage_d: Mapping[str, Any], baseline_candidate_ids: Sequence[str], source_path: str, semantic_gap: Mapping[str, Any]) -> List[Dict[str, Any]]:
    """Lift nested-call / straight-line residual RETURN expressions.

    Stage D supplies deterministic callee summaries; Stage E merely composes
    them at an already identified residual return site.  Every resulting caller
    relation remains independently WP-certified.
    """
    summary_index = _e92_selected_exact_result_rhs(stage_d, baseline_candidate_ids)
    gap_ids = set(str(x) for x in as_list(semantic_gap.get("gap_atom_ids")) if str(x))
    out: List[Dict[str, Any]] = []
    for atom in as_list(semantic_gap.get("atoms")):
        if not isinstance(atom, Mapping) or str(atom.get("atom_id", "")) not in gap_ids or str(atom.get("atom_kind", "")) != "RETURN":
            continue
        pack = _e8_find_pack(stage_d, atom)
        if not pack or _e8_returns_void(pack):
            continue
        raw = str(atom.get("expression", "") or "").strip()
        resolved = _e96_resolve_return_expression(raw, pack, summary_index)
        if not resolved:
            continue
        # Do not duplicate the simple direct channel unless the expression was
        # actually transformed by local-SSA or call-summary composition.
        direct = _resolve_locals(raw, _simple_local_environment(pack), pack)
        if direct and _compact(direct) == _compact(resolved):
            continue
        pred = f"\\result == ({resolved})"
        paths = [str(x) for x in as_list(atom.get("path_predicates")) if str(x)]
        if paths:
            translated = [_translate_literals(x) for x in paths]
            if not all(_expression_is_closed(x, pack) for x in translated):
                continue
            guard = " && ".join(f"({x})" for x in translated)
            pred = f"(({guard}) ==> ({pred}))"
        elif len(_return_cases(pack)) > 1:
            # An unguarded atom in a multi-return function is safe only if the
            # source fact itself is the unique return site.
            lines = {int(x.get("original_line", 0) or 0) for x in _return_cases(pack)}
            if len(lines) > 1:
                continue
        c = _e8_generic_candidate(
            pack, source_path, pred, kind="ENSURES",
            strategy="RESIDUAL_EXPRESSION_SUMMARY_COMPOSITION",
            evidence=[str(x) for x in as_list(atom.get("evidence_ids")) if str(x)],
            priority=9.35, atom_ids=[str(atom.get("atom_id", ""))],
            completion_ids=as_list(atom.get("completion_slot_ids")),
        )
        c["relational_composition"] = {
            "source_expression": raw,
            "resolved_expression": resolved,
            "uses_stage_d_result_summaries": bool(summary_index),
            "local_ssa_policy": "CONTROL_FREE_SEQUENTIAL_LOCAL_SSA_V1",
        }
        out.append(c)
    return out


def _e92_tailcall_summary_candidates(*, stage_d: Mapping[str, Any], baseline_candidate_ids: Sequence[str], source_path: str, semantic_gap: Mapping[str, Any]) -> List[Dict[str, Any]]:
    """Lift selected-D callee summaries through `return callee(args);` wrappers.

    Stage D remains responsible for constructing the callee summary.  Stage E
    only composes that already-selected semantic relation at a residual caller
    return site, then independently sends the lifted relation to WP.
    """
    selected = _e92_deterministic_summary_candidates(stage_d, baseline_candidate_ids)
    packs_by_fn = _function_packs(stage_d)
    gap_ids = set(str(x) for x in as_list(semantic_gap.get("gap_atom_ids")) if str(x))
    out: List[Dict[str, Any]] = []
    for atom in as_list(semantic_gap.get("atoms")):
        if not isinstance(atom, Mapping) or str(atom.get("atom_id", "")) not in gap_ids or str(atom.get("atom_kind", "")) != "RETURN":
            continue
        expr = str(atom.get("expression", "")).strip()
        m = re.match(r"^([A-Za-z_]\w*)\s*\((.*)\)$", expr, re.S)
        if not m:
            continue
        callee, argtxt = m.group(1), m.group(2)
        args = _e92_split_args(argtxt)
        cpacks = packs_by_fn.get(callee, [])
        caller_pack = _e8_find_pack(stage_d, atom)
        if args is None or not cpacks or not caller_pack:
            continue
        cpack = _choose_pack(cpacks)
        params = [str(r.get("name", "")) for r in _parameter_records(cpack) if str(r.get("name", ""))]
        if len(params) != len(args):
            continue
        for cc in selected.get(callee, []):
            if str(cc.get("clause_kind", "")).upper() != "ENSURES":
                continue
            rendered = str(cc.get("rendered_acsl", ""))
            mm = re.match(r"^\s*ensures\s+(.+);\s*$", rendered, re.S)
            if not mm or r"\result" not in mm.group(1):
                continue
            body = _e92_substitute_params_safe(mm.group(1), params, args)
            if _has_residual_c_call(body):
                continue
            out.append(_e8_generic_candidate(
                caller_pack, source_path, body, kind="ENSURES",
                strategy="SELECTED_D_TAILCALL_SUMMARY_LIFT",
                evidence=[str(cc.get("candidate_id", ""))] + [str(x) for x in as_list(atom.get("evidence_ids")) if str(x)],
                priority=9.6, atom_ids=[str(atom.get("atom_id", ""))], completion_ids=as_list(atom.get("completion_slot_ids")),
            ))
    return out


def _e92_composed_path_write_candidates(*, stage_d: Mapping[str, Any], baseline_candidate_ids: Sequence[str], source_path: str, semantic_gap: Mapping[str, Any]) -> List[Dict[str, Any]]:
    """Recover path-conditioned WRITE relations after selected-D helper inlining."""
    summary_index = _e92_selected_exact_result_rhs(stage_d, baseline_candidate_ids)
    gap_ids = set(str(x) for x in as_list(semantic_gap.get("gap_atom_ids")) if str(x))
    out: List[Dict[str, Any]] = []
    for atom in as_list(semantic_gap.get("atoms")):
        if not isinstance(atom, Mapping) or str(atom.get("atom_id", "")) not in gap_ids or str(atom.get("atom_kind", "")) != "WRITE":
            continue
        pack = _e8_find_pack(stage_d, atom)
        if not pack:
            continue
        subject = str(atom.get("subject", "")).strip()
        safe, _reason = _e93_write_exit_safe(pack, atom)
        if not safe or not subject or any(re.search(rf"\b{re.escape(x)}\b", subject) for x in _local_names(pack)):
            continue
        rhs = _e92_resolve_contract_expr(str(atom.get("expression", "")), pack, summary_index)
        if not rhs:
            continue
        guards: List[str] = []
        failed = False
        for raw_guard in [str(x) for x in as_list(atom.get("path_predicates")) if str(x)]:
            g = _e92_resolve_contract_expr(raw_guard, pack, summary_index)
            if not g:
                failed = True; break
            guards.append(g)
        if failed:
            continue
        line = int(atom.get("original_line", 0) or 0)
        lhs = _e93_stabilize_lvalue_at_exit(subject, pack, line)
        pred = f"{lhs} == ({_e93_expr_at_point(rhs, pack, line)})"
        if guards:
            guard = " && ".join(f"({g})" for g in guards)
            pred = f"(({guard}) ==> ({pred}))"
        out.append(_e8_generic_candidate(
            pack, source_path, pred, kind="ENSURES", strategy="SELECTED_D_GUARD_COMPOSED_WRITE",
            evidence=[str(x) for x in as_list(atom.get("evidence_ids")) if str(x)], priority=9.35,
            atom_ids=[str(atom.get("atom_id", ""))], completion_ids=as_list(atom.get("completion_slot_ids")),
        ))
    return out


def _e92_expression_is_closed_with_bound(expr: str, pack: Mapping[str, Any], bound_vars: Sequence[str]) -> bool:
    value = str(expr or "").strip()
    if not value or ";" in value or "{" in value or "}" in value or _has_residual_c_call(value):
        return False
    params = _parameter_names(pack); locals_ = _local_names(pack); allowed = set(bound_vars)
    tolerated = set(C_KEYWORDS) | {"size_t","ssize_t","uint8_t","uint16_t","uint32_t","uint64_t","int8_t","int16_t","int32_t","int64_t","uintptr_t","intptr_t","time_t","bool","integer","Pre"}
    for ident in _reserved_identifiers(value):
        if ident in params or ident in tolerated or ident in allowed or ident.startswith("\\"):
            continue
        if ident in locals_:
            return False
        if ident.isupper() or re.match(r"^[A-Z][A-Z0-9_]*$", ident):
            continue
        if re.search(rf"\bstruct\s+{re.escape(ident)}\b", value) or re.search(rf"\(\s*(?:unsigned\s+|signed\s+)?{re.escape(ident)}\s*\*?\s*\)", value):
            continue
        return False
    return True




def _e94_matching_delimiter(text: str, start: int, left: str, right: str) -> int:
    """Return the matching delimiter index while ignoring quoted literals."""
    if start < 0 or start >= len(text) or text[start] != left:
        return -1
    depth = 0
    quote = ""
    escape = False
    for i in range(start, len(text)):
        ch = text[i]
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
        if ch == left:
            depth += 1
        elif ch == right:
            depth -= 1
            if depth == 0:
                return i
            if depth < 0:
                return -1
    return -1


def _e94_switch_partitions(pack: Mapping[str, Any]) -> List[Dict[str, Any]]:
    """Extract simple top-level switch arms from the residual function source.

    This is deliberately not a general C parser.  It recognizes only a finite,
    structurally explicit switch whose case/default labels are at the top level
    of the switch body.  Nested or malformed control falls closed.
    """
    text = _strip_c_comments(str(pack.get("source_excerpt", "")))
    out: List[Dict[str, Any]] = []
    pos = 0
    while True:
        m = re.search(r"\bswitch\s*\(", text[pos:])
        if not m:
            break
        sw = pos + m.start()
        lp = text.find("(", sw)
        rp = _e94_matching_delimiter(text, lp, "(", ")")
        if rp < 0:
            break
        selector = text[lp + 1:rp].strip()
        lb = text.find("{", rp + 1)
        if lb < 0:
            pos = rp + 1
            continue
        rb = _e94_matching_delimiter(text, lb, "{", "}")
        if rb < 0:
            break
        body = text[lb + 1:rb]

        # Track brace depth in the switch body so labels nested in compound
        # statements are never mistaken for switch labels.
        depths = [0] * (len(body) + 1)
        depth = 0
        quote = ""; escape = False
        for i, ch in enumerate(body):
            depths[i] = depth
            if quote:
                if escape: escape = False
                elif ch == "\\": escape = True
                elif ch == quote: quote = ""
                continue
            if ch in {'"', "'"}: quote = ch; continue
            if ch == "{": depth += 1
            elif ch == "}": depth = max(0, depth - 1)
        depths[len(body)] = depth

        labels: List[Tuple[int, int, str, str]] = []
        label_re = re.compile(r"\bcase\s+([^:]+):|\bdefault\s*:", re.S)
        for lm in label_re.finditer(body):
            if depths[lm.start()] != 0:
                continue
            kind = "CASE" if lm.group(1) is not None else "DEFAULT"
            label = lm.group(1).strip() if lm.group(1) is not None else ""
            labels.append((lm.start(), lm.end(), kind, label))
        if labels:
            pending: List[Tuple[str, str]] = []
            for i, (a, b, kind, label) in enumerate(labels):
                pending.append((kind, label))
                next_a = labels[i + 1][0] if i + 1 < len(labels) else len(body)
                segment = body[b:next_a].strip()
                if not segment:
                    continue
                out.append({
                    "selector": selector,
                    "labels": list(pending),
                    "body": segment,
                    "switch_offset": sw,
                    "switch_body_offset": lb,
                    "segment_offset": lb + 1 + b,
                })
                pending = []
            # Unconsumed labels mean the switch shape is incomplete; ignore them.
        pos = rb + 1
    return out


def _e94_switch_guard(selector: str, labels: Sequence[Tuple[str, str]], all_case_labels: Sequence[str], pack: Mapping[str, Any]) -> Optional[str]:
    selector = _translate_literals(str(selector or "").strip())
    if not selector or not _expression_is_closed(selector, pack):
        return None
    case_labels = [str(v).strip() for k, v in labels if k == "CASE" and str(v).strip()]
    has_default = any(k == "DEFAULT" for k, _ in labels)
    if case_labels:
        pieces: List[str] = []
        for lab in case_labels:
            lab = _translate_literals(lab)
            if not _expression_is_closed(lab, pack):
                return None
            pieces.append(f"(({selector}) == ({lab}))")
        return " || ".join(pieces)
    if has_default:
        # A default guard is exported only when every observed case label is a
        # closed scalar expression.  This is the exact complement of the finite
        # case set for a structurally complete C switch.
        pieces = []
        for lab in all_case_labels:
            lab = _translate_literals(str(lab).strip())
            if not lab or not _expression_is_closed(lab, pack):
                return None
            pieces.append(f"(({selector}) != ({lab}))")
        return " && ".join(pieces) if pieces else "1"
    return None


def _e95_switch_atom_owners(atoms: Sequence[Mapping[str, Any]], *, raw_expr: str, resolved_expr: str, return_line: int = 0) -> List[Mapping[str, Any]]:
    """Bind one switch arm to the source RETURN atom it actually expresses.

    E9.4 attributed every arm to every RETURN atom in the function.  That made
    a proof of one arm close unrelated branches.  E9.5 first matches the raw
    source return expression, then the resolved interface expression, and uses
    source line as a discriminator when available.  Ambiguity fails closed.
    """
    keys = {_compact(_strip_outer_parens(_translate_literals(str(raw_expr or "")))), _compact(_strip_outer_parens(_translate_literals(str(resolved_expr or ""))))} - {""}
    matches = [a for a in atoms if _compact(_strip_outer_parens(_translate_literals(str(a.get("expression", "") or "")))) in keys]
    if return_line > 0:
        exact = [a for a in matches if int(a.get("original_line", 0) or 0) == return_line]
        if exact:
            matches = exact
    # Multiple identical source atoms without path/line discrimination are not
    # safe ownership evidence.  Do not blanket-credit them.
    if len(matches) > 1:
        sigs = {(_compact(_strip_outer_parens(_translate_literals(str(a.get("expression", "") or "")))), int(a.get("original_line", 0) or 0)) for a in matches}
        if len(sigs) > 1:
            return []
    return matches


def _e94_switch_return_candidates(*, stage_d: Mapping[str, Any], baseline_candidate_ids: Sequence[str], source_path: str, semantic_gap: Mapping[str, Any]) -> List[Dict[str, Any]]:
    """Lift finite switch-controlled returns/local-return joins into branch clauses.

    Each direct-return arm owns only its matching RETURN atom.  A switch arm
    that refines one generic local-return atom is recorded as a PATH_FRAGMENT;
    such fragments are complementary claims, not proof alternatives, and one
    certified fragment does not close the whole source atom.
    """
    gap_ids = set(str(x) for x in as_list(semantic_gap.get("gap_atom_ids")) if str(x))
    atoms_by_fn: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
    for atom in as_list(semantic_gap.get("atoms")):
        if isinstance(atom, Mapping) and str(atom.get("atom_id", "")) in gap_ids and str(atom.get("atom_kind", "")) == "RETURN":
            atoms_by_fn[str(atom.get("function", ""))].append(atom)
    if not atoms_by_fn:
        return []
    summary_index = _e92_selected_exact_result_rhs(stage_d, baseline_candidate_ids)
    out: List[Dict[str, Any]] = []
    for fn, atoms in atoms_by_fn.items():
        packs = _function_packs(stage_d).get(fn, [])
        if not packs:
            continue
        pack = _choose_pack(packs)
        partitions = _e94_switch_partitions(pack)
        if not partitions:
            continue
        labels_by_switch: Dict[int, List[str]] = defaultdict(list)
        for part in partitions:
            labels_by_switch[int(part.get("switch_offset", 0) or 0)].extend(v for k, v in part["labels"] if k == "CASE" and v)
        labels_by_switch = {k: sorted_unique(v) for k, v in labels_by_switch.items()}
        local_return_names = {str(a.get("expression", "")).strip() for a in atoms if re.fullmatch(r"[A-Za-z_]\w*", str(a.get("expression", "")).strip())}
        fnrec = as_mapping(pack.get("function"))
        base_line = int(fnrec.get("original_line", fnrec.get("line", 0)) or 0)
        excerpt = _strip_c_comments(str(pack.get("source_excerpt", "")))
        for part in partitions:
            guard = _e94_switch_guard(part["selector"], part["labels"], labels_by_switch.get(int(part.get("switch_offset", 0) or 0), []), pack)
            if not guard:
                continue
            body = str(part["body"])
            branch_expr: Optional[str] = None
            owners: List[Mapping[str, Any]] = []
            fragment = False
            returns = list(re.finditer(r"\breturn\s+([^;]+);", body, re.S))
            if len(returns) == 1:
                raw_return = returns[0].group(1).strip()
                branch_expr = _e92_resolve_contract_expr(raw_return, pack, summary_index)
                return_line = 0
                if base_line > 0:
                    off = int(part.get("segment_offset", 0) or 0) + returns[0].start()
                    return_line = base_line + excerpt[:max(0, off)].count("\n")
                if branch_expr:
                    owners = _e95_switch_atom_owners(atoms, raw_expr=raw_return, resolved_expr=branch_expr, return_line=return_line)
            else:
                # Local SSA join arm, e.g. result = helper(...); break; ... return result.
                for local in sorted(local_return_names):
                    assigns = re.findall(rf"\b{re.escape(local)}\s*=\s*([^;]+);", body, re.S)
                    if len(assigns) != 1:
                        continue
                    resolved = _e92_resolve_contract_expr(assigns[0], pack, summary_index, excluded_locals=[local])
                    if resolved:
                        branch_expr = resolved
                        owners = [a for a in atoms if str(a.get("expression", "")).strip() == local]
                        fragment = bool(owners)
                        break
            if not branch_expr or not owners:
                continue
            atom_ids = sorted_unique(str(a.get("atom_id", "")) for a in owners if str(a.get("atom_id", "")))
            evidence = sorted_unique(str(x) for a in owners for x in as_list(a.get("evidence_ids")) if str(x))
            completion = sorted_unique(str(x) for a in owners for x in as_list(a.get("completion_slot_ids")) if str(x))
            pred = f"(({guard}) ==> (\\result == ({branch_expr})))"
            c = _e8_generic_candidate(
                pack, source_path, pred, kind="ENSURES", strategy="CONTROL_PARTITIONED_SWITCH_RETURN_LIFT",
                evidence=evidence, priority=9.72, atom_ids=atom_ids, completion_ids=completion,
            )
            claim = as_mapping(c.get("semantic_gap"))
            if fragment:
                frag_id = _sid("eclaim", fn, "SWITCH_RETURN_FRAGMENT", guard, branch_expr, *atom_ids)
                c["semantic_gap"] = dict(claim)
                c["semantic_gap"]["claim_kind"] = "PATH_FRAGMENT"
                c["semantic_gap"]["fragment_id"] = frag_id
                c["semantic_gap"]["partial_atom_ids"] = atom_ids
            else:
                c["semantic_gap"] = dict(claim)
                c["semantic_gap"]["claim_kind"] = "COMPLETE_ATOM"
            out.append(c)

    # Bind every path fragment to the complete switch-claim family before any
    # later portfolio cap is applied.  This prevents a retained subset of
    # branches from being mistaken for a complete refinement of one generic
    # local-return atom.  The family IDs are structural claim IDs only; they do
    # not change candidate semantics or introduce new assumptions.
    fragment_family_by_atom: Dict[str, Set[str]] = defaultdict(set)
    for c in out:
        claim = as_mapping(c.get("semantic_gap"))
        if str(claim.get("claim_kind", "")) != "PATH_FRAGMENT":
            continue
        frag = str(claim.get("fragment_id", "") or "")
        if not frag:
            continue
        for aid in as_list(claim.get("partial_atom_ids")):
            aid = str(aid or "")
            if aid:
                fragment_family_by_atom[aid].add(frag)
    if fragment_family_by_atom:
        for c in out:
            claim = dict(as_mapping(c.get("semantic_gap")))
            if str(claim.get("claim_kind", "")) != "PATH_FRAGMENT":
                continue
            required: Set[str] = set()
            for aid in as_list(claim.get("partial_atom_ids")):
                required.update(fragment_family_by_atom.get(str(aid or ""), set()))
            if required:
                claim["fragment_family_ids"] = sorted(required)
                c["semantic_gap"] = claim
    return out

def _e94_safe_affine_index(expr: str, ivar: str, pack: Mapping[str, Any]) -> bool:
    """Conservative side-effect-free affine-like index gate.

    We allow one syntactic occurrence of the induction variable combined with
    constants/parameters/macros through +,-,* and parentheses.  This covers
    `i`, `3*i+1`, and `i*stride+offset` while rejecting nonlinear/conditional,
    division/modulo, calls, member access, and nested indexing.
    """
    value = str(expr or "").strip()
    if not value or len(re.findall(rf"\b{re.escape(ivar)}\b", value)) != 1:
        return False
    if _has_residual_c_call(value) or any(x in value for x in ("/", "%", "?", ":", "[", "]", "->", ".")):
        return False
    if not re.fullmatch(r"[A-Za-z_0-9\s()+*\-]+", value):
        return False
    return _e92_expression_is_closed_with_bound(value, pack, [ivar])


def _e94_loop_local_env(text: str, ivar: str) -> Dict[str, str]:
    """Small loop-body SSA environment used only for a residual indexed write."""
    env: Dict[str, str] = {}
    for m in re.finditer(r"\b([A-Za-z_]\w*)\s*=\s*([^;]+);", str(text or ""), re.S):
        name, rhs = m.group(1), m.group(2).strip()
        if name == ivar or not rhs or name in rhs:
            continue
        # Keep only expression assignments, never declaration/statement fragments.
        if "{" in rhs or "}" in rhs or re.search(r"\b(?:return|break|continue|goto)\b", rhs):
            continue
        env[name] = rhs
    for _ in range(max(1, len(env))):
        changed = False
        for name, rhs in list(env.items()):
            nr = rhs
            for other, repl in env.items():
                if other == name:
                    continue
                nr = re.sub(rf"\b{re.escape(other)}\b", f"({repl})", nr)
            if nr != rhs:
                env[name] = nr; changed = True
        if not changed:
            break
    return env


def _e94_dominating_early_exit_guard(pack: Mapping[str, Any], atom: Mapping[str, Any], summary_index: Mapping[str, Tuple[Sequence[str], str]]) -> Optional[str]:
    """Recover the conjunction of negated simple early-exit guards before WRITE.

    This converts an E9.3 rejection (`WRITE_NOT_ON_ALL_EXIT_PATHS`) into a
    conditional postcondition only when the source structurally exposes every
    earlier return as a top-level `if (cond) return ...` / single-return block
    and the condition can be closed, including by selected-D helper summaries.
    """
    if as_list(atom.get("path_predicates")):
        return None
    text = _strip_c_comments(str(pack.get("source_excerpt", "")))
    fn = as_mapping(pack.get("function"))
    base_line = int(fn.get("original_line", fn.get("line", 0)) or 0)
    atom_line = int(atom.get("original_line", 0) or 0)
    if base_line <= 0 or atom_line <= base_line:
        return None
    prefix_lines = max(0, atom_line - base_line)
    prefix = "\n".join(text.splitlines()[:prefix_lines + 1])
    total_returns = len(re.findall(r"\breturn\b[^;]*;", prefix))
    if total_returns == 0:
        return None
    guards: List[str] = []
    covered_returns = 0
    pos = 0
    while True:
        m = re.search(r"\bif\s*\(", prefix[pos:])
        if not m:
            break
        start = pos + m.start(); lp = prefix.find("(", start)
        rp = _e94_matching_delimiter(prefix, lp, "(", ")")
        if rp < 0:
            break
        cond = prefix[lp + 1:rp].strip()
        j = rp + 1
        while j < len(prefix) and prefix[j].isspace(): j += 1
        body = ""
        if j < len(prefix) and prefix[j] == "{":
            rb = _e94_matching_delimiter(prefix, j, "{", "}")
            if rb < 0: break
            body = prefix[j + 1:rb]
            pos = rb + 1
        else:
            semi = prefix.find(";", j)
            if semi < 0: break
            body = prefix[j:semi + 1]
            pos = semi + 1
        rs = re.findall(r"\breturn\b[^;]*;", body)
        if len(rs) != 1:
            continue
        # The arm must be a pure early-exit arm: apart from the return, only
        # whitespace/braces are tolerated. This gives a domination-style guard.
        residue = re.sub(r"\breturn\b[^;]*;", "", body).strip()
        if residue:
            continue
        resolved = _e92_substitute_local_env_raw(cond, _simple_local_environment(pack))
        resolved = _e92_inline_selected_calls(resolved, summary_index)
        if not resolved or not _expression_is_closed(resolved, pack):
            return None
        guards.append(f"!({resolved})")
        covered_returns += 1
    if covered_returns != total_returns or not guards:
        return None
    return " && ".join(f"({g})" for g in guards)



def _e128_constant_return_value(expr: str) -> str:
    value = _translate_literals(str(expr or "").strip())
    value = re.sub(r"^\(+|\)+$", "", value).strip()
    low = value.lower()
    if low in {"false", "0", "\\false"}:
        return "\\false"
    if low in {"true", "1", "\\true"}:
        return "\\true"
    if re.fullmatch(r"[-+]?\d+", value):
        return value
    return ""


def _e128_result_guard_for_early_exit_write(pack: Mapping[str, Any], atom: Mapping[str, Any]) -> str:
    """Infer a boundary-visible result partition for an unguarded post-early-exit write.

    The semantic transition already says the WRITE itself has no source path
    predicate.  If every return before it has one constant result and every
    return after it has a distinct single constant result, reaching the write is
    observationally partitioned by ``\\result``.  This avoids exporting helper
    calls such as ``isFull(dq)`` into ACSL and is independent of benchmark names.
    """
    if as_list(atom.get("path_predicates")) or _e8_returns_void(pack):
        return ""
    line = int(atom.get("original_line", 0) or 0)
    if line <= 0:
        return ""
    before: List[str] = []
    after: List[str] = []
    for case in _return_cases(pack):
        try:
            rline = int(case.get("original_line", case.get("line", 0)) or 0)
        except (TypeError, ValueError):
            rline = 0
        raw = str(case.get("expression", case.get("value", case.get("return_expression", ""))) or "")
        value = _e128_constant_return_value(raw)
        if not value or rline <= 0:
            return ""
        if rline < line:
            before.append(value)
        elif rline > line:
            after.append(value)
    if not before or not after:
        return ""
    bset, aset = set(before), set(after)
    if len(bset) != 1 or len(aset) != 1 or bset == aset:
        return ""
    success = next(iter(aset))
    return f"\\result == {success}"

def _e94_early_exit_write_candidates(*, stage_d: Mapping[str, Any], baseline_candidate_ids: Sequence[str], source_path: str, semantic_gap: Mapping[str, Any]) -> List[Dict[str, Any]]:
    gap_ids = set(str(x) for x in as_list(semantic_gap.get("gap_atom_ids")) if str(x))
    summary_index = _e92_selected_exact_result_rhs(stage_d, baseline_candidate_ids)
    out: List[Dict[str, Any]] = []
    for atom in as_list(semantic_gap.get("atoms")):
        if not isinstance(atom, Mapping) or str(atom.get("atom_id", "")) not in gap_ids or str(atom.get("atom_kind", "")) != "WRITE":
            continue
        pack = _e8_find_pack(stage_d, atom)
        if not pack or _e93_unconditionally_killed_write(pack, atom):
            continue
        safe, reason = _e93_write_exit_safe(pack, atom)
        if safe or reason != "WRITE_NOT_ON_ALL_EXIT_PATHS":
            continue
        source_guard = _e94_dominating_early_exit_guard(pack, atom, summary_index)
        result_guard = "" if source_guard else _e128_result_guard_for_early_exit_write(pack, atom)
        guard = source_guard or result_guard
        if not guard:
            continue
        subject = str(atom.get("subject", "")).strip(); rhs0 = str(atom.get("expression", "")).strip()
        if not subject or not rhs0:
            continue
        env = _simple_local_environment(pack)
        rhs_resolved = _e92_resolve_contract_expr(rhs0, pack, summary_index)
        if not rhs_resolved:
            rhs_resolved = _resolve_locals(rhs0, env, pack)
        if not rhs_resolved:
            continue
        line = int(atom.get("original_line", 0) or 0)
        lhs = _e93_stabilize_lvalue_at_exit(subject, pack, line)
        rhs = _e93_expr_at_point(rhs_resolved, pack, line)
        pred = f"(({guard}) ==> ({lhs} == ({rhs})))"
        c = _e8_generic_candidate(
            pack, source_path, pred, kind="ENSURES", strategy="CONTROL_PARTITIONED_EARLY_EXIT_WRITE_LIFT",
            evidence=[str(x) for x in as_list(atom.get("evidence_ids")) if str(x)], priority=9.35,
            atom_ids=[str(atom.get("atom_id", ""))], completion_ids=as_list(atom.get("completion_slot_ids")),
        )
        c["exit_state_projection"] = {
            "policy": "RESULT_PARTITION_OR_DOMINATING_EARLY_EXIT_GUARD_V2",
            "derived_guard": guard,
            "guard_source": "RETURN_RESULT_PARTITION" if result_guard else "DOMINATING_SOURCE_EARLY_EXIT",
            "write_original_line": line,
        }
        out.append(c)
    return out

def _e95_selected_separation_available(stage_d: Mapping[str, Any], baseline_candidate_ids: Sequence[str], function: str, left: str, right: str) -> bool:
    """Require an already-selected D separation fact before prestate snapshotting
    through distinct pointer parameters.  Stage E never invents a new boundary
    assumption merely to make a loop relation provable.
    """
    if not left or not right or left == right:
        return False
    selected = set(str(x) for x in baseline_candidate_ids if str(x))
    for c in as_list(stage_d.get("candidates")):
        if not isinstance(c, Mapping) or str(c.get("candidate_id", "")) not in selected:
            continue
        if str(c.get("target_function", "")) != function or str(c.get("clause_kind", "")).upper() != "REQUIRES":
            continue
        text = str(c.get("rendered_acsl", ""))
        if r"\separated" in text and re.search(rf"\b{re.escape(left)}\b", text) and re.search(rf"\b{re.escape(right)}\b", text):
            return True
    return False


def _e100_injective_affine_index(expr: str, ivar: str) -> bool:
    """Recognize a side-effect-free affine index that is injective in ivar.

    This is intentionally narrower than the general affine gate: a non-zero
    integer coefficient guarantees different loop iterations name different
    array cells, which is the key fact needed to relate a self-read at loop
    entry to function-Pre state.
    """
    text = re.sub(r"\s+", "", str(expr or ""))
    v = re.escape(str(ivar or ""))
    if not text or not ivar:
        return False
    patterns = [
        rf"^{v}$",
        rf"^{v}[+-]\d+$",
        rf"^\d+\+{v}$",
        rf"^-?\d+\*{v}(?:[+-]\d+)?$",
        rf"^{v}\*-?\d+(?:[+-]\d+)?$",
    ]
    if not any(re.match(p, text) for p in patterns):
        return False
    # Reject an explicit zero coefficient.
    return not bool(re.match(rf"^(?:0\*{v}|{v}\*0)(?:[+-]\d+)?$", text))


def _e100_self_index_snapshot_safe(
    pack: Mapping[str, Any], atom: Mapping[str, Any], target: str, rhs: str,
    ivar: str, loop_span: Tuple[int, int], loop_line: int,
) -> Tuple[bool, str]:
    """Allow same-array Pre snapshots for one-to-one in-place transforms.

    Example: ``a[i] = a[i] * 2`` in a zero-based unit loop.  E9.6 rejected this
    because the written and read pointer roots alias.  That is over-conservative:
    when every iteration writes one injective index and the RHS reads that exact
    same index, the cell has not been changed before its own iteration (provided
    there is no earlier write to the same array in the function).
    """
    tm = re.match(r"\s*([A-Za-z_]\w*)\s*\[([^\]]+)\]\s*$", str(target or ""))
    if not tm:
        return False, "SELF_SNAPSHOT_TARGET_NOT_SIMPLE_ARRAY"
    base, index = tm.group(1), tm.group(2).strip()
    if not _e100_injective_affine_index(index, ivar):
        return False, "SELF_SNAPSHOT_INDEX_NOT_INJECTIVE_AFFINE"
    same_base_reads = re.findall(rf"\b{re.escape(base)}\s*\[([^\]]+)\]", str(rhs or ""))
    if not same_base_reads:
        return False, "SELF_SNAPSHOT_NO_SAME_CELL_READ"
    norm_index = re.sub(r"\s+", "", index)
    if any(re.sub(r"\s+", "", x) != norm_index for x in same_base_reads):
        return False, "SELF_SNAPSHOT_CROSS_INDEX_READ"
    lo, hi = loop_span
    current_id = str(atom.get("atom_id", ""))
    for tr in as_list(pack.get("semantic_transitions")):
        if not isinstance(tr, Mapping) or str(tr.get("fact_type", "")).upper() != "WRITE":
            continue
        t = str(tr.get("target", "") or "").strip()
        if not re.match(rf"^{re.escape(base)}\s*\[", t):
            continue
        line = int(tr.get("original_line", 0) or 0)
        rel = str(tr.get("relation_id", "") or tr.get("transition_id", ""))
        atom_evidence = set(str(x) for x in as_list(atom.get("evidence_ids")) if str(x))
        if line and line < lo:
            return False, "SELF_SNAPSHOT_PRIOR_ARRAY_WRITE"
        if lo <= line <= hi and t != str(target or "").strip() and rel not in atom_evidence:
            return False, "SELF_SNAPSHOT_OTHER_LOOP_ARRAY_WRITE"
    return True, "INJECTIVE_SELF_INDEX_PRESTATE"


def _e95_snapshot_relation_safe(stage_d: Mapping[str, Any], baseline_candidate_ids: Sequence[str], pack: Mapping[str, Any], target: str, rhs: str, bound: str) -> Tuple[bool, str]:
    """Check that function-Pre memory snapshots used by quantified lifting are
    stable under the function's own writes.

    Distinct pointer parameters may alias in C.  We therefore use a selected-D
    ``requires \\separated`` fact when the lifted RHS reads through a pointer
    different from the written pointer.  Same-struct disjoint fields are allowed
    when their member roots differ; same-array read/write lifting fails closed.
    """
    fn = str(pack.get("target_function", ""))
    ptrs = _pointer_parameter_names(pack)
    write_base_m = re.match(r"\s*([A-Za-z_]\w*)", str(target or ""))
    write_base = write_base_m.group(1) if write_base_m else ""
    if not write_base:
        return False, "NO_WRITE_BASE"
    text = f"{rhs} {bound}"
    accesses: List[Tuple[str, str]] = []
    for m in re.finditer(r"\b([A-Za-z_]\w*)\s*(\[[^\]]+\]|->\s*[A-Za-z_]\w*)", text):
        base = m.group(1); access = re.sub(r"\s+", "", m.group(0))
        if base in ptrs:
            accesses.append((base, access))
    write_member = ""
    mm = re.match(rf"\s*{re.escape(write_base)}\s*->\s*([A-Za-z_]\w*)", str(target or "")) if write_base else None
    if mm:
        write_member = mm.group(1)
    for base, access in accesses:
        if base != write_base:
            if not _e95_selected_separation_available(stage_d, baseline_candidate_ids, fn, write_base, base):
                return False, f"POINTER_ALIAS_SNAPSHOT_UNJUSTIFIED:{write_base}:{base}"
            continue
        # Same object: disjoint direct struct members are stable with respect to
        # each other; same member/array may be overwritten by the loop itself.
        rm = re.match(rf"{re.escape(base)}->([A-Za-z_]\w*)", access)
        if write_member and rm and rm.group(1) != write_member:
            continue
        if access in str(target or "") or "[" in access:
            return False, f"SELF_ALIAS_SNAPSHOT_UNJUSTIFIED:{access}"
    return True, "SOURCE_READ_SNAPSHOT_STABLE"


def _e96_loop_source_span(text: str, header_start: int, header_end: int, base_line: int) -> Optional[Tuple[int, int]]:
    """Return an inclusive original-line span for a syntactic loop body.

    Quantified postconditions are justified only by writes that occur inside
    the loop whose induction variable supplies the quantifier.  Earlier Stage
    E versions matched only the subscript variable and could accidentally lift
    a post-loop terminator write such as ``buf[pos] = 0`` using a preceding
    ``for (pos=0; pos<n; ++pos)`` header.  This span check binds the source atom
    to the actual loop body before any quantification is attempted.
    """
    if base_line <= 0 or header_start < 0 or header_end < header_start:
        return None
    start_line = base_line + text[:header_start].count("\n")
    i = header_end
    while i < len(text) and text[i].isspace():
        i += 1
    if i >= len(text):
        return None
    if text[i] == "{":
        depth = 0
        j = i
        in_str = ""
        escaped = False
        while j < len(text):
            ch = text[j]
            if in_str:
                if escaped:
                    escaped = False
                elif ch == "\\":
                    escaped = True
                elif ch == in_str:
                    in_str = ""
            elif ch in {'"', "'"}:
                in_str = ch
            elif ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    end_line = base_line + text[:j + 1].count("\n")
                    return start_line, end_line
            j += 1
        return None
    semi = text.find(";", i)
    if semi < 0:
        return None
    end_line = base_line + text[:semi + 1].count("\n")
    return start_line, end_line


def _e92_quantified_loop_write_candidates(*, stage_d: Mapping[str, Any], baseline_candidate_ids: Sequence[str], source_path: str, semantic_gap: Mapping[str, Any]) -> List[Dict[str, Any]]:
    """Lift indexed loop WRITE atoms to conservative quantified postconditions.

    Accepted pattern is intentionally narrow: a zero-based unit-increment loop
    with an upper-bound condition and a write whose target/value use the same
    induction variable.  The transformation is schema-level and benchmark-free.
    """
    gap_ids = set(str(x) for x in as_list(semantic_gap.get("gap_atom_ids")) if str(x))
    out: List[Dict[str, Any]] = []
    for atom in as_list(semantic_gap.get("atoms")):
        if not isinstance(atom, Mapping) or str(atom.get("atom_id", "")) not in gap_ids or str(atom.get("atom_kind", "")) != "WRITE":
            continue
        pack = _e8_find_pack(stage_d, atom)
        if not pack:
            continue
        subject = str(atom.get("subject", "")).strip(); rhs0 = str(atom.get("expression", "")).strip()
        text = _strip_c_comments(str(pack.get("source_excerpt", "")))
        for m in re.finditer(r"\bfor\s*\(\s*(?:[A-Za-z_]\w*(?:\s+[A-Za-z_]\w*)*\s+)?([A-Za-z_]\w*)\s*=\s*0\s*;\s*\1\s*<\s*([^;]+);\s*([^)]*)\)", text, re.S):
            ivar, bound, step = m.group(1), m.group(2).strip(), m.group(3)
            if not re.search(rf"(?:\b{re.escape(ivar)}\s*\+\+|\+\+\s*\b{re.escape(ivar)}\b|\b{re.escape(ivar)}\s*\+=\s*1\b)", step):
                continue
            fn = as_mapping(pack.get("function"))
            base_line = int(fn.get("original_line", fn.get("line", 0)) or 0)
            atom_line = int(atom.get("original_line", 0) or 0)
            span = _e96_loop_source_span(text, m.start(), m.end(), base_line)
            if span is None or atom_line <= 0 or not (span[0] <= atom_line <= span[1]):
                continue
            indices = re.findall(r"\[([^\]]+)\]", subject)
            if not indices or not any(_e94_safe_affine_index(idx, ivar, pack) for idx in indices):
                continue
            # Every index that depends on the induction variable must pass the
            # affine/side-effect-free gate. Other fixed indices are permitted.
            if any(re.search(rf"\b{re.escape(ivar)}\b", idx) and not _e94_safe_affine_index(idx, ivar, pack) for idx in indices):
                continue
            env = dict(_simple_local_environment(pack))
            env.update(_e94_loop_local_env(text, ivar))
            rhs_raw = _e92_substitute_local_env_raw(rhs0, env, excluded=[ivar])
            bound_raw = _e92_substitute_local_env_raw(bound, env, excluded=[ivar])
            snapshot_ok, snapshot_reason = _e95_snapshot_relation_safe(stage_d, baseline_candidate_ids, pack, subject, rhs_raw, bound_raw)
            if not snapshot_ok and str(snapshot_reason).startswith("SELF_ALIAS_SNAPSHOT_UNJUSTIFIED"):
                snapshot_ok, snapshot_reason = _e100_self_index_snapshot_safe(
                    pack, atom, subject, rhs_raw, ivar, span, loop_line=base_line + text[:m.start()].count("\n") if base_line > 0 else atom_line,
                )
            if not snapshot_ok:
                continue
            k = "__e_idx"
            target_k = re.sub(rf"\b{re.escape(ivar)}\b", k, subject)
            rhs_k = re.sub(rf"\b{re.escape(ivar)}\b", k, rhs_raw)
            bound_k = re.sub(rf"\b{re.escape(ivar)}\b", k, bound_raw)
            if not (_e92_expression_is_closed_with_bound(target_k, pack, [k]) and _e92_expression_is_closed_with_bound(rhs_k, pack, [k]) and _e92_expression_is_closed_with_bound(bound_k, pack, [k])):
                continue
            loop_line = base_line + text[:m.start()].count("\n") if base_line > 0 else int(atom.get("original_line", 0) or 0)
            qbound = _e93_expr_at_point(bound_k, pack, loop_line, bound_vars=[k])
            qrhs = _e93_expr_at_point(rhs_k, pack, loop_line, bound_vars=[k])
            pred = f"\\forall integer {k}; 0 <= {k} < ({qbound}) ==> {target_k} == ({qrhs})"
            c = _e8_generic_candidate(
                pack, source_path, pred, kind="ENSURES", strategy="EXIT_REACHING_INDEXED_WRITE_QUANTIFIED_LIFT",
                evidence=[str(x) for x in as_list(atom.get("evidence_ids")) if str(x)], priority=9.15,
                atom_ids=[str(atom.get("atom_id", ""))], completion_ids=as_list(atom.get("completion_slot_ids")),
            )
            c["proof_shape"] = {
                "kind": "INDEXED_LOOP_WRITE", "induction_variable": ivar, "quantifier_variable": k,
                "bound_entry_expression": qbound, "target_template": target_k, "rhs_template": qrhs,
                "loop_original_line": loop_line, "source_bound_expression": bound,
                "snapshot_soundness": snapshot_reason,
            }
            out.append(c)
            break
    return out

def build_semantic_gap_candidates(*, stage_d: Mapping[str, Any], source_path: str, baseline_candidate_ids: Sequence[str], semantic_gap: Mapping[str, Any], max_candidates: int = 128) -> Dict[str, Any]:
    generated: List[Dict[str, Any]]=[]; diagnostics: List[Dict[str,Any]]=[]
    gap_ids=set(str(x) for x in as_list(semantic_gap.get("gap_atom_ids")) if str(x))
    gap_atoms=[a for a in as_list(semantic_gap.get("atoms")) if isinstance(a,Mapping) and str(a.get("atom_id","")) in gap_ids]
    atoms_by_fn: Dict[str,List[Mapping[str,Any]]] = defaultdict(list)
    for a in gap_atoms: atoms_by_fn[str(a.get("function",""))].append(a)
    for atom in gap_atoms:
        pack=_e8_find_pack(stage_d,atom)
        if not pack:
            diagnostics.append({"atom_id":atom.get("atom_id"),"status":"NO_TARGET_PACK"}); continue
        cs=_e8_direct_atom_candidate(pack,source_path,atom)
        if not cs:
            status="NOT_DIRECTLY_RECOVERABLE"; reason=""
            if str(atom.get("atom_kind",""))=="WRITE":
                safe_write, reason = _e93_write_exit_safe(pack, atom)
                if not safe_write: status="EXIT_STATE_FILTERED"
            diagnostics.append({"atom_id":atom.get("atom_id"),"function":atom.get("function"),"atom_kind":atom.get("atom_kind"),"status":status,"reason":reason})
        generated.extend(cs)

    generated.extend(_e92_tailcall_summary_candidates(stage_d=stage_d, baseline_candidate_ids=baseline_candidate_ids, source_path=source_path, semantic_gap=semantic_gap))
    generated.extend(_e96_composed_return_expression_candidates(stage_d=stage_d, baseline_candidate_ids=baseline_candidate_ids, source_path=source_path, semantic_gap=semantic_gap))
    generated.extend(_e94_switch_return_candidates(stage_d=stage_d, baseline_candidate_ids=baseline_candidate_ids, source_path=source_path, semantic_gap=semantic_gap))
    generated.extend(_e92_composed_path_write_candidates(stage_d=stage_d, baseline_candidate_ids=baseline_candidate_ids, source_path=source_path, semantic_gap=semantic_gap))
    generated.extend(_e94_early_exit_write_candidates(stage_d=stage_d, baseline_candidate_ids=baseline_candidate_ids, source_path=source_path, semantic_gap=semantic_gap))
    generated.extend(_e92_quantified_loop_write_candidates(stage_d=stage_d, baseline_candidate_ids=baseline_candidate_ids, source_path=source_path, semantic_gap=semantic_gap))

    # Retain the strongest generic deterministic E7 families, but bind them to
    # semantic atoms by evidence/entity rather than by function-wide slots.
    for fn,packs in _function_packs(stage_d).items():
        if fn not in atoms_by_fn: continue
        pack=_choose_pack(packs); raw: List[Any]=[]
        raw.extend([_finite_return_candidate(pack,source_path), _bounded_counter_candidate(pack,source_path)])
        raw.extend(_simple_pointer_output_candidates(pack,source_path))
        raw.extend(_simple_external_state_candidates(pack,source_path))
        raw.extend(_failure_preservation_candidates(pack,source_path,stage_b_facts=[]))
        for p in packs: raw.extend(_loop_prefix_copy_candidates(p,source_path))
        for c in raw:
            if not c: continue
            ev=set(str(x) for x in as_list(as_mapping(c.get("source_recovery")).get("evidence_ids")) if str(x))
            strategy=str(c.get("generation_strategy","")).upper(); entity=str(c.get("target_entity_id","")); rendered=_compact(c.get("rendered_acsl")); matched=[]; completion=[]
            for a in atoms_by_fn.get(fn,[]):
                aev=set(str(x) for x in as_list(a.get("evidence_ids")) if str(x)); ak=str(a.get("atom_kind","")); subject=_compact(a.get("subject")); ae=str(a.get("target_entity_id",""))
                hit=bool(ev & aev)
                if "EARLY_RETURN_STATE_PRESERVATION" in strategy:
                    hit = hit and ak=="PATH_STABILITY" and bool(subject and subject in rendered)
                elif strategy in {"POINTER_OUTPUT_RELATION", "EXTERNAL_STATE_RELATION"}:
                    safe_write, _ = _e93_write_exit_safe(pack, a) if ak=="WRITE" else (False, "")
                    hit = hit and ak=="WRITE" and safe_write and bool(subject and subject in rendered)
                elif str(c.get("clause_kind",""))=="LOOP_INVARIANT":
                    hit = ak=="LOOP_CONTROL" and (not ae or not entity or ae==entity)
                elif r"\result" in str(c.get("rendered_acsl","")):
                    hit = hit and ak=="RETURN"
                if hit:
                    matched.append(str(a.get("atom_id",""))); completion.extend(str(x) for x in as_list(a.get("completion_slot_ids")) if str(x))
            if matched:
                c=dict(c); c["semantic_gap"]={"atom_ids":sorted_unique(matched),"completion_slot_ids":sorted_unique(completion)}; generated.append(c)

    generated.extend(_e8_interprocedural_wrapper_candidates(stage_d=stage_d,baseline_candidate_ids=baseline_candidate_ids,source_path=source_path,semantic_gap=semantic_gap))
    # Fail closed on invalid \result use and deduplicate semantic text.
    byfn=_function_packs(stage_d); uniq: Dict[str,Dict[str,Any]]={}
    for c in generated:
        packs=byfn.get(str(c.get("target_function","")),[]); pack=_choose_pack(packs)
        if str(c.get("clause_kind",""))=="ENSURES" and r"\result" in str(c.get("rendered_acsl","")) and pack and _e8_returns_void(pack):
            diagnostics.append({"candidate_id":c.get("candidate_id"),"status":"TYPE_REJECTED_VOID_RESULT"}); continue
        key=_semantic_key(c); old=uniq.get(key)
        if old is None:
            uniq[key]=c
        else:
            # Same semantic clause may be recovered from multiple evidence atoms
            # (e.g. nullable pointer return cases). Keep the stronger provenance
            # record while preserving the union of exact atom/slot attribution.
            old_gap=as_mapping(old.get("semantic_gap")); new_gap=as_mapping(c.get("semantic_gap"))
            merged_atoms=sorted_unique(as_list(old_gap.get("atom_ids"))+as_list(new_gap.get("atom_ids")))
            merged_slots=sorted_unique(as_list(old_gap.get("completion_slot_ids"))+as_list(new_gap.get("completion_slot_ids")))
            old_ev=as_mapping(old.get("source_recovery")); new_ev=as_mapping(c.get("source_recovery"))
            choose_new=float(new_ev.get("priority",0) or 0)>float(old_ev.get("priority",0) or 0)
            chosen=dict(c if choose_new else old)
            chosen["semantic_gap"]={"atom_ids":merged_atoms,"completion_slot_ids":merged_slots}
            cev=dict(as_mapping(chosen.get("source_recovery")))
            cev["evidence_ids"]=sorted_unique(as_list(old_ev.get("evidence_ids"))+as_list(new_ev.get("evidence_ids")))
            chosen["source_recovery"]=cev
            uniq[key]=chosen
    ordered=sorted(uniq.values(),key=lambda c:(-float(as_mapping(c.get("source_recovery")).get("priority",0) or 0),str(c.get("target_function","")),str(c.get("candidate_id",""))))[:max(0,int(max_candidates))]
    return {"policy_version":SOURCE_RECOVERY_POLICY_VERSION,"candidates":ordered,"candidate_ids":[str(c.get("candidate_id")) for c in ordered],"diagnostics":diagnostics,"num_candidates":len(ordered),"llm_used":False,"oracle_used":False}



def _e93_balanced(text: str, left: str, right: str) -> bool:
    depth = 0
    for ch in str(text or ""):
        if ch == left: depth += 1
        elif ch == right:
            depth -= 1
            if depth < 0: return False
    return depth == 0


def _e93_acsl_syntax_preflight(text: str) -> Tuple[bool, str]:
    value = str(text or "").strip()
    if not value or not value.endswith(";"):
        return False, "MALFORMED_ACSL_MISSING_TERMINATOR"
    # Braces are C statement/initializer syntax, not part of the generated ACSL
    # expression subset used by Stage E. Their presence caught malformed E8
    # loop-copy extractions such as ``== (= rhs) { ...`` before Stage A.
    if "{" in value or "}" in value:
        return False, "MALFORMED_ACSL_C_STATEMENT_FRAGMENT"
    if re.search(r"==\s*\(\s*=", value) or re.search(r"(?:^|[^=!<>])=\s*[^=>]", _ensures_body(value)):
        return False, "MALFORMED_ACSL_ASSIGNMENT_FRAGMENT"
    if not _e93_balanced(value, "(", ")") or not _e93_balanced(value, "[", "]"):
        return False, "MALFORMED_ACSL_UNBALANCED_DELIMITERS"
    return True, ""


def _e93_loop_host_is_source_loop(candidate: Mapping[str, Any]) -> bool:
    ins = as_mapping(candidate.get("insertion")); line = int(ins.get("entity_original_line", 0) or 0)
    path = str(ins.get("source_path", "") or "")
    if not path or line <= 0:
        return True
    try:
        lines = open(path, "r", encoding="utf-8", errors="replace").read().splitlines()
    except OSError:
        return True  # source identity gate handles unavailable paths elsewhere
    if not (1 <= line <= len(lines)):
        return False
    # Allow a multi-line loop header to start on the exact or immediately next
    # source line, but require a unique syntactic loop anchor.
    loop_re = re.compile(r"\b(?:for|while)\s*\(|\bdo\b")
    exact = re.sub(r"//.*$", "", lines[line-1])
    if loop_re.search(exact):
        return True
    lo=max(0,line-2); hi=min(len(lines),line+1)
    hits=[i for i in range(lo,hi) if loop_re.search(re.sub(r"//.*$", "", lines[i]))]
    return len(hits)==1


def candidate_type_safety(candidate: Mapping[str, Any], stage_d: Mapping[str, Any]) -> Tuple[bool, str]:
    """Fail-closed ACSL type/kind guard before any Stage-A materialization."""
    fn=str(candidate.get("target_function","")); packs=_function_packs(stage_d).get(fn,[]); pack=_choose_pack(packs)
    text=str(candidate.get("rendered_acsl","")); kind=str(candidate.get("clause_kind","")).upper()
    if kind=="ENSURES" and r"\result" in text and pack and _e8_returns_void(pack): return False,"VOID_FUNCTION_RESULT_REFERENCE"
    if kind.startswith("LOOP_") and str(as_mapping(candidate.get("insertion")).get("placement",""))!="BEFORE_LOOP": return False,"LOOP_CLAUSE_NON_LOOP_PLACEMENT"
    if kind in {"ENSURES","REQUIRES","ASSIGNS"} and str(as_mapping(candidate.get("insertion")).get("placement",""))!="BEFORE_FUNCTION_DEFINITION": return False,"FUNCTION_CLAUSE_NON_FUNCTION_PLACEMENT"
    ok_syntax, why_syntax = _e93_acsl_syntax_preflight(text)
    if not ok_syntax: return False, why_syntax
    if kind.startswith("LOOP_") and not _e93_loop_host_is_source_loop(candidate): return False,"LOOP_HOST_NOT_SOURCE_LOOP"
    strategy=str(candidate.get("generation_strategy","")).upper()
    channels={str(x).upper() for x in as_list(candidate.get("generation_channels"))}
    generated_here = bool(
        any(tag in strategy for tag in (
            "EVIDENCE_","EXIT_","SELECTED_D_","INDEXED_LOOP_","INTERPROCEDURAL_",
            "CONTROL_","RESIDUAL_","EXACT_RETURN_","FINITE_RETURN_","BOUNDED_COUNTER_",
            "POINTER_","EXTERNAL_STATE_","ABDUCTION","PROOF_DEMAND","CONSEQUENCE_",
            "SEMANTIC_DEPTH","PRECISION_GUARD","PROOF_FAILURE",
        ))
        or channels.intersection({
            "RESIDUAL_ABDUCTION","PROOF_DEMAND","PROOF_SHAPE_REFORMULATION",
            "SEMANTIC_DEPTH_REFINEMENT","PRECISION_GUARD_REPLACEMENT",
        })
    )
    # Raw C calls are never legal in the generated contract subset. Earlier
    # versions applied this guard only to deterministic E strategies, allowing
    # LLM candidates such as size(), getArr(), isValid(), or helper C calls to
    # reach Stage A and fail with ANNOTATION_ERROR. Backslash ACSL built-ins are
    # excluded by _CALL's negative look-behind and therefore remain allowed.
    if generated_here and _has_residual_c_call(_ensures_body(text) if kind=="ENSURES" else text):
        return False,"RESIDUAL_C_CALL_IN_GENERATED_ACSL"
    # A function contract is outside the lexical scope of function locals, no
    # matter whether the candidate originated in E or is a dormant Stage-D
    # alternative salvaged by E.  E9.5 limited this check to E-generated
    # strategies, allowing invalid dormant clauses such as ``ensures i==0`` to
    # reach Stage A.
    if kind in {"ENSURES","REQUIRES","ASSIGNS"} and pack:
        body=_ensures_body(text) if kind=="ENSURES" else text
        local_scan = re.sub(r"\\[A-Za-z_]\w*", " ", body)
        visible_ids = _reserved_identifiers(local_scan)
        for local in _local_names(pack):
            if local in visible_ids:
                return False,"FUNCTION_CONTRACT_REFERENCES_LOCAL"
    return True,""

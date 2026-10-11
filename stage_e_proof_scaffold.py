"""Source-derived proof scaffolding for AbduceSpec StageE.12.14.

Scaffolds are proof obligations, never assumptions imported from an oracle.  A
trial may add local assertions or loop invariants that Stage A/WP must prove
alongside the interface candidate.  The metric-facing output never contains
proof-only scaffolds.
"""
from __future__ import annotations

import hashlib
import re
from typing import Any, Dict, List, Mapping, MutableMapping, Optional, Sequence, Tuple

from stage_e_build import SCAFFOLD_POLICY_VERSION
from stage_e_utils import as_list, as_mapping, sorted_unique

COMPONENT_REVISION = "StageE.12.14"


def _sid(prefix: str, *parts: Any) -> str:
    blob = "\x1f".join(str(x) for x in parts)
    return f"{prefix}:{hashlib.sha256(blob.encode('utf-8', errors='replace')).hexdigest()[:20]}"


def _newline_for(text: str) -> str:
    i = text.find("\n")
    return "\r\n" if i > 0 and text[i-1] == "\r" else "\n"


def _function_pack(stage_d: Mapping[str, Any], function_name: str) -> Mapping[str, Any]:
    matches = [x for x in as_list(stage_d.get("target_packs")) if isinstance(x, Mapping) and str(x.get("target_function", "")) == function_name]
    for x in matches:
        if str(x.get("interface_slot", "")).upper() == "ENSURES":
            return x
    return matches[0] if matches else {}


def _has_call(expr: str) -> bool:
    # Casts are parenthesized types, not identifier followed directly by '('.
    for name in re.findall(r"\b([A-Za-z_]\w*)\s*\(", str(expr or "")):
        if name not in {"sizeof"}:
            return True
    return False


def _simple_assertion_hints(pack: Mapping[str, Any], max_hints: int) -> List[Dict[str, Any]]:
    """Create immediately-provable equalities after simple source assignments."""
    excerpt = str(pack.get("source_excerpt", ""))
    fn = as_mapping(pack.get("function"))
    base_line = int(fn.get("original_line", fn.get("line", 0)) or 0)
    if not excerpt or base_line <= 0:
        return []
    locals_ = {str(x) for x in as_list(as_mapping(pack.get("function_summary")).get("local_symbols")) if str(x)}
    ptr_params = set()
    for p in as_list(fn.get("parameters")):
        if not isinstance(p, Mapping):
            continue
        name = str(p.get("name", ""))
        decl = str(p.get("declaration", ""))
        try:
            depth = int(p.get("pointer_depth", 0) or 0)
        except (TypeError, ValueError):
            depth = 0
        if name and (depth > 0 or "*" in decl or bool(p.get("array", False))):
            ptr_params.add(name)

    hints: List[Dict[str, Any]] = []
    lines = excerpt.splitlines()
    # Avoid brace/condition/return lines.  We only add assertions immediately
    # after statements whose truth follows from assignment semantics.
    decl_assign = re.compile(r"^\s*(?:const\s+)?(?:unsigned\s+|signed\s+)?(?:char|short|int|long|float|double|size_t|ssize_t|uint\d+_t|int\d+_t|[A-Za-z_]\w*)\s+([A-Za-z_]\w*)\s*=\s*(.+?)\s*;\s*$")
    plain_assign = re.compile(r"^\s*([A-Za-z_]\w*(?:\s*->\s*[A-Za-z_]\w*|\s*\.\s*[A-Za-z_]\w*)*)\s*=\s*(.+?)\s*;\s*$")
    incdec = re.compile(r"^\s*([A-Za-z_]\w*(?:\s*->\s*[A-Za-z_]\w*|\s*\.\s*[A-Za-z_]\w*)*)\s*(\+\+|--)\s*;\s*$")
    for offset, raw in enumerate(lines):
        code = re.sub(r"//.*$", "", raw).strip()
        if not code or code.startswith("/*") or code.startswith("*@"):
            continue
        lhs = rhs = ""
        kind = ""
        m = decl_assign.match(code)
        if m:
            lhs, rhs, kind = m.group(1), m.group(2), "LOCAL_DEFINITION"
            if locals_ and lhs not in locals_:
                # Typedef-looking function declarations can match; require a
                # Stage-D local symbol when that evidence is available.
                continue
        else:
            m = plain_assign.match(code)
            if m:
                lhs, rhs, kind = m.group(1).replace(" ", ""), m.group(2), "ASSIGNMENT_EQUALITY"
            else:
                m = incdec.match(code)
                if m:
                    lhs, op = m.group(1).replace(" ", ""), m.group(2)
                    root = lhs.split("->", 1)[0]
                    if root not in ptr_params:
                        continue
                    delta = "+ 1" if op == "++" else "- 1"
                    assertion = f"{lhs} == \\at({lhs},Pre) {delta}"
                    line_no = base_line + offset
                    hints.append({
                        "scaffold_id": _sid("e70scaf", str(pack.get("target_function_id", "")), line_no, assertion),
                        "kind": "ASSERTION",
                        "original_line": line_no,
                        "placement": "AFTER_SOURCE_LINE",
                        "rendered_acsl": f"assert {assertion};",
                        "source": "SOURCE_INCREMENT_DECREMENT",
                        "proof_only": True,
                    })
                    continue
                continue
        if not lhs or not rhs or _has_call(rhs) or "?" in rhs:
            continue
        # Proof-only assertions obey the same ACSL expression hygiene as
        # interface candidates.  In particular, do not translate a C comma
        # expression or nested assignment (e.g. ``q = (0, r = v1)``) into an
        # ACSL equality; that changes semantics and often yields misleading
        # parser/comparability failures instead of useful proof guidance.
        if re.search(r"(?<![=!<>])=(?!=)", rhs) or "," in rhs:
            continue
        root = lhs.split("->", 1)[0].split(".", 1)[0]
        if lhs not in locals_ and root not in ptr_params:
            continue
        # Self-referential assignments are not represented as old-state facts by
        # this simple channel; ++/-- is handled explicitly above.
        if re.search(rf"\b{re.escape(lhs)}\b", rhs):
            continue
        assertion = f"{lhs} == ({rhs.strip()})"
        line_no = base_line + offset
        hints.append({
            "scaffold_id": _sid("e70scaf", str(pack.get("target_function_id", "")), line_no, assertion),
            "kind": "ASSERTION",
            "original_line": line_no,
            "placement": "AFTER_SOURCE_LINE",
            "rendered_acsl": f"assert {assertion};",
            "source": kind,
            "proof_only": True,
        })
    # Stable source order is more useful to WP than arbitrary lexical ordering.
    unique: Dict[Tuple[int, str], Dict[str, Any]] = {}
    for h in hints:
        unique[(int(h["original_line"]), str(h["rendered_acsl"]))] = h
    return sorted(unique.values(), key=lambda x: (int(x["original_line"]), str(x["scaffold_id"])))[:max(0, int(max_hints))]


def _bounded_loop_hints(pack: Mapping[str, Any], max_hints: int) -> List[Dict[str, Any]]:
    excerpt = str(pack.get("source_excerpt", ""))
    fn = as_mapping(pack.get("function"))
    base_line = int(fn.get("original_line", fn.get("line", 0)) or 0)
    if not excerpt or base_line <= 0:
        return []
    text = re.sub(r"/\*.*?\*/", " ", excerpt, flags=re.S)
    # Locate simple counters initialized to 0/1 and bounded by < in while/for.
    init_map: Dict[str, int] = {}
    for m in re.finditer(r"\b(?:size_t|ssize_t|unsigned(?:\s+\w+)?|signed(?:\s+\w+)?|int|long(?:\s+long)?|short)\s+([A-Za-z_]\w*)\s*=\s*(0|1)\s*;", text):
        init_map[m.group(1)] = int(m.group(2))
    hints: List[Dict[str, Any]] = []
    for m in re.finditer(r"\b(while|for)\s*\(([^)]*)\)", text):
        cond = m.group(2)
        found = re.search(r"\b([A-Za-z_]\w*)\s*<\s*([^;&|)]+)", cond)
        if not found:
            continue
        counter, bound = found.group(1), found.group(2).strip()
        if counter not in init_map or not bound or _has_call(bound):
            continue
        # Require a unit increment somewhere after this loop header.  This is a
        # conservative pattern, not a full loop analysis.
        tail = text[m.end():]
        if not re.search(rf"(?:\b{re.escape(counter)}\s*\+\+|\+\+\s*{re.escape(counter)}\b|\b{re.escape(counter)}\s*\+=\s*1\b)", tail):
            continue
        # Convert excerpt offset into original source line.  The excerpt begins
        # on the function declaration's original line.
        loop_line = base_line + text[:m.start()].count("\n")
        for expr, source in [
            (f"{counter} >= {init_map[counter]}", "COUNTER_LOWER_BOUND"),
            (f"{counter} <= ({bound})", "COUNTER_UPPER_BOUND"),
        ]:
            cid = _sid("e70loop", str(pack.get("target_function_id", "")), loop_line, expr)
            hints.append({
                "scaffold_id": cid,
                "candidate_id": cid,
                "kind": "LOOP_INVARIANT",
                "clause_kind": "LOOP_INVARIANT",
                "target_pack_id": str(pack.get("target_pack_id", "")),
                "target_function_id": str(pack.get("target_function_id", "")),
                "target_function": str(pack.get("target_function", "")),
                "target_entity_id": str(pack.get("target_function_id", "")),
                "rendered_acsl": f"loop invariant {expr};",
                "insertion": {
                    "anchor_entity_id": str(pack.get("target_function_id", "")),
                    "function_original_line": base_line,
                    "entity_original_line": loop_line,
                    "placement": "BEFORE_LOOP",
                },
                "status": "STATICALLY_ADMISSIBLE",
                "certification_state": "UNCERTIFIED",
                "source": source,
                "proof_only": True,
            })
    unique: Dict[Tuple[int, str], Dict[str, Any]] = {}
    for h in hints:
        unique[(int(as_mapping(h.get("insertion")).get("entity_original_line", 0) or 0), str(h.get("rendered_acsl", "")))] = h
    return sorted(unique.values(), key=lambda x: (int(as_mapping(x.get("insertion")).get("entity_original_line", 0) or 0), str(x.get("scaffold_id", ""))))[:max(0, int(max_hints))]



def _e93_old_to_pre(expr: str) -> str:
    """Rewrite postcondition-only ``\\old`` labels for proof-only loop context."""
    text = str(expr or "")
    # The generated E9.3 relations oldify only balanced lvalues/expressions.
    # Parse balanced parentheses instead of a regex so nested array terms work.
    out: List[str] = []
    i = 0
    token = r"\old("
    while i < len(text):
        j = text.find(token, i)
        if j < 0:
            out.append(text[i:]); break
        out.append(text[i:j])
        start = j + len(token)
        depth = 1; k = start
        while k < len(text) and depth:
            if text[k] == "(": depth += 1
            elif text[k] == ")": depth -= 1
            k += 1
        if depth:
            out.append(text[j:]); break
        inner = text[start:k-1]
        out.append(r"\at(" + inner + ",Pre)")
        i = k
    return "".join(out)


def _e93_quantified_prefix_hints(pack: Mapping[str, Any], candidate: Mapping[str, Any], max_hints: int) -> List[Dict[str, Any]]:
    """Derive an inductive prefix witness for a quantified loop-write postcondition.

    This is proof-shape adaptation, not a new interface specification: the
    scaffold is proof-only and WP must prove it.  It is generated only from the
    precise proof-shape metadata attached by the residual indexed-write lift.
    """
    shape = as_mapping(candidate.get("proof_shape"))
    if str(shape.get("kind", "")) != "INDEXED_LOOP_WRITE":
        return []
    ivar = str(shape.get("induction_variable", "")).strip()
    qvar = str(shape.get("quantifier_variable", "__e_idx")).strip() or "__e_idx"
    target = str(shape.get("target_template", "")).strip()
    rhs = str(shape.get("rhs_template", "")).strip()
    bound_entry = str(shape.get("bound_entry_expression", "")).strip()
    source_bound = str(shape.get("source_bound_expression", "")).strip() or bound_entry
    try:
        loop_line = int(shape.get("loop_original_line", 0) or 0)
    except (TypeError, ValueError):
        loop_line = 0
    fn = as_mapping(pack.get("function"))
    base_line = int(fn.get("original_line", fn.get("line", 0)) or 0)
    if not ivar or not target or not rhs or not bound_entry or loop_line <= 0:
        return []

    text = str(pack.get("source_excerpt", ""))
    # Re-confirm the zero-based unit-increment proof shape on source; metadata
    # alone is not enough to place an induction invariant.
    if not re.search(rf"\bfor\s*\([^;]*\b{re.escape(ivar)}\s*=\s*0\s*;[^;]*;[^)]*(?:{re.escape(ivar)}\s*\+\+|\+\+\s*{re.escape(ivar)}|{re.escape(ivar)}\s*\+=\s*1)", text, re.S):
        return []

    kvar = "__e_k"
    inv_target = re.sub(rf"\b{re.escape(qvar)}\b", kvar, target)
    inv_rhs = re.sub(rf"\b{re.escape(qvar)}\b", kvar, rhs)
    inv_rhs = _e93_old_to_pre(inv_rhs)
    inv_target = _e93_old_to_pre(inv_target)
    source_bound = _e93_old_to_pre(source_bound)

    exprs = [
        (f"0 <= {ivar}", "INDUCTION_COUNTER_LOWER"),
        (f"{ivar} <= ({source_bound})", "INDUCTION_COUNTER_UPPER"),
        (f"\\forall integer {kvar}; 0 <= {kvar} < {ivar} ==> {inv_target} == ({inv_rhs})", "INDUCTIVE_PREFIX_RELATION"),
    ]
    hints: List[Dict[str, Any]] = []
    for expr, source in exprs[:max(0, int(max_hints))]:
        cid = _sid("e93prefix", str(pack.get("target_function_id", "")), loop_line, expr)
        hints.append({
            "scaffold_id": cid,
            "candidate_id": cid,
            "kind": "LOOP_INVARIANT",
            "clause_kind": "LOOP_INVARIANT",
            "target_pack_id": str(pack.get("target_pack_id", "")),
            "target_function_id": str(pack.get("target_function_id", "")),
            "target_function": str(pack.get("target_function", "")),
            "target_entity_id": str(pack.get("target_function_id", "")),
            "rendered_acsl": f"loop invariant {expr};",
            "insertion": {
                "anchor_entity_id": str(pack.get("target_function_id", "")),
                "function_original_line": base_line,
                "entity_original_line": loop_line,
                "placement": "BEFORE_LOOP",
            },
            "status": "STATICALLY_ADMISSIBLE",
            "certification_state": "UNCERTIFIED",
            "source": source,
            "proof_only": True,
            "derived_from_candidate_id": str(candidate.get("candidate_id", "")),
        })
    return hints


def _compact_expr(text: str) -> str:
    value = re.sub(r"\s+", "", str(text or ""))
    changed = True
    while changed and len(value) >= 2 and value[0] == "(" and value[-1] == ")":
        depth = 0; changed = False; ok = True
        for i, ch in enumerate(value):
            if ch == "(": depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(value)-1:
                    ok = False; break
        if ok and depth == 0:
            value = value[1:-1]; changed = True
    return value


def _split_top_equality(expr: str) -> Optional[Tuple[str, str]]:
    text = str(expr or "")
    par = br = brc = 0
    i = 0
    while i < len(text)-1:
        ch = text[i]
        if ch == "(": par += 1
        elif ch == ")": par = max(0, par-1)
        elif ch == "[": br += 1
        elif ch == "]": br = max(0, br-1)
        elif ch == "{": brc += 1
        elif ch == "}": brc = max(0, brc-1)
        elif par == br == brc == 0 and text.startswith("==", i):
            return text[:i].strip(), text[i+2:].strip()
        i += 1
    return None


def _e111_abductive_quantified_prefix_hints(
    pack: Mapping[str, Any], candidate: Mapping[str, Any], max_hints: int
) -> List[Dict[str, Any]]:
    """Infer a proof-only induction prefix from a quantified E postcondition.

    This channel is deliberately narrower than Stage-D loop synthesis.  It does
    not create a metric-facing loop contract.  It only recognizes a zero-based,
    unit-increment source loop whose bound and written indexed target exactly
    match an already proposed quantified ENSURES.  Every invariant is then
    proved together with that ENSURES by WP and is discarded from final.c.
    """
    if str(candidate.get("clause_kind", "")).upper() != "ENSURES":
        return []
    strategy = str(candidate.get("generation_strategy", ""))
    channels = {str(x) for x in as_list(candidate.get("generation_channels"))}
    if "ABDUCTION" not in strategy and not any("ABDUCT" in x for x in channels):
        return []

    rendered = str(candidate.get("rendered_acsl", "") or "")
    qm = re.match(
        r"^\s*ensures\s+\\forall\s+integer\s+([A-Za-z_]\w*)\s*;\s*"
        r"0\s*<=\s*\1\s*<\s*(.+?)\s*==>\s*(.+?)\s*;\s*$",
        rendered, re.S,
    )
    if not qm:
        return []
    qvar, bound, relation = qm.group(1), qm.group(2).strip(), qm.group(3).strip()
    eq = _split_top_equality(relation)
    if eq is None:
        return []
    target, rhs = eq
    if not re.search(rf"\[\s*[^\]]*\b{re.escape(qvar)}\b[^\]]*\]", target):
        return []

    excerpt = str(pack.get("source_excerpt", "") or "")
    fn = as_mapping(pack.get("function"))
    base_line = int(fn.get("original_line", fn.get("line", 0)) or 0)
    if not excerpt or base_line <= 0:
        return []

    loop_re = re.compile(
        r"\bfor\s*\(\s*(?:[A-Za-z_]\w*(?:\s+[A-Za-z_]\w*)*\s+)?"
        r"(?P<i>[A-Za-z_]\w*)\s*=\s*0\s*;\s*(?P=i)\s*<\s*(?P<b>[^;]+)\s*;"
        r"\s*(?P<step>[^)]*)\)", re.S,
    )
    matches: List[Tuple[re.Match[str], str]] = []
    for lm in loop_re.finditer(excerpt):
        ivar = lm.group("i")
        step = lm.group("step")
        if not re.search(rf"(?:\b{re.escape(ivar)}\s*\+\+|\+\+\s*{re.escape(ivar)}\b|\b{re.escape(ivar)}\s*\+=\s*1\b)", step):
            continue
        if _compact_expr(lm.group("b")) != _compact_expr(bound):
            continue
        # Conservatively inspect the lexical loop body only.
        cursor = lm.end()
        while cursor < len(excerpt) and excerpt[cursor].isspace(): cursor += 1
        if cursor < len(excerpt) and excerpt[cursor] == "{":
            depth = 1; end = cursor + 1
            while end < len(excerpt) and depth:
                if excerpt[end] == "{": depth += 1
                elif excerpt[end] == "}": depth -= 1
                end += 1
            if depth:
                continue
            body = excerpt[cursor+1:end-1]
        else:
            semi = excerpt.find(";", cursor)
            if semi < 0: continue
            body = excerpt[cursor:semi+1]
        target_i = re.sub(rf"\b{re.escape(qvar)}\b", ivar, target)
        compact_body = _compact_expr(body)
        compact_target = _compact_expr(target_i)
        if not re.search(re.escape(compact_target) + r"(?:=|\*=|\+=|-=|/=)", compact_body):
            continue
        matches.append((lm, ivar))
    if len(matches) != 1:
        return []

    lm, ivar = matches[0]
    loop_line = base_line + excerpt[:lm.start()].count("\n")
    kvar = "__e_k"
    inv_target = re.sub(rf"\b{re.escape(qvar)}\b", kvar, target)
    inv_rhs = re.sub(rf"\b{re.escape(qvar)}\b", kvar, rhs)
    inv_target = _e93_old_to_pre(inv_target)
    inv_rhs = _e93_old_to_pre(inv_rhs)
    inv_bound = _e93_old_to_pre(bound)
    exprs = [
        (f"0 <= {ivar}", "ABDUCTIVE_INDUCTION_COUNTER_LOWER"),
        (f"{ivar} <= ({inv_bound})", "ABDUCTIVE_INDUCTION_COUNTER_UPPER"),
        (f"\\forall integer {kvar}; 0 <= {kvar} < {ivar} ==> {inv_target} == ({inv_rhs})", "ABDUCTIVE_INDUCTIVE_PREFIX_RELATION"),
    ]
    hints: List[Dict[str, Any]] = []
    for expr, source in exprs[:max(0, int(max_hints))]:
        cid = _sid("e111prefix", str(pack.get("target_function_id", "")), loop_line, expr)
        hints.append({
            "scaffold_id": cid, "candidate_id": cid,
            "kind": "LOOP_INVARIANT", "clause_kind": "LOOP_INVARIANT",
            "target_pack_id": str(pack.get("target_pack_id", "")),
            "target_function_id": str(pack.get("target_function_id", "")),
            "target_function": str(pack.get("target_function", "")),
            "target_entity_id": str(pack.get("target_function_id", "")),
            "rendered_acsl": f"loop invariant {expr};",
            "insertion": {
                "anchor_entity_id": str(pack.get("target_function_id", "")),
                "function_original_line": base_line,
                "entity_original_line": loop_line,
                "placement": "BEFORE_LOOP",
            },
            "status": "STATICALLY_ADMISSIBLE", "certification_state": "UNCERTIFIED",
            "source": source, "proof_only": True,
            "derived_from_candidate_id": str(candidate.get("candidate_id", "")),
        })
    return hints

def synthesize_scaffolds(*, stage_d: Mapping[str, Any], candidate: Mapping[str, Any], max_hints: int = 12) -> Dict[str, Any]:
    fname = str(candidate.get("target_function", ""))
    pack = _function_pack(stage_d, fname)
    if not pack:
        return {"policy_version": SCAFFOLD_POLICY_VERSION, "function": fname, "assertions": [], "loop_invariants": [], "num_hints": 0, "reason": "NO_TARGET_PACK"}
    strategy = str(str(candidate.get("generation_strategy", "") or as_mapping(candidate.get("source_recovery")).get("strategy", "")))
    if strategy == "BOUNDED_COUNTER_RETURN_RANGE":
        loop = _bounded_loop_hints(pack, max_hints)
        assertions: List[Dict[str, Any]] = []
    elif strategy in {"INDEXED_LOOP_WRITE_QUANTIFIED_LIFT", "EXIT_REACHING_INDEXED_WRITE_QUANTIFIED_LIFT"}:
        loop = _e93_quantified_prefix_hints(pack, candidate, max_hints)
        assertions = []
    else:
        loop = _e111_abductive_quantified_prefix_hints(pack, candidate, max_hints)
        assertions = [] if loop else _simple_assertion_hints(pack, max_hints)
    return {
        "policy_version": SCAFFOLD_POLICY_VERSION,
        "function": fname,
        "candidate_id": str(candidate.get("candidate_id", "")),
        "strategy": strategy,
        "assertions": assertions,
        "loop_invariants": loop,
        "num_assertions": len(assertions),
        "num_loop_invariants": len(loop),
        "num_hints": len(assertions) + len(loop),
        "proof_only": True,
        "oracle_used": False,
    }


def materialize_assertions(source_text: str, assertions: Sequence[Mapping[str, Any]]) -> Tuple[str, Dict[str, Any]]:
    """Insert proof-only `//@ assert` lines after original source lines.

    This function is used only when no loop-invariant scaffold is present in the
    same trial, so later Stage-D insertion coordinates remain valid for the
    function-level interface contract.
    """
    if not assertions:
        return source_text, {"insertions": [], "num_assertions": 0}
    lines = source_text.splitlines(keepends=True)
    newline = _newline_for(source_text)
    records = []
    grouped: Dict[int, List[Mapping[str, Any]]] = {}
    for h in assertions:
        line = int(h.get("original_line", 0) or 0)
        if 1 <= line <= len(lines):
            grouped.setdefault(line, []).append(h)
    for line in sorted(grouped, reverse=True):
        original = lines[line-1]
        indent = original[:len(original)-len(original.lstrip(" \t"))]
        block = "".join(f"{indent}//@ {str(h.get('rendered_acsl','')).strip()}{newline}" for h in grouped[line])
        lines.insert(line, block)  # after original line (0-based insertion index line)
        records.append({"line": line, "placement": "AFTER_SOURCE_LINE", "scaffold_ids": [str(h.get("scaffold_id", "")) for h in grouped[line]], "rendered_block": block})
    return "".join(lines), {"policy_version": SCAFFOLD_POLICY_VERSION, "insertions": sorted(records, key=lambda x: x["line"]), "num_assertions": sum(len(v) for v in grouped.values())}


def _render_contract_block(items: Sequence[Mapping[str, Any]], *, indent: str, newline: str) -> str:
    if not items:
        return ""
    order = {"REQUIRES": 0, "ASSIGNS": 1, "ENSURES": 2, "LOOP_INVARIANT": 0, "LOOP_ASSIGNS": 1, "LOOP_VARIANT": 2}
    clauses = [str(x.get("rendered_acsl", "")).strip() for x in sorted(items, key=lambda x: (order.get(str(x.get("clause_kind", "")), 99), str(x.get("candidate_id", "")))) if str(x.get("rendered_acsl", "")).strip()]
    if not clauses:
        return ""
    if len(clauses) == 1:
        return f"{indent}/*@ {clauses[0]} */{newline}"
    return f"{indent}/*@{newline}" + "".join(f"{indent}  {c}{newline}" for c in clauses) + f"{indent}*/{newline}"


def materialize_proof_witness(
    source_text: str,
    *,
    interface_candidates: Sequence[Mapping[str, Any]],
    loop_invariants: Sequence[Mapping[str, Any]],
    assertions: Sequence[Mapping[str, Any]],
) -> Tuple[str, Dict[str, Any]]:
    """Materialize contracts and proof-only hints in one original-line pass."""
    lines = source_text.splitlines(keepends=True)
    newline = _newline_for(source_text)
    before: Dict[int, List[Mapping[str, Any]]] = {}
    after: Dict[int, List[Mapping[str, Any]]] = {}
    interface_ids: List[str] = []
    loop_ids: List[str] = []
    for c in list(interface_candidates) + list(loop_invariants):
        ins = as_mapping(c.get("insertion"))
        placement = str(ins.get("placement", ""))
        if placement == "BEFORE_FUNCTION_DEFINITION":
            line = int(ins.get("function_original_line", ins.get("entity_original_line", 0)) or 0)
            interface_ids.append(str(c.get("candidate_id", "")))
        elif placement == "BEFORE_LOOP":
            line = int(ins.get("entity_original_line", 0) or 0)
            loop_ids.append(str(c.get("candidate_id", "")))
        else:
            continue
        if 1 <= line <= len(lines):
            before.setdefault(line, []).append(c)
    assertion_ids: List[str] = []
    for h in assertions:
        line = int(h.get("original_line", 0) or 0)
        if 1 <= line <= len(lines):
            after.setdefault(line, []).append(h)
            assertion_ids.append(str(h.get("scaffold_id", "")))
    out: List[str] = []
    records: List[Dict[str, Any]] = []
    for idx, raw in enumerate(lines, 1):
        if idx in before:
            items = before[idx]
            is_loop = all(str(as_mapping(x.get("insertion")).get("placement", "")) == "BEFORE_LOOP" for x in items)
            indent = raw[:len(raw)-len(raw.lstrip(" \t"))] if is_loop else ""
            block = _render_contract_block(items, indent=indent, newline=newline)
            out.append(block)
            records.append({"line": idx, "placement": "BEFORE_LOOP" if is_loop else "BEFORE_FUNCTION_DEFINITION", "candidate_ids": [str(x.get("candidate_id", "")) for x in items], "rendered_block": block})
        out.append(raw)
        if idx in after:
            indent = raw[:len(raw)-len(raw.lstrip(" \t"))]
            block = "".join(f"{indent}//@ {str(h.get('rendered_acsl','')).strip()}{newline}" for h in after[idx])
            out.append(block)
            records.append({"line": idx, "placement": "AFTER_SOURCE_LINE", "scaffold_ids": [str(h.get("scaffold_id", "")) for h in after[idx]], "rendered_block": block})
    return "".join(out), {
        "policy_version": SCAFFOLD_POLICY_VERSION,
        "selected_candidate_ids": sorted_unique(interface_ids),
        "loop_scaffold_candidate_ids": sorted_unique(loop_ids),
        "assertion_scaffold_ids": sorted_unique(assertion_ids),
        "num_interface_candidates": len(set(interface_ids)),
        "num_loop_scaffolds": len(set(loop_ids)),
        "num_assertion_scaffolds": len(set(assertion_ids)),
        "insertions": sorted(records, key=lambda x: (int(x["line"]), str(x["placement"]))),
        "preexisting_only": False,
        "skipped_preexisting_or_duplicate_candidate_ids": [],
        "proof_only_scaffolds_excluded_from_metric_output": True,
    }

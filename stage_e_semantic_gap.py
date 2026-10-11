"""Evidence-aligned semantic-gap analysis for AbduceSpec StageE.12.14.

The Stage-D completion lattice is useful for structural planning, but a slot is
not a semantic adequacy certificate.  This module therefore derives small,
source-grounded semantic evidence atoms from Stage-B/Stage-D evidence and asks
whether the *selected Stage-D contracts* actually express each atom with equal
or greater strength.  Stage E works on uncovered atoms, not merely uncovered
slots.

No oracle, mutation, benchmark name, or Stage-D preview C is used here.
"""
from __future__ import annotations

from collections import defaultdict
import hashlib
import re
from typing import Any, Dict, List, Mapping, Sequence, Set, Tuple

from stage_e_build import SEMANTIC_GAP_POLICY_VERSION
from stage_e_evidence_bridge import stage_b_function_facts, transition_stage_b_support
from stage_e_utils import as_list, as_mapping, sorted_unique
from stage_e_semantic_equivalence import canonical_expression, exact_result_entails_return_atom

COMPONENT_REVISION = "StageE.12.14"


def _sid(prefix: str, *parts: Any) -> str:
    blob = "\x1f".join(str(x) for x in parts)
    return f"{prefix}:{hashlib.sha256(blob.encode('utf-8', errors='replace')).hexdigest()[:20]}"


def _compact(x: Any) -> str:
    return re.sub(r"\s+", "", str(x or ""))


def _function_source_text(pack: Mapping[str, Any], source_text: str = "") -> str:
    """Return the complete original function text when line metadata is available.

    Stage-D target-pack excerpts may be intentionally truncated on large functions.
    Boundary projection must therefore prefer the original C source supplied to
    Stage E; otherwise automatic arrays/temporaries near the beginning of a large
    function can be mistaken for externally observable state.
    """
    raw = str(source_text or "")
    fn = as_mapping(pack.get("function"))
    try:
        start = int(fn.get("original_line", fn.get("line", 0)) or 0)
    except Exception:
        start = 0
    end = 0
    for key in ("original_end_line", "end_line", "original_body_end_line", "body_end_line"):
        try:
            end = max(end, int(fn.get(key, 0) or 0))
        except Exception:
            pass
    if raw and start > 0 and end >= start:
        lines = raw.splitlines()
        lo = max(0, start - 1)
        hi = min(len(lines), end)
        if lo < hi:
            return "\n".join(lines[lo:hi])
    return str(pack.get("source_excerpt", "") or "")


def _norm_kind(x: Any) -> str:
    v = str(x or "").strip().upper().replace(" ", "_")
    return {"POSTCONDITION":"ENSURES", "PRECONDITION":"REQUIRES", "INVARIANT":"LOOP_INVARIANT", "VARIANT":"LOOP_VARIANT", "LOOPASSIGNS":"LOOP_ASSIGNS"}.get(v, v)


def _candidate_map(stage_d: Mapping[str, Any]) -> Dict[str, Mapping[str, Any]]:
    return {str(c.get("candidate_id","")): c for c in as_list(stage_d.get("candidates")) if isinstance(c, Mapping) and str(c.get("candidate_id",""))}


def _group_map(stage_d: Mapping[str, Any]) -> Dict[str, Mapping[str, Any]]:
    return {str(g.get("candidate_group_id","")): g for g in as_list(stage_d.get("candidate_groups")) if isinstance(g, Mapping) and str(g.get("candidate_group_id",""))}


def _selected_candidate_ids(stage_d: Mapping[str, Any], baseline_manifest: Mapping[str, Any]) -> Set[str]:
    # E12 may physically prune a selected-D ENSURES while conservatively proving
    # that the retained D theory entails it.  Such a clause remains valid for
    # semantic-coverage accounting but is not reinserted into the metric artifact.
    coverage = baseline_manifest.get("semantic_coverage_candidate_ids")
    values = coverage if coverage is not None else baseline_manifest.get("effective_stage_d_candidate_ids")
    return {str(x) for x in as_list(values) if str(x)}


def _function_return_type(pack: Mapping[str, Any]) -> str:
    fn = as_mapping(pack.get("function"))
    for key in ("return_type", "result_type", "type"):
        val = str(fn.get(key, "") or "").strip()
        if val:
            return val
    decl = str(fn.get("declaration", "") or fn.get("signature", ""))
    m = re.match(r"^\s*(.*?)\s+[A-Za-z_]\w*\s*\(", decl)
    return m.group(1).strip() if m else ""


def function_returns_void(pack: Mapping[str, Any]) -> bool:
    typ = _function_return_type(pack)
    if typ:
        return bool(re.match(r"^\s*void\s*$", typ))
    decl = str(as_mapping(pack.get("function")).get("declaration", "") or as_mapping(pack.get("function")).get("signature", ""))
    return bool(re.match(r"^\s*void\b", decl))


def _line_number(record: Mapping[str, Any]) -> int:
    for key in ("original_line", "line", "source_line", "original_lineno"):
        try:
            value = int(record.get(key, 0) or 0)
        except (TypeError, ValueError):
            value = 0
        if value > 0:
            return value
    return 0


def _direct_return_case_index(pack: Mapping[str, Any]) -> Tuple[Set[int], Set[str]]:
    """Return direct source-return coordinates advertised by the target pack.

    Stage-D target packs may contain interprocedural semantic transitions copied
    from callees.  Treating every ``fact_type=RETURN`` transition as the caller's
    own return creates false residual atoms (for example a helper getter's
    ``return arr[index]`` being projected as the caller's ``\result``).  The
    function summary's return_cases are the authoritative direct-return inventory
    for this projection step.
    """
    summary = as_mapping(pack.get("function_summary"))
    lines: Set[int] = set()
    expressions: Set[str] = set()
    for case in as_list(summary.get("return_cases")):
        if not isinstance(case, Mapping):
            continue
        line = _line_number(case)
        if line > 0:
            lines.add(line)
        expr = str(case.get("expression", "") or case.get("value", "")).strip()
        if expr:
            expressions.add(_compact(expr))
    return lines, expressions


def _is_direct_function_return_transition(pack: Mapping[str, Any], tr: Mapping[str, Any]) -> bool:
    """Conservatively decide whether a RETURN transition belongs to this function.

    Fail open only when Stage-D provides no ownership/return-site metadata.  When
    direct return cases are available, a positive source line must match one of
    those sites.  This removes interprocedural callee-return contamination without
    deleting legitimate caller returns or depending on benchmark names.
    """
    target = str(pack.get("target_function", ""))
    for key in ("function", "owner_function", "source_function", "caller"):
        owner = str(tr.get(key, "") or "").strip()
        if owner and target and owner != target:
            return False

    direct_lines, direct_exprs = _direct_return_case_index(pack)
    line = _line_number(tr)
    if direct_lines:
        if line > 0:
            return line in direct_lines
        expr = _compact(tr.get("expression", "") or tr.get("value", ""))
        return bool(expr and expr in direct_exprs)

    # Secondary function-span check when the return-case inventory is absent.
    fn = as_mapping(pack.get("function"))
    start = _line_number(fn)
    end = 0
    for key in ("original_end_line", "end_line", "original_body_end_line", "body_end_line"):
        try:
            end = max(end, int(fn.get(key, 0) or 0))
        except (TypeError, ValueError):
            pass
    if line > 0 and start > 0 and end >= start:
        return start <= line <= end
    return True


def _params(pack: Mapping[str, Any], source_text: str = "") -> Tuple[Set[str], Set[str], Set[str]]:
    fn = as_mapping(pack.get("function")); summary = as_mapping(pack.get("function_summary"))
    recs = [x for x in (as_list(fn.get("parameters")) or as_list(summary.get("parameters"))) if isinstance(x, Mapping)]
    names: Set[str] = set(); ptrs: Set[str] = set()
    for r in recs:
        name = str(r.get("name", ""))
        if not name: continue
        names.add(name)
        decl = str(r.get("declaration", ""))
        try: depth = int(r.get("pointer_depth", 0) or 0)
        except Exception: depth = 0
        if depth > 0 or "*" in decl or bool(r.get("array", False)): ptrs.add(name)

    # Boundary projection must not depend solely on local_symbols: large
    # harness-like functions often retain local array writes only in
    # local_write_expressions.  Their base objects are automatic storage and
    # are not observable through the function interface after return.
    locals_: Set[str] = {str(x) for x in as_list(summary.get("local_symbols")) if str(x)}
    for raw in as_list(summary.get("local_write_expressions")):
        base = _base_name(str(raw or ""))
        if base:
            locals_.add(base)

    # Conservative function-local declaration fallback. source_excerpt contains
    # only the function body in the Stage-D target pack, so names recovered here
    # cannot be file-scope globals. Function declarators are intentionally not
    # matched.
    text = re.sub(r"/\*.*?\*/|//[^\n]*", " ", _function_source_text(pack, source_text), flags=re.S)
    body_start = text.find("{")
    if body_start >= 0:
        body = text[body_start + 1:]
        decl_re = re.compile(
            r"(?:^|[;{}])\s*(?:const\s+|volatile\s+|static\s+|register\s+|unsigned\s+|signed\s+)*"
            r"(?:struct\s+[A-Za-z_]\w*|union\s+[A-Za-z_]\w*|enum\s+[A-Za-z_]\w*|[A-Za-z_]\w*)"
            r"(?:\s*\*+\s*|\s+)([A-Za-z_]\w*)\s*(?:\[[^;]*?\])?\s*(?:=|;|,)",
            re.M,
        )
        for m in decl_re.finditer(body):
            name = str(m.group(1) or "")
            if name and name not in names:
                locals_.add(name)
    return names, ptrs, locals_


def _base_name(target: str) -> str:
    m = re.match(r"^\s*(?:\(\s*\*\s*)?([A-Za-z_]\w*)", str(target or ""))
    return m.group(1) if m else ""


def _declaration_target_name(target: str) -> str:
    """Recover an automatic-local name from Stage-B declaration-shaped WRITE targets.

    Some front-end evidence records an initializer as ``u8 b[10] := {...}``
    instead of the lvalue-only ``b := {...}``.  Treating the leading typedef
    token as the lvalue root made such automatic arrays look like globals in
    E9.5.  This parser is deliberately narrow: it only accepts a declaration
    shape with at least one whitespace-separated type token before the name.
    """
    text = str(target or "").strip()
    if not text or " " not in text:
        return ""
    # Strip a possible initializer marker retained by an upstream serializer.
    text = text.split("=", 1)[0].strip()
    m = re.match(
        r"^(?:const\s+|volatile\s+|static\s+|register\s+|unsigned\s+|signed\s+)*"
        r"(?:struct\s+[A-Za-z_]\w*|union\s+[A-Za-z_]\w*|enum\s+[A-Za-z_]\w*|[A-Za-z_]\w*)"
        r"(?:\s+[A-Za-z_]\w*)*?\s+(?:\*+\s*)?([A-Za-z_]\w*)\s*(?:\[[^]]*\])?$",
        text,
    )
    return str(m.group(1) or "") if m else ""


def _source_declares_local(pack: Mapping[str, Any], name: str, source_text: str = "") -> bool:
    """Conservatively recognize a function-local declaration for ``name``.

    The target-pack source excerpt is function-local, so a declaration found
    after the opening brace cannot be a file-scope global.  This fallback is
    intentionally syntax-light and fail-closed; it does not attempt full C
    parsing and never promotes an uncertain symbol to local storage.
    """
    name = str(name or "").strip()
    if not re.match(r"^[A-Za-z_]\w*$", name):
        return False
    text = re.sub(r"/\*.*?\*/|//[^\n]*", " ", _function_source_text(pack, source_text), flags=re.S)
    brace = text.find("{")
    if brace < 0:
        return False
    body = text[brace + 1:]
    # Accept typedef/primitive/struct/union/enum declarations, pointer stars,
    # arrays and comma-separated declarators.  Reject function declarators.
    pat = re.compile(
        rf"(?:^|[;{{}}])\s*(?:const\s+|volatile\s+|static\s+|register\s+|unsigned\s+|signed\s+)*"
        rf"(?:struct\s+[A-Za-z_]\w*|union\s+[A-Za-z_]\w*|enum\s+[A-Za-z_]\w*|[A-Za-z_]\w*)"
        rf"(?:\s+[A-Za-z_]\w*)*?\s+(?:\*+\s*)?{re.escape(name)}\s*(?:\[[^;]*?\])?\s*(?:=|;|,)",
        re.M,
    )
    return bool(pat.search(body))


def _is_external_write(target: str, pack: Mapping[str, Any], source_text: str = "") -> bool:
    target = str(target or "").strip()
    if not target: return False
    # Declaration-shaped transitions are automatic/local state by construction.
    # They cannot be named in a function contract after the declaration scope.
    if _declaration_target_name(target):
        return False
    params, ptrs, locals_ = _params(pack, source_text)
    base = _base_name(target)
    if not base: return False
    if base in ptrs: return True
    if base in locals_: return False
    if _source_declares_local(pack, base, source_text): return False
    # A scalar by-value parameter is local storage, not externally observable.
    if base in params: return False
    # Remaining named lvalues are globals/static state.
    return True


def _selected_by_function(stage_d: Mapping[str, Any], baseline_manifest: Mapping[str, Any]) -> Dict[str, List[Mapping[str, Any]]]:
    cmap = _candidate_map(stage_d); out: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
    for cid in _selected_candidate_ids(stage_d, baseline_manifest):
        c = cmap.get(cid)
        if not c: continue
        fn = str(c.get("target_function", "") or c.get("function", ""))
        if fn: out[fn].append(c)
    return dict(out)


def _direct_result_exact(text: str) -> bool:
    body = str(text or "").strip()
    # Exact function result equality is stronger than a finite-set/range fact.
    return bool(re.match(r"^\s*ensures\s+\(?\s*\\result\s*==", body)) and "==>" not in body and "||" not in body


def _translate_literals(expr: str) -> str:
    value = str(expr or "").strip()
    value = re.sub(r"\btrue\b", r"\\true", value)
    value = re.sub(r"\bfalse\b", r"\\false", value)
    value = re.sub(r"\bNULL\b", r"\\null", value)
    return value


def _strip_outer_parens(expr: str) -> str:
    text = str(expr or "").strip()
    changed = True
    while changed and len(text) >= 2 and text[0] == "(" and text[-1] == ")":
        changed = False
        depth = 0
        valid = True
        for i, ch in enumerate(text):
            if ch == "(": depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(text) - 1:
                    valid = False; break
                if depth < 0:
                    valid = False; break
        if valid and depth == 0:
            text = text[1:-1].strip(); changed = True
    return text


def _expr_key(expr: Any) -> str:
    return canonical_expression(_translate_literals(str(expr or "")))


def _evidence_aliases(value: Any) -> Set[str]:
    """Normalize cross-stage evidence identifiers without guessing semantics.

    Stage D uses several provenance fields (notably source_fact_ids and
    source_transition_ids) and may prefix an upstream fact with wrappers such as
    ``completion:``.  E9.0 ignored those fields, which made deterministic dormant
    Stage-D clauses invisible to residual semantic atoms.  Aliasing only strips
    known provenance wrappers; arbitrary suffix matching is deliberately avoided.
    """
    raw = str(value or "").strip()
    if not raw:
        return set()
    out = {raw}
    cur = raw
    known = {"completion", "transition", "source", "stageb", "stage_b", "evidence"}
    for _ in range(4):
        if ":" not in cur:
            break
        head, tail = cur.split(":", 1)
        if head.lower() not in known or not tail:
            break
        cur = tail
        out.add(cur)
    return out


def _candidate_evidence_ids(candidate: Mapping[str, Any]) -> Set[str]:
    ids: Set[str] = set()
    keys = (
        "provenance_ids", "evidence_ids", "source_relation_ids",
        "relation_ids", "transition_ids", "source_fact_ids",
        "source_transition_ids", "source_family_ids", "source_demand_ids",
        "supported_demand_ids", "covered_completion_slot_ids",
    )
    for key in keys:
        for value in as_list(candidate.get(key)):
            ids.update(_evidence_aliases(value))
    for container in ("source_recovery", "evidence", "generation_evidence", "provenance", "metadata"):
        rec = as_mapping(candidate.get(container))
        for key in keys:
            for value in as_list(rec.get(key)):
                ids.update(_evidence_aliases(value))
    return ids


def _ensures_body(text: str) -> str:
    m = re.match(r"^\s*ensures\s+(.+?)\s*;\s*$", str(text or ""), re.S)
    return m.group(1).strip() if m else str(text or "").strip()


def _result_rhs(text: str) -> str:
    body = _strip_outer_parens(_ensures_body(text))
    m = re.match(r"^\\result\s*==\s*(.+)$", body, re.S)
    return _strip_outer_parens(m.group(1)) if m else ""


def _candidate_covers_atom(candidate: Mapping[str, Any], atom: Mapping[str, Any]) -> Tuple[bool, str]:
    kind = _norm_kind(candidate.get("clause_kind")); text = str(candidate.get("rendered_acsl", "")); ctext = _compact(text)
    ak = str(atom.get("atom_kind", "")); subject = _compact(atom.get("subject")); expr = _expr_key(atom.get("expression"))
    entity = str(atom.get("target_entity_id", "")); centity = str(candidate.get("target_entity_id", ""))
    atom_evidence: Set[str] = set()
    for x in as_list(atom.get("evidence_ids")):
        atom_evidence.update(_evidence_aliases(x))
    evidence_overlap = bool(atom_evidence & _candidate_evidence_ids(candidate))
    if ak == "RETURN":
        if kind != "ENSURES" or r"\result" not in text: return False, ""
        rhs = _result_rhs(text)
        if rhs and expr and _expr_key(rhs) == expr:
            return True, "EXACT_RESULT_EXPRESSION"
        # A selected Stage-D clause may encode several source return cases in a
        # ternary/behavior formula.  Require the source expression or direct
        # provenance to appear; do not let an unrelated exact result equality
        # blanket-cover every RETURN atom in the function.
        if expr and expr in _expr_key(_ensures_body(text)):
            return True, "RESULT_EXPRESSION_INCLUDED"
        if evidence_overlap:
            return True, "RESULT_EVIDENCE_PROVENANCE"
        entailed, ebasis = exact_result_entails_return_atom(candidate, str(atom.get("expression", "")), [str(x) for x in as_list(atom.get("path_predicates")) if str(x)])
        if entailed:
            return True, ebasis
        return False, ""
    if ak == "WRITE":
        if kind != "ENSURES" or not subject: return False, ""
        if subject not in ctext: return False, ""
        if evidence_overlap:
            return True, "WRITE_EVIDENCE_PROVENANCE"
        # Subject mention alone is insufficient: a failure-path preservation
        # relation must not be credited as covering a success-path write atom.
        if expr and expr in _expr_key(_ensures_body(text)):
            return True, "WRITE_VALUE_RELATION"
        return False, ""
    if ak == "PATH_STABILITY":
        if kind != "ENSURES" or not subject: return False, ""
        guard = _expr_key(atom.get("guard_value"))
        if subject in ctext and r"\old" in text and guard and guard in _expr_key(_ensures_body(text)):
            return True, "EARLY_RETURN_STATE_STABILITY"
        return False, ""
    if ak == "LOOP_FRAME":
        if kind != "LOOP_ASSIGNS": return False, ""
        if entity and centity and entity != centity: return False, ""
        return True, "LOOP_FRAME"
    if ak == "LOOP_CONTROL":
        if kind != "LOOP_INVARIANT": return False, ""
        if entity and centity and entity != centity: return False, ""
        if subject and subject in ctext: return True, "LOOP_CONTROL_SUBJECT"
        return False, ""
    if ak == "FUNCTION_FRAME":
        return (kind == "ASSIGNS", "FUNCTION_FRAME" if kind == "ASSIGNS" else "")
    if ak == "STAGE_C_DEMAND":
        # Demand coverage is handled by stable upstream demand IDs, not text guessing.
        return False, ""
    return False, ""


def candidate_covers_semantic_atom(candidate: Mapping[str, Any], atom: Mapping[str, Any]) -> Tuple[bool, str]:
    """Public fail-closed semantic coverage predicate used by recovery/dominance."""
    return _candidate_covers_atom(candidate, atom)


def _completion_by_function(residual_map: Mapping[str, Any]) -> Dict[str, List[Mapping[str, Any]]]:
    out: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
    for r in as_list(residual_map.get("completion_records")):
        if isinstance(r, Mapping) and str(r.get("function", "")): out[str(r.get("function"))].append(r)
    return dict(out)


def _slot_ids_for_atom(atom: Mapping[str, Any], completion_by_fn: Mapping[str, Sequence[Mapping[str, Any]]]) -> List[str]:
    fn = str(atom.get("function", "")); ak = str(atom.get("atom_kind", "")); subject = _compact(atom.get("subject")); entity = str(atom.get("target_entity_id", ""))
    ids: List[str] = []
    for r in completion_by_fn.get(fn, []):
        sid = str(r.get("completion_slot_id", "")); role = str(r.get("completion_role", "")).upper(); slot = _norm_kind(r.get("interface_slot")); rs = _compact(r.get("subject")); reid = str(r.get("target_entity_id", ""))
        match = False
        if ak == "RETURN" and slot == "ENSURES" and ("RETURN" in role or rs == _compact(r"\result")): match = True
        elif ak == "WRITE" and slot == "ENSURES" and "WRITE" in role:
            match = bool(subject and rs and (subject == rs or subject in rs or rs in subject))
        elif ak == "LOOP_FRAME" and slot == "LOOP_ASSIGNS": match = (not entity or not reid or entity == reid)
        elif ak == "LOOP_CONTROL" and slot == "LOOP_INVARIANT": match = (not entity or not reid or entity == reid) and (not rs or not subject or rs == subject)
        elif ak == "FUNCTION_FRAME" and slot == "ASSIGNS": match = True
        if match and sid: ids.append(sid)
    return sorted_unique(ids)


def _loop_control_subjects(pack: Mapping[str, Any]) -> List[str]:
    """Recover actual loop-control variables rather than completion write targets."""
    loop = as_mapping(pack.get("loop"))
    names: List[str] = []
    for key in ("induction_variable", "index_variable", "counter", "control_variable", "progress_variable", "iterator"):
        value = str(loop.get(key, "") or "").strip()
        if re.match(r"^[A-Za-z_]\w*$", value):
            names.append(value)
    for key in ("progress_dimensions", "control_variables", "induction_variables"):
        for rec in as_list(loop.get(key)):
            if isinstance(rec, Mapping):
                for k in ("variable", "name", "symbol", "subject"):
                    value = str(rec.get(k, "") or "").strip()
                    if re.match(r"^[A-Za-z_]\w*$", value): names.append(value)
            else:
                value = str(rec or "").strip()
                if re.match(r"^[A-Za-z_]\w*$", value): names.append(value)
    text = str(pack.get("source_excerpt", "") or "")
    # Prefer identifiers participating in both a loop condition and a monotone update.
    for m in re.finditer(r"\bfor\s*\(([^;]*);([^;]*);([^)]*)\)", text, re.S):
        init, cond, step = m.groups()
        ids = re.findall(r"\b([A-Za-z_]\w*)\b", cond)
        for name in ids:
            if re.search(rf"(?:\+\+\s*{re.escape(name)}\b|\b{re.escape(name)}\s*\+\+|--\s*{re.escape(name)}\b|\b{re.escape(name)}\s*--|\b{re.escape(name)}\s*[+\-]=)", step):
                names.append(name)
    for m in re.finditer(r"\bwhile\s*\(([^)]*)\)", text, re.S):
        cond = m.group(1)
        for name in re.findall(r"\b([A-Za-z_]\w*)\b", cond):
            if re.search(rf"(?:\+\+\s*{re.escape(name)}\b|\b{re.escape(name)}\s*\+\+|--\s*{re.escape(name)}\b|\b{re.escape(name)}\s*--|\b{re.escape(name)}\s*[+\-]=)", text):
                names.append(name)
    return sorted_unique(names)


def build_semantic_gap_map(*, stage_b: Mapping[str, Any], stage_c: Mapping[str, Any], stage_d: Mapping[str, Any], baseline_manifest: Mapping[str, Any], residual_map: Mapping[str, Any], source_text: str = "") -> Dict[str, Any]:
    selected = _selected_by_function(stage_d, baseline_manifest)
    b_by_fn = stage_b_function_facts(stage_b)
    completion_by_fn = _completion_by_function(residual_map)
    atoms: List[Dict[str, Any]] = []
    analysis_only_atoms: List[Dict[str, Any]] = []

    # Stage-C residual proof demands remain first-class diagnostics, but they are
    # not themselves function-interface semantics.  Earlier Stage E versions put
    # LOCAL_ASSERT / instance observations into the semantic-gap denominator and
    # then tried to synthesize contracts for the caller (often a test harness).
    # Stage D owns broad demand-to-interface synthesis.  Stage E may still reuse a
    # Stage-C demand through the candidate-recovery lane when it is explicitly
    # marked candidate_usable_as_universal, but the raw demand is analysis-only.
    residual_demands = set(str(x) for x in as_list(residual_map.get("residual_stage_c_demand_ids")) if str(x))
    for d in as_list(residual_map.get("demand_records")):
        if not isinstance(d, Mapping) or str(d.get("demand_id", "")) not in residual_demands:
            continue
        did = str(d.get("demand_id")); fn = str(d.get("function", ""))
        analysis_only_atoms.append({
            "atom_id": _sid("eproof", "DEMAND", did),
            "atom_kind": "STAGE_C_DEMAND",
            "function": fn,
            "target_function_id": str(d.get("target_function_id", "")),
            "target_entity_id": str(d.get("target_entity_id", "")),
            "subject": str(d.get("demand_predicate", "") or d.get("demand_semantics", "")),
            "expression": str(d.get("demand_predicate", "") or d.get("demand_semantics", "")),
            "original_line": 0,
            "evidence_ids": [did],
            "completion_slot_ids": [],
            "stage_c_demand_ids": [did],
            "salience": 100.0,
            "projection_grade": "PROOF_DEMAND_ONLY",
            "projection_reason": "STAGE_C_DEMAND_IS_NOT_BY_ITSELF_A_UNIVERSAL_FUNCTION_INTERFACE_FACT",
            "candidate_usable_as_universal": bool(d.get("candidate_usable_as_universal", False)),
            "interface_slot": str(d.get("interface_slot", "")),
            "demand_class": str(d.get("demand_class", "")),
        })

    seen: Set[str] = set()
    for pack in as_list(stage_d.get("target_packs")):
        if not isinstance(pack, Mapping): continue
        fn = str(pack.get("target_function", "")); fid = str(pack.get("target_function_id", "")); entity = str(pack.get("target_entity_id", "") or fid)
        if not fn: continue
        summary = as_mapping(pack.get("function_summary")); b_facts = b_by_fn.get(fn, [])
        returns_void = function_returns_void(pack)
        for tr in as_list(pack.get("semantic_transitions")):
            if not isinstance(tr, Mapping): continue
            ft = str(tr.get("fact_type", "")).upper(); target = str(tr.get("target", "")); value = str(tr.get("value", "") or tr.get("expression", "")); line = int(tr.get("original_line", 0) or 0)
            if ft == "RETURN" and not returns_void:
                if not _is_direct_function_return_transition(pack, tr):
                    analysis_only_atoms.append({
                        "atom_id": _sid("einterret", fn, "RETURN", value, line, fid),
                        "atom_kind": "RETURN", "function": fn,
                        "target_function_id": fid, "target_entity_id": fid,
                        "target_pack_id": str(pack.get("target_pack_id", "")),
                        "subject": r"\result", "expression": value,
                        "path_predicates": [str(x) for x in as_list(tr.get("path_predicates")) if str(x)],
                        "original_line": line,
                        "evidence_ids": sorted_unique([str(tr.get("relation_id", "") or tr.get("transition_id", ""))] + transition_stage_b_support(tr, b_facts)),
                        "projection_grade": "ANALYSIS_ONLY_INTERPROCEDURAL_RETURN_EVIDENCE",
                        "projection_reason": "RETURN_TRANSITION_NOT_OWNED_BY_TARGET_FUNCTION_DIRECT_RETURN_SITE",
                    })
                    continue
                ak, subject = "RETURN", r"\result"
            elif ft == "WRITE":
                if not _is_external_write(target, pack, source_text):
                    analysis_only_atoms.append({
                        "atom_id": _sid("elocal", fn, "WRITE", target, value, line, fid),
                        "atom_kind": "WRITE", "function": fn,
                        "target_function_id": fid, "target_entity_id": fid,
                        "target_pack_id": str(pack.get("target_pack_id", "")),
                        "subject": target, "expression": value,
                        "path_predicates": [str(x) for x in as_list(tr.get("path_predicates")) if str(x)],
                        "original_line": line,
                        "evidence_ids": sorted_unique([str(tr.get("relation_id", "") or tr.get("transition_id", ""))] + transition_stage_b_support(tr, b_facts)),
                        "projection_grade": "ANALYSIS_ONLY_LOCAL_STATE",
                        "projection_reason": "AUTOMATIC_LOCAL_STORAGE_NOT_OBSERVABLE_AT_FUNCTION_BOUNDARY",
                    })
                    continue
                ak, subject = "WRITE", target
            else:
                continue
            semantic_entity = fid if ak in {"RETURN", "WRITE"} else entity
            aid = _sid("egap", fn, ak, subject, value, line, semantic_entity)
            if aid in seen: continue
            seen.add(aid)
            ev = [str(tr.get("relation_id", "") or tr.get("transition_id", ""))]
            ev.extend(transition_stage_b_support(tr, b_facts))
            atom = {"atom_id":aid, "atom_kind":ak, "function":fn, "target_function_id":fid, "target_entity_id":semantic_entity, "target_pack_id":str(pack.get("target_pack_id","")), "subject":subject, "expression":value, "path_predicates":[str(x) for x in as_list(tr.get("path_predicates")) if str(x)], "original_line":line, "evidence_ids":sorted_unique(ev), "stage_c_demand_ids":[], "salience":80.0 if ak=="RETURN" else 75.0, "projection_grade":"INTERFACE_PROJECTABLE"}
            atom["completion_slot_ids"] = _slot_ids_for_atom(atom, completion_by_fn)
            atoms.append(atom)

        # Early-return stability is a distinct semantic atom, not a substitute
        # for the write transition itself. This avoids earlier same-function false
        # closure where `result==failure ==> state unchanged` was credited as
        # covering every write-relation completion slot in the function.
        if not returns_void:
            return_cases = [r for r in as_list(summary.get("return_cases")) if isinstance(r, Mapping)]
            external_writes = [tr for tr in as_list(pack.get("semantic_transitions")) if isinstance(tr, Mapping) and str(tr.get("fact_type","")).upper()=="WRITE" and _is_external_write(str(tr.get("target","")), pack, source_text)]
            if len(return_cases) >= 2 and external_writes:
                by_value: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
                for rc in return_cases:
                    raw = str(rc.get("expression", "") or "").strip()
                    # Restrict the guard discriminator to contract-exportable
                    # literal/boolean/null outcomes. More complex path guards
                    # are handled by Stage-D clauses or independent WP trials.
                    if _expr_key(raw) not in {"0","1",_expr_key(r"\true"),_expr_key(r"\false"),_expr_key(r"\null")}:
                        continue
                    by_value[_expr_key(raw)].append(rc)
                for tr in external_writes:
                    target = str(tr.get("target", "")).strip(); wline = int(tr.get("original_line",0) or 0)
                    if not target or wline <= 0 or "[" in target:
                        continue
                    for _, rcs in by_value.items():
                        rlines = [int(x.get("original_line",0) or 0) for x in rcs]
                        if not rlines or any(x <= 0 or x >= wline for x in rlines):
                            continue
                        guard_raw = str(rcs[0].get("expression", ""))
                        evidence = [str(x.get("return_fact_id", "")) for x in rcs if str(x.get("return_fact_id", ""))]
                        evidence.append(str(tr.get("relation_id", "") or tr.get("transition_id", "")))
                        evidence.extend(transition_stage_b_support(tr, b_facts))
                        paid = _sid("egap", fn, "PATH_STABILITY", target, _expr_key(guard_raw), fid)
                        atoms.append({"atom_id":paid,"atom_kind":"PATH_STABILITY","function":fn,"target_function_id":fid,"target_entity_id":fid,"target_pack_id":str(pack.get("target_pack_id","")),"subject":target,"expression":f"{target}==\\old({target})","guard_value":_translate_literals(guard_raw),"path_predicates":[],"original_line":min(rlines),"evidence_ids":sorted_unique(evidence),"completion_slot_ids":[],"stage_c_demand_ids":[],"salience":60.0})

        slot = _norm_kind(pack.get("interface_slot")); loop = as_mapping(pack.get("loop")); loop_entity = str(pack.get("target_entity_id", ""))
        # LOOP_* and frame-completion slots are Stage-D structural synthesis
        # responsibilities.  Stage E may derive proof-only scaffolds while
        # certifying a boundary ENSURES claim, but it does not count missing loop
        # contracts or broad assigns frames as residual interface semantics.
        if slot in {"LOOP_ASSIGNS", "LOOP_INVARIANT", "LOOP_VARIANT", "ASSIGNS"}:
            kind = {
                "LOOP_ASSIGNS": "LOOP_FRAME",
                "LOOP_INVARIANT": "LOOP_CONTROL",
                "LOOP_VARIANT": "LOOP_TERMINATION",
                "ASSIGNS": "FUNCTION_FRAME",
            }[slot]
            subjects = _loop_control_subjects(pack) if slot == "LOOP_INVARIANT" else []
            if not subjects:
                subjects = ["loop-frame" if slot == "LOOP_ASSIGNS" else ("function-frame" if slot == "ASSIGNS" else "")]
            for subject in subjects:
                analysis_only_atoms.append({
                    "atom_id": _sid("estruct", fn, kind, loop_entity or fid, subject),
                    "atom_kind": kind,
                    "function": fn,
                    "target_function_id": fid,
                    "target_entity_id": loop_entity or fid,
                    "target_pack_id": str(pack.get("target_pack_id", "")),
                    "subject": subject,
                    "expression": "",
                    "path_predicates": [],
                    "original_line": int(loop.get("original_line", 0) or as_mapping(pack.get("function")).get("original_line", 0) or 0),
                    "evidence_ids": [],
                    "stage_c_demand_ids": [],
                    "salience": 40.0,
                    "projection_grade": "STAGE_D_OWNED_STRUCTURAL",
                    "projection_reason": "BROAD_LOOP_OR_FRAME_COMPLETION_BELONGS_TO_STAGE_D",
                })

    # Deduplicate atoms by semantic ID; keep the richest completion/evidence union.
    merged: Dict[str, Dict[str, Any]] = {}
    for a in atoms:
        aid = str(a.get("atom_id")); cur = merged.get(aid)
        if cur is None: merged[aid] = dict(a); continue
        cur["evidence_ids"] = sorted_unique(as_list(cur.get("evidence_ids")) + as_list(a.get("evidence_ids")))
        cur["completion_slot_ids"] = sorted_unique(as_list(cur.get("completion_slot_ids")) + as_list(a.get("completion_slot_ids")))
        cur["stage_c_demand_ids"] = sorted_unique(as_list(cur.get("stage_c_demand_ids")) + as_list(a.get("stage_c_demand_ids")))

    covered: List[str] = []; gaps: List[str] = []
    records: List[Dict[str, Any]] = []
    effective_ids = {str(x) for x in as_list(baseline_manifest.get("effective_stage_d_candidate_ids")) if str(x)}
    theory_coverage_ids = {str(x) for x in as_list(baseline_manifest.get("precision_guard_theory_pruned_stage_d_candidate_ids")) if str(x)}
    for aid, atom in sorted(merged.items()):
        cov_ids: List[str] = []; basis: List[str] = []
        for c in selected.get(str(atom.get("function", "")), []):
            ok, why = _candidate_covers_atom(c, atom)
            if ok:
                cid = str(c.get("candidate_id", ""))
                cov_ids.append(cid)
                basis.append(("PRECISION_GUARD_THEORY_PRESERVED:" + why) if cid in theory_coverage_ids and cid not in effective_ids else why)
        rec = dict(atom); rec["covered_by_stage_d"] = bool(cov_ids); rec["covered_by_candidate_ids"] = sorted_unique(cov_ids); rec["coverage_basis"] = sorted_unique(basis)
        if cov_ids: covered.append(aid)
        else: gaps.append(aid)
        records.append(rec)

    # Structural residual slot IDs remain explicit; atom coverage does not erase
    # them.  This makes E8 able to report both lattice and semantic adequacy.
    return {
        "policy_version": SEMANTIC_GAP_POLICY_VERSION,
        "atoms": records,
        "analysis_only_atoms": analysis_only_atoms,
        "atom_ids": [str(x.get("atom_id")) for x in records],
        "interface_projectable_atom_ids": [str(x.get("atom_id")) for x in records],
        "analysis_only_atom_ids": sorted_unique(str(x.get("atom_id", "")) for x in analysis_only_atoms if str(x.get("atom_id", ""))),
        "covered_atom_ids": sorted_unique(covered),
        "gap_atom_ids": sorted_unique(gaps),
        "summary": {
            "num_semantic_atoms": len(records),
            "num_interface_projectable_atoms": len(records),
            "num_analysis_only_local_state_atoms": sum(1 for x in analysis_only_atoms if x.get("projection_grade")=="ANALYSIS_ONLY_LOCAL_STATE"),
            "num_analysis_only_stage_d_structural_atoms": sum(1 for x in analysis_only_atoms if x.get("projection_grade")=="STAGE_D_OWNED_STRUCTURAL"),
            "num_analysis_only_proof_demand_atoms": sum(1 for x in analysis_only_atoms if x.get("projection_grade")=="PROOF_DEMAND_ONLY"),
            "num_analysis_only_interprocedural_return_atoms": sum(1 for x in analysis_only_atoms if x.get("projection_grade")=="ANALYSIS_ONLY_INTERPROCEDURAL_RETURN_EVIDENCE"),
            "num_stage_d_covered_atoms": len(set(covered)),
            "num_semantic_gap_atoms": len(set(gaps)),
            "semantic_gap_ratio": (len(set(gaps))/len(records)) if records else 0.0,
            "num_return_gap_atoms": sum(1 for x in records if x.get("atom_kind")=="RETURN" and not x.get("covered_by_stage_d")),
            "num_write_gap_atoms": sum(1 for x in records if x.get("atom_kind")=="WRITE" and not x.get("covered_by_stage_d")),
            "num_path_stability_gap_atoms": sum(1 for x in records if x.get("atom_kind")=="PATH_STABILITY" and not x.get("covered_by_stage_d")),
            "num_loop_gap_atoms": sum(1 for x in records if str(x.get("atom_kind","")).startswith("LOOP_") and not x.get("covered_by_stage_d")),
            "num_stage_c_gap_atoms": sum(1 for x in records if x.get("atom_kind")=="STAGE_C_DEMAND" and not x.get("covered_by_stage_d")),
            "num_semantic_normalization_or_entailment_covered_atoms": sum(1 for x in records if any(str(b).startswith("EXACT_") for b in as_list(x.get("coverage_basis")))),
        },
        "oracle_used": False,
        "stage_d_preview_c_used": False,
    }

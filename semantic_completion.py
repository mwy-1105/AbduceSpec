"""Stage D semantic-completion planning (D3.6 policy V5).

The planner creates *semantic completion obligations*, not ACSL text.  Stage C
continues to describe proof-critical gaps.  This module describes the additional
contract envelope that is needed when the research objective is complete
specification synthesis rather than only proof repair.

Completeness is deliberately evidence-relative and fine grained.  A single
``ensures`` clause does not close an entire postcondition slot: return behavior
and every recovered observable write family receive independent completion
obligations.  Likewise pointer memory-safety, loop control, loop writes, loop
frames, and termination are tracked independently.  Unsupported or ambiguous
semantics remain uncovered and are eligible for bounded LLM fallback; they are
never filled with vacuous clauses merely to make a report look complete.
"""
from __future__ import annotations

from collections import defaultdict
import re
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Tuple

from stage_d_index import StageDInputs
from stage_d_settings import MAX_COMPLETION_FACTS_PER_FUNCTION, MAX_COMPLETION_SOURCE_CHARS
from stage_d_utils import stable_hash, unique_preserve
from target_pack import build_target_packs
from typed_acsl_ir import free_symbols, node_type, parse_expression, render_expression

_FUNCTION_SLOTS = {"REQUIRES", "ASSIGNS", "ENSURES"}
_LOOP_SLOTS = {"LOOP_INVARIANT", "LOOP_ASSIGNS", "LOOP_VARIANT"}
_TRUE_TEXT = {"", "1", "true", "\\true"}


def _compact(text: Any) -> str:
    return re.sub(r"\s+", "", str(text or ""))


def _root(text: Any) -> str:
    match = re.match(r"\s*\(?\s*\*?\s*([A-Za-z_][A-Za-z0-9_]*)", str(text or ""))
    return match.group(1) if match else ""


def _function_name(function: Mapping[str, Any]) -> str:
    return str(function.get("name") or function.get("function") or "")


def _local_pointer_aliases(inputs: StageDInputs, function_id: str) -> Dict[str, str]:
    """Recover stable local aliases whose RHS is already interface-visible.

    Stage B deliberately distinguishes local writes from externally observable
    effects.  Stage D still needs a small amount of *representation* recovery
    so a local pointer such as ``xs = p->xs`` does not hide writes through
    ``xs[i]`` from the function contract planner.  This routine performs no
    semantic guessing: only direct, certification-grade local assignments with
    an interface-visible pointer/array RHS are accepted, and later reassignment
    invalidates the alias.
    """
    body = inputs.types.clone_for_function(function_id)
    interface = inputs.types.clone_for_function(function_id, include_locals=False)
    allowed = interface.allowed_interface_symbols()
    locals_ = set(inputs.types.function_local_symbols.get(function_id, {})) | {str(x) for x in (inputs.function_summaries.get(function_id, {}).get("local_symbols", []) or []) if str(x)}
    aliases: Dict[str, str] = {}
    facts = sorted(
        inputs.facts_by_function.get(function_id, []),
        key=lambda x: (
            int((x.get("raw", {}) or {}).get("function_local_token_index", (x.get("raw", {}) or {}).get("token_index", 0)) or 0),
            int(x.get("original_line", 0) or 0),
            str(x.get("entity_id", "")),
        ),
    )
    for fact in facts:
        if str(fact.get("fact_type", "")) != "WRITE" or not bool(fact.get("eligible_for_certification", True)):
            continue
        target = str(fact.get("target", "")).strip()
        value = str(fact.get("value") or fact.get("expression") or "").strip()
        if target not in locals_ or not value:
            continue
        try:
            rhs = parse_expression(value, body)
        except Exception:
            aliases.pop(target, None)
            continue
        symbols = set(free_symbols(rhs))
        rhs_type = node_type(rhs)
        if symbols and symbols <= allowed and rhs_type.kind in {"POINTER", "ARRAY"}:
            aliases[target] = render_expression(rhs)
        else:
            aliases.pop(target, None)
    return aliases


def _apply_root_alias(text: str, aliases: Mapping[str, str]) -> str:
    value = str(text or "").strip()
    root = _root(value)
    replacement = aliases.get(root, "")
    if not root or not replacement:
        return value
    simple_lvalue = re.fullmatch(
        r"[A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*|\[[^\]]+\])*",
        replacement,
    )
    rendered = replacement if simple_lvalue else f"({replacement})"
    return re.sub(rf"^\s*{re.escape(root)}\b", rendered, value, count=1)


def _normalize_local_index_family(
    text: str,
    *,
    body_context: Any,
    interface_context: Any,
) -> str:
    """Lift a local-indexed array lvalue to an interface-visible region.

    ``p->v[a]`` is not a legal function-contract subject when ``a`` is local.
    If the indexed base has a statically known C array extent, the observable
    family is conservatively widened to ``p->v[0..EXTENT-1]``.  Member suffixes
    are preserved, e.g. ``p->xs[v].dir`` becomes
    ``p->xs[0..EXTENT-1].dir``.  If no such sound widening is available the
    original descriptive subject is retained for explicit residual handling;
    it is never silently treated as interface-visible.
    """
    value = str(text or "").strip()
    try:
        parsed = parse_expression(value, body_context)
    except Exception:
        return value
    if set(free_symbols(parsed)) <= interface_context.allowed_interface_symbols():
        return value

    # Find a single source-level index occurrence.  Nested/multidimensional
    # indices remain fail-closed unless each dimension is independently
    # recoverable by later synthesis.
    match = re.match(r"^(?P<base>.+?)\[(?P<index>[^\[\]]+)\](?P<suffix>(?:\.|->).+)?$", value)
    if not match:
        return value
    base_text = match.group("base").strip()
    index_text = match.group("index").strip()
    suffix = match.group("suffix") or ""
    try:
        base_ast = parse_expression(base_text, interface_context)
        index_ast = parse_expression(index_text, body_context)
    except Exception:
        return value
    if not (set(free_symbols(index_ast)) - interface_context.allowed_interface_symbols()):
        return value
    base_type = node_type(base_ast)
    dimensions = list(base_type.array_dimensions or ())
    if not dimensions:
        return value
    extent = str(dimensions[0]).strip()
    if not extent:
        return value
    try:
        extent_ast = parse_expression(extent, interface_context)
    except Exception:
        return value
    if set(free_symbols(extent_ast)) - interface_context.allowed_interface_symbols():
        return value
    return f"{base_text}[0..({extent})-1]{suffix}"


def _family_shape(text: str) -> str:
    """Canonical lvalue-family shape, ignoring concrete/range indices."""
    value = re.sub(r"\[[^\[\]]*\]", "[]", str(text or ""))
    return _compact(value)


def _function_observable_effects(
    inputs: StageDInputs,
    function_id: str,
    summary: Mapping[str, Any],
) -> List[str]:
    """Return interface-oriented observable write families.

    The frozen Stage B summary is authoritative for *what* may be written.  D3.1
    additionally normalizes representation-only local aliases/indices so the
    completion obligation itself is expressible at a function interface.
    Direct write facts are included to recover externally visible writes hidden
    behind stable local pointer aliases; ordinary local scalar writes are
    discarded.  A direct local-index fact is not duplicated when Stage B has
    already supplied an interface-visible abstract family of the same lvalue
    shape (e.g. ``a[i]`` vs ``a[0..n-1]``).
    """
    summary_values = unique_preserve(
        str(x)
        for seq in (
            summary.get("abstract_effect_write_expressions", []) or [],
            summary.get("transitive_write_expressions", []) or [],
            summary.get("effect_write_expressions", []) or [],
        )
        for x in seq
        if str(x)
    )
    fact_values = unique_preserve(
        str(fact.get("target", ""))
        for fact in inputs.facts_by_function.get(function_id, [])
        if str(fact.get("fact_type", "")) == "WRITE"
        and bool(fact.get("eligible_for_certification", True))
        and str(fact.get("target", ""))
    )

    body = inputs.types.clone_for_function(function_id)
    interface = inputs.types.clone_for_function(function_id, include_locals=False)
    aliases = _local_pointer_aliases(inputs, function_id)
    locals_ = set(inputs.types.function_local_symbols.get(function_id, {})) | {str(x) for x in (inputs.function_summaries.get(function_id, {}).get("local_symbols", []) or []) if str(x)}
    allowed = interface.allowed_interface_symbols()
    result: List[str] = []

    def consider(raw: str, *, direct_fact: bool) -> None:
        raw_value = str(raw or "").strip()
        raw_root = _root(raw_value)
        # A write to the local pointer variable itself (``m = m_ptr``) is not a
        # caller-visible write merely because ``m`` is a stable alias.  Alias
        # rebasing is only used for dereference/index/field writes through the
        # local pointer.
        if raw_root in locals_ and _compact(raw_value) == _compact(raw_root):
            return
        value = _apply_root_alias(raw_value, aliases)
        root = _root(value)
        if root in locals_ and root not in aliases:
            return
        value = _normalize_local_index_family(
            value, body_context=body, interface_context=interface
        )
        try:
            parsed = parse_expression(value, body)
            symbols = set(free_symbols(parsed))
        except Exception:
            symbols = set()

        unresolved_locals = symbols - allowed
        if direct_fact and unresolved_locals:
            shape = _family_shape(value)
            if any(_family_shape(existing) == shape for existing in result):
                return

        # Preserve a residual descriptive family if it is rooted at an
        # interface object but still depends on local state; the LLM/Stage E may
        # generalize it.  Never manufacture a legal-looking relation here.
        if root and root in allowed:
            result.append(value)
        elif symbols and symbols <= allowed:
            result.append(value)

    for raw in summary_values:
        consider(raw, direct_fact=False)
    for raw in fact_values:
        consider(raw, direct_fact=True)
    return unique_preserve(result)


def _pointer_accesses(function: Mapping[str, Any], summary: Mapping[str, Any]) -> List[Tuple[str, str]]:
    """Return (parameter, access_mode) for pointer parameters actually touched."""
    reads = list(
        summary.get("abstract_effect_read_expressions", [])
        or summary.get("effect_read_expressions", [])
        or summary.get("read_expressions", [])
        or []
    )
    writes = list(
        summary.get("abstract_effect_write_expressions", [])
        or summary.get("effect_write_expressions", [])
        or []
    )
    read_roots = {_root(x) for x in reads}
    write_roots = {_root(x) for x in writes}
    result: List[Tuple[str, str]] = []
    for parameter in function.get("parameters", []) or []:
        name = str(parameter.get("name", ""))
        if not name or int(parameter.get("pointer_depth", 0) or 0) <= 0:
            continue
        if name in write_roots:
            result.append((name, "WRITE"))
        elif name in read_roots:
            result.append((name, "READ"))
    return result


def _annotation_text(annotation: Mapping[str, Any]) -> str:
    return str(
        annotation.get("normalized_text")
        or annotation.get("text")
        or annotation.get("content")
        or ""
    ).strip()


def _annotation_slot(annotation: Mapping[str, Any]) -> str:
    kind = str(
        annotation.get("annotation_kind")
        or annotation.get("clause_type")
        or annotation.get("fact_type")
        or ""
    ).upper().replace(" ", "_")
    aliases = {
        "REQUIRES": "REQUIRES",
        "ASSIGNS": "ASSIGNS",
        "ENSURES": "ENSURES",
        "LOOP_INVARIANT": "LOOP_INVARIANT",
        "LOOP_ASSIGNS": "LOOP_ASSIGNS",
        "LOOP_VARIANT": "LOOP_VARIANT",
        "INVARIANT": "LOOP_INVARIANT",
        "VARIANT": "LOOP_VARIANT",
    }
    if kind in aliases:
        return aliases[kind]
    text = _annotation_text(annotation).lower()
    if text.startswith("requires "):
        return "REQUIRES"
    if text.startswith("assigns "):
        return "ASSIGNS"
    if text.startswith("ensures "):
        return "ENSURES"
    if text.startswith("loop invariant "):
        return "LOOP_INVARIANT"
    if text.startswith("loop assigns "):
        return "LOOP_ASSIGNS"
    if text.startswith("loop variant "):
        return "LOOP_VARIANT"
    return ""


def _resolve_loop_function_id(inputs: StageDInputs, loop: Mapping[str, Any]) -> str:
    direct = str(loop.get("function_id", ""))
    if direct in inputs.functions:
        return direct
    name = str(loop.get("function", ""))
    by_name = [fid for fid, fn in inputs.functions.items() if _function_name(fn) == name] if name else []
    if len(by_name) == 1:
        return by_name[0]
    line = int(loop.get("original_line", 0) or 0)
    containing: List[Tuple[int, str]] = []
    if line:
        for fid, fn in inputs.functions.items():
            start = int(fn.get("original_line", 0) or 0)
            end = int(fn.get("original_end_line", 0) or fn.get("end_line", 0) or 0)
            if start and end >= start and start <= line <= end:
                containing.append((end - start, fid))
    containing.sort()
    if containing and (len(containing) == 1 or containing[0][0] < containing[1][0]):
        return containing[0][1]
    return ""


def _annotation_function_id(inputs: StageDInputs, annotation: Mapping[str, Any]) -> str:
    direct = str(annotation.get("function_id", ""))
    if direct in inputs.functions:
        return direct
    name = str(annotation.get("function", ""))
    matches = [fid for fid, fn in inputs.functions.items() if _function_name(fn) == name] if name else []
    return matches[0] if len(matches) == 1 else ""


def _annotation_loop_id(inputs: StageDInputs, annotation: Mapping[str, Any], function_id: str) -> str:
    for key in ("loop_id", "target_entity_id", "host_entity_id"):
        value = str(annotation.get(key, ""))
        if value in inputs.loops:
            return value
    line = int(annotation.get("original_line", 0) or annotation.get("line", 0) or 0)
    if not line:
        return ""
    candidates: List[Tuple[int, str]] = []
    for loop_id, loop in inputs.loops.items():
        if function_id and _resolve_loop_function_id(inputs, loop) != function_id:
            continue
        start = int(loop.get("original_line", 0) or 0)
        end = int(loop.get("original_end_line", 0) or loop.get("end_line", 0) or 0)
        # A loop contract normally appears immediately before the loop, so a
        # one-line predecessor is accepted only when unique.
        if start and end >= start and (start - 2) <= line <= end:
            candidates.append((abs(start - line), loop_id))
    candidates.sort()
    return candidates[0][1] if candidates and (len(candidates) == 1 or candidates[0][0] < candidates[1][0]) else ""


def _preexisting_annotations(inputs: StageDInputs) -> List[Dict[str, Any]]:
    result: List[Dict[str, Any]] = []
    for annotation_id, annotation in inputs.annotations.items():
        slot = _annotation_slot(annotation)
        if not slot:
            continue
        function_id = _annotation_function_id(inputs, annotation)
        entity_id = function_id
        if slot in _LOOP_SLOTS:
            entity_id = _annotation_loop_id(inputs, annotation, function_id)
            if not entity_id:
                continue
        result.append({
            "annotation_id": annotation_id,
            "slot": slot,
            "function_id": function_id,
            "entity_id": entity_id,
            "text": _annotation_text(annotation),
        })
    return result


def _subject_root(subject: str) -> str:
    return _root(subject)


def _canonical_subject_path(subject: str) -> str:
    value = _compact(subject)
    while len(value) >= 2 and value.startswith("(") and value.endswith(")"):
        depth = 0
        encloses = True
        for index, ch in enumerate(value):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            if depth == 0 and index != len(value) - 1:
                encloses = False
                break
        if not encloses or depth != 0:
            break
        value = value[1:-1]
    return value


def _annotation_covers_requirement(annotation: Mapping[str, Any], *, slot: str, role: str, subject: str) -> bool:
    if annotation.get("slot") != slot:
        return False
    text = str(annotation.get("text", ""))
    compact = _compact(text)
    subject_compact = _compact(subject)
    root = _subject_root(subject)
    if role == "POINTER_MEMORY_SAFETY":
        # A mere nullness/bounds mention does not discharge the ACSL memory
        # safety envelope.  Require an explicit validity predicate tied to the
        # pointer subject; this keeps pre-existing-contract reuse fail-closed.
        mentions_subject = bool(root or subject) and (
            subject_compact in compact or re.search(rf"\b{re.escape(subject)}\b", text)
        )
        return mentions_subject and ("\\valid(" in text or "\\valid_read(" in text)
    if role in {"FUNCTION_FRAME", "LOOP_FRAME", "LOOP_TERMINATION"}:
        return True
    if role == "RETURN_RELATION":
        return "\\result" in text
    if role == "WRITE_RELATION":
        # Root-only matching (``obj``) incorrectly lets a clause about
        # ``obj->x`` close the independent ``obj->y`` completion slot.  Require
        # the exact public lvalue path to occur in the source contract.
        has_relation = any(token in text for token in ("==", "!=", "<=", ">=", "<", ">", "==>", "\\forall", "\\exists", "\\old"))
        subject_path = _canonical_subject_path(subject)
        return bool(subject_path) and has_relation and subject_path in compact
    if role == "LOOP_CONTROL_INVARIANT":
        return bool(subject) and re.search(rf"\b{re.escape(subject)}\b", text) is not None
    if role == "LOOP_WRITE_INVARIANT":
        # Do not treat an arbitrary invariant mentioning the same array as a
        # semantic summary.  Require both the updated root and a quantified or
        # explicit indexed relation marker.
        return bool(root) and re.search(rf"\b{re.escape(root)}\b", text) is not None and ("\\forall" in text or "[" in text)
    return False


def _preexisting_for(
    annotations: Sequence[Mapping[str, Any]], *, function_id: str, entity_id: str,
    slot: str, role: str, subject: str,
) -> List[str]:
    return unique_preserve(
        str(a.get("annotation_id", ""))
        for a in annotations
        if str(a.get("function_id", "")) == function_id
        and str(a.get("entity_id", "")) == entity_id
        and _annotation_covers_requirement(a, slot=slot, role=role, subject=subject)
        and str(a.get("annotation_id", ""))
    )


def _source_excerpt(inputs: StageDInputs, function: Mapping[str, Any]) -> str:
    lines = inputs.source_text.splitlines()
    start = int(function.get("original_line", 0) or 0)
    end = int(function.get("original_end_line", 0) or function.get("end_line", 0) or 0)
    if start < 1 or end < start or start > len(lines):
        return ""
    text = "\n".join(lines[start - 1:min(end, len(lines))])
    return text if len(text) <= MAX_COMPLETION_SOURCE_CHARS else text[:MAX_COMPLETION_SOURCE_CHARS] + "\n/* Stage D source excerpt truncated */"


def _fact_transition(fact: Mapping[str, Any]) -> Dict[str, Any]:
    controls = list(fact.get("control_context", []) or [])
    paths = [
        str(x.get("predicate", ""))
        for x in controls
        if str(x.get("predicate", "")) not in _TRUE_TEXT
    ]
    fact_id = str(fact.get("entity_id", ""))
    raw = fact.get("raw", {}) if isinstance(fact.get("raw", {}), Mapping) else {}
    order = int(raw.get("function_local_token_index", raw.get("token_index", 0)) or 0)
    return {
        "transition_id": f"completion:{fact_id}",
        "relation_id": fact_id,
        "source_relation_id": fact_id,
        "origin": "DIRECT_BODY_FACT",
        "fact_type": str(fact.get("fact_type", "")),
        "target": str(fact.get("target", "")),
        "value": str(fact.get("value") or fact.get("expression") or ""),
        "operator": str(fact.get("operator", "") or ""),
        "expression": str(fact.get("expression") or fact.get("value") or ""),
        "path_predicates": paths,
        "control_context": controls,
        "source_order": order,
        "original_line": int(fact.get("original_line", 0) or 0),
        "confidence": str(fact.get("confidence", "")),
        "eligible_for_certification": bool(fact.get("eligible_for_certification", True)),
        "provenance_ids": [fact_id] if fact_id else [],
    }


def _function_transitions(inputs: StageDInputs, function_id: str) -> Tuple[List[Dict[str, Any]], bool]:
    facts = [
        fact for fact in inputs.facts_by_function.get(function_id, [])
        if str(fact.get("fact_type", "")) in {"WRITE", "RETURN"}
        and bool(fact.get("eligible_for_certification", True))
        and str(fact.get("confidence", "HIGH")) in {"EXACT", "HIGH", "MEDIUM"}
    ]
    truncated = len(facts) > MAX_COMPLETION_FACTS_PER_FUNCTION
    return [_fact_transition(x) for x in facts[:MAX_COMPLETION_FACTS_PER_FUNCTION]], truncated


def _loop_update_subjects(loop: Mapping[str, Any]) -> List[str]:
    induction = str(loop.get("induction_variable", ""))
    if not induction:
        dims = list(loop.get("progress_dimensions", []) or [])
        induction = str(dims[0].get("variable", "")) if dims else ""
    result: List[str] = []
    for raw in loop.get("raw", {}).get("body_update_expressions", []) or []:
        text = str(raw).strip().rstrip(";")
        # top-level assignment only; the actual synthesis module performs a
        # second, stricter safety check before emitting a quantified relation.
        match = re.match(r"(.+?)(?<![=!<>])=(?!=)(.+)$", text)
        if not match:
            continue
        lhs = match.group(1).strip().rstrip("+-*/% ")
        root = _root(lhs)
        if not root:
            continue
        # Locals and the induction counter are control state, not an externally
        # useful write summary.  Require an indexed/field/dereference lvalue.
        if lhs == induction or not any(token in lhs for token in ("[", "->", ".", "*")):
            continue
        if induction and re.search(rf"\b{re.escape(induction)}\b", lhs) is None:
            continue
        result.append(lhs)
    return unique_preserve(result)


def _slot(
    *, function_id: str, entity_id: str, entity_kind: str, slot: str,
    role: str, subject: str, required: bool, reason: str,
    preexisting: Sequence[str], metadata: Mapping[str, Any] | None = None,
) -> Dict[str, Any]:
    slot_id = stable_hash(function_id, entity_id, slot, role, _compact(subject), prefix="cslot:")
    if preexisting:
        state = "PREEXISTING_SOURCE_CONTRACT"
    elif required:
        state = "REQUIRED_GENERATION"
    else:
        state = "NOT_REQUIRED_BY_EXTRACTED_SEMANTICS"
    return {
        "completion_slot_id": slot_id,
        "target_function_id": function_id,
        "target_entity_id": entity_id,
        "target_entity_kind": entity_kind,
        "interface_slot": slot,
        "completion_role": role,
        "subject": subject,
        "required": bool(required),
        "planning_state": state,
        "planning_reason": reason,
        "preexisting_annotation_ids": list(preexisting),
        "metadata": dict(metadata or {}),
    }


def plan_completion(inputs: StageDInputs) -> Dict[str, Any]:
    annotations = _preexisting_annotations(inputs)
    slots: List[Dict[str, Any]] = []

    for function_id, function in sorted(inputs.functions.items()):
        summary = inputs.function_summaries.get(function_id, {})
        context = inputs.types.clone_for_function(function_id)

        # Entry memory-safety envelope: one independently accountable obligation
        # for each dereferenced pointer parameter.
        for parameter, access_mode in _pointer_accesses(function, summary):
            pre = _preexisting_for(
                annotations, function_id=function_id, entity_id=function_id,
                slot="REQUIRES", role="POINTER_MEMORY_SAFETY", subject=parameter,
            )
            slots.append(_slot(
                function_id=function_id, entity_id=function_id, entity_kind="FUNCTION",
                slot="REQUIRES", role="POINTER_MEMORY_SAFETY", subject=parameter,
                required=True,
                reason=f"Stage B recovered {access_mode.lower()} access through pointer parameter {parameter}",
                preexisting=pre, metadata={"access_mode": access_mode},
            ))

        pre = _preexisting_for(
            annotations, function_id=function_id, entity_id=function_id,
            slot="ASSIGNS", role="FUNCTION_FRAME", subject="function-frame",
        )
        slots.append(_slot(
            function_id=function_id, entity_id=function_id, entity_kind="FUNCTION",
            slot="ASSIGNS", role="FUNCTION_FRAME", subject="function-frame", required=True,
            reason="every function receives an explicit closed-world frame candidate; pure functions use assigns \\nothing",
            preexisting=pre,
        ))

        if not context.return_type.is_void:
            pre = _preexisting_for(
                annotations, function_id=function_id, entity_id=function_id,
                slot="ENSURES", role="RETURN_RELATION", subject="\\result",
            )
            slots.append(_slot(
                function_id=function_id, entity_id=function_id, entity_kind="FUNCTION",
                slot="ENSURES", role="RETURN_RELATION", subject="\\result", required=True,
                reason="non-void function requires an observable return relation",
                preexisting=pre,
            ))

        for effect in _function_observable_effects(inputs, function_id, summary):
            pre = _preexisting_for(
                annotations, function_id=function_id, entity_id=function_id,
                slot="ENSURES", role="WRITE_RELATION", subject=effect,
            )
            slots.append(_slot(
                function_id=function_id, entity_id=function_id, entity_kind="FUNCTION",
                slot="ENSURES", role="WRITE_RELATION", subject=effect, required=True,
                reason="Stage B recovered an observable state-write family requiring post-state characterization",
                preexisting=pre,
            ))

    for loop_id, loop in sorted(inputs.loops.items()):
        function_id = _resolve_loop_function_id(inputs, loop)
        if not function_id:
            # Keep an explicit gap instead of manufacturing a cross-function
            # insertion target.  The validator will make this incompleteness
            # visible through the required completion slot.
            function_id = str(loop.get("function_id", ""))
        progress = list(loop.get("progress_dimensions", []) or [])
        induction = str(loop.get("induction_variable", ""))
        if not induction and progress:
            induction = str(progress[0].get("variable", ""))

        pre = _preexisting_for(
            annotations, function_id=function_id, entity_id=loop_id,
            slot="LOOP_INVARIANT", role="LOOP_CONTROL_INVARIANT", subject=induction,
        )
        slots.append(_slot(
            function_id=function_id, entity_id=loop_id, entity_kind="LOOP",
            slot="LOOP_INVARIANT", role="LOOP_CONTROL_INVARIANT", subject=induction,
            required=True,
            reason="every loop needs an inductive control/state envelope; Stage B loop structure anchors the obligation",
            preexisting=pre,
        ))

        for subject in _loop_update_subjects(loop):
            pre = _preexisting_for(
                annotations, function_id=function_id, entity_id=loop_id,
                slot="LOOP_INVARIANT", role="LOOP_WRITE_INVARIANT", subject=subject,
            )
            slots.append(_slot(
                function_id=function_id, entity_id=loop_id, entity_kind="LOOP",
                slot="LOOP_INVARIANT", role="LOOP_WRITE_INVARIANT", subject=subject,
                required=True,
                reason="loop body writes an induction-indexed memory family that benefits from an inductive prefix relation",
                preexisting=pre,
            ))

        pre = _preexisting_for(
            annotations, function_id=function_id, entity_id=loop_id,
            slot="LOOP_ASSIGNS", role="LOOP_FRAME", subject="loop-frame",
        )
        slots.append(_slot(
            function_id=function_id, entity_id=loop_id, entity_kind="LOOP",
            slot="LOOP_ASSIGNS", role="LOOP_FRAME", subject="loop-frame", required=True,
            reason="every loop receives an explicit frame so WP does not default to unrestricted loop effects",
            preexisting=pre,
        ))

        if progress:
            subject = str(progress[0].get("variable", "")) or induction
            pre = _preexisting_for(
                annotations, function_id=function_id, entity_id=loop_id,
                slot="LOOP_VARIANT", role="LOOP_TERMINATION", subject=subject,
            )
            slots.append(_slot(
                function_id=function_id, entity_id=loop_id, entity_kind="LOOP",
                slot="LOOP_VARIANT", role="LOOP_TERMINATION", subject=subject, required=True,
                reason="Stage B recovered a monotone progress dimension suitable for a structural termination measure",
                preexisting=pre,
            ))

    # Stable de-duplication protects against duplicate abstract effect families.
    by_id = {str(x["completion_slot_id"]): x for x in slots}
    slots = [by_id[k] for k in sorted(by_id)]
    required = [x for x in slots if x["required"] and not x["preexisting_annotation_ids"]]
    return {
        "policy": "CONTRACT_SLOT_COVERAGE_FROM_STAGE_B_V2",
        "completeness_semantics": "EVIDENCE_RELATIVE_FINE_GRAINED_CONTRACT_ENVELOPE",
        "slots": slots,
        "num_slots": len(slots),
        "num_required_generation_slots": len(required),
        "num_preexisting_slots": sum(1 for x in slots if x["preexisting_annotation_ids"]),
        "num_not_required_slots": sum(1 for x in slots if not x["required"]),
        "role_counts": {
            role: sum(1 for x in slots if x.get("completion_role") == role)
            for role in sorted({str(x.get("completion_role", "")) for x in slots})
        },
    }


def build_unified_target_packs(
    inputs: StageDInputs,
    completion_plan: Mapping[str, Any],
    *, semantic_completion: bool = True,
) -> List[Dict[str, Any]]:
    base = build_target_packs(inputs)
    by_key: Dict[Tuple[str, str, str], Dict[str, Any]] = {}
    for pack in base:
        key = (
            str(pack.get("target_function_id", "")),
            str(pack.get("interface_slot", "")),
            str(pack.get("target_entity_id", "")),
        )
        item = dict(pack)
        item["generation_channels"] = ["PROOF_DEMAND"]
        item["completion_slot_ids"] = []
        item["completion_requirements"] = []
        item["source_excerpt"] = _source_excerpt(inputs, item.get("function", {}))
        by_key[key] = item

    if not semantic_completion:
        return sorted(by_key.values(), key=lambda x: str(x.get("target_pack_id", "")))

    for requirement in completion_plan.get("slots", []) or []:
        if not requirement.get("required", False) or requirement.get("preexisting_annotation_ids"):
            continue
        function_id = str(requirement.get("target_function_id", ""))
        interface_slot = str(requirement.get("interface_slot", ""))
        entity_id = str(requirement.get("target_entity_id", ""))
        key = (function_id, interface_slot, entity_id)
        function = inputs.functions.get(function_id, {})
        summary = inputs.function_summaries.get(function_id, {})
        transitions, truncated = _function_transitions(inputs, function_id)

        if key not in by_key:
            loop = inputs.loops.get(entity_id, {}) if interface_slot.startswith("LOOP_") else {}
            by_key[key] = {
                "target_pack_id": stable_hash(function_id, interface_slot, entity_id, "SEMANTIC_COMPLETION", prefix="tpack:"),
                "target_function_id": function_id,
                "target_function": _function_name(function),
                "target_entity_id": entity_id,
                "target_entity_kind": str(requirement.get("target_entity_kind", "FUNCTION")),
                "interface_slot": interface_slot,
                "function": dict(function),
                "function_summary": dict(summary),
                "loop": dict(loop),
                "demand_ids": [],
                "family_ids": [],
                "demand_semantics": [],
                "observations": [],
                "semantic_transitions": transitions if interface_slot in {"ENSURES", "ASSIGNS"} else [],
                "semantic_transitions_truncated": truncated if interface_slot in {"ENSURES", "ASSIGNS"} else False,
                "hard_constraint_ids": [],
                "analysis_grade": inputs.stage_c.get("summary", {}).get("analysis_grade", "UNKNOWN"),
                "generation_channels": ["SEMANTIC_COMPLETION"],
                "completion_slot_ids": [],
                "completion_requirements": [],
                "source_excerpt": _source_excerpt(inputs, function),
            }
        pack = by_key[key]
        pack["generation_channels"] = unique_preserve(list(pack.get("generation_channels", [])) + ["SEMANTIC_COMPLETION"])
        pack["completion_slot_ids"] = unique_preserve(list(pack.get("completion_slot_ids", [])) + [str(requirement.get("completion_slot_id", ""))])
        pack["completion_requirements"] = list(pack.get("completion_requirements", [])) + [dict(requirement)]

        # Demand packs may contain only the Stage-C dependency slice.  ENSURES
        # completion needs the full bounded Stage-B return/write trace as well.
        if interface_slot in {"ENSURES", "ASSIGNS"}:
            merged = {
                str(x.get("transition_id", "")): dict(x)
                for x in pack.get("semantic_transitions", []) or []
                if str(x.get("transition_id", ""))
            }
            for transition in transitions:
                tid = str(transition.get("transition_id", ""))
                if tid:
                    merged.setdefault(tid, transition)
            pack["semantic_transitions"] = sorted(
                merged.values(),
                key=lambda x: (
                    int(x.get("source_order", 0) or 0),
                    int(x.get("original_line", 0) or 0),
                    str(x.get("transition_id", "")),
                ),
            )
            pack["semantic_transitions_truncated"] = bool(pack.get("semantic_transitions_truncated", False) or truncated)

    for pack in by_key.values():
        pack["completion_slot_ids"] = unique_preserve(x for x in pack.get("completion_slot_ids", []) if x)
        pack["completion_requirements"] = sorted(
            pack.get("completion_requirements", []) or [],
            key=lambda x: str(x.get("completion_slot_id", "")),
        )
    return sorted(by_key.values(), key=lambda x: str(x.get("target_pack_id", "")))

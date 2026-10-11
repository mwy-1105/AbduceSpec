"""Residual atom/demand-facet abduction for AbduceSpec StageE.12.14.

Stage D remains responsible for broad interface synthesis.  Stage E invokes this
abducer only for uncovered boundary semantic atoms and residual Stage-C
observation facets.  Instance observations are never treated as universal truth:
they only identify caller-visible facets that the model may generalize when the
function source and semantic transitions justify it. Every admitted ENSURES is
subsequently subjected to Stage-A/WP certification.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Set, Tuple

from stage_e_reformulation import expand_candidate_consequences
from stage_e_semantic_equivalence import baseline_dominates_candidate, baseline_theory_dominates_candidate, semantic_key
from stage_e_source_recovery import candidate_type_safety
from stage_e_utils import as_list, as_mapping, sorted_unique

COMPONENT_REVISION = "StageE.12.14"
ABDUCTION_POLICY_VERSION = "ROBUST_OBSERVABLE_ENVELOPE_NORMALIZED_SEMANTIC_FAMILY_ABDUCTION_V9"
DEFAULT_API_FUNCTION = "api:gpt_request_wrapper"


def _sid(prefix: str, *parts: Any) -> str:
    blob = "\x1f".join(str(x) for x in parts)
    return f"{prefix}:{hashlib.sha256(blob.encode('utf-8', errors='replace')).hexdigest()[:20]}"


def _compact(text: Any) -> str:
    return re.sub(r"\s+", "", str(text or ""))


def _strip_fence(text: str) -> str:
    s = str(text or "").strip()
    if s.startswith("```"):
        lines = s.splitlines()
        if lines and lines[0].startswith("```"): lines = lines[1:]
        if lines and lines[-1].strip() == "```": lines = lines[:-1]
        s = "\n".join(lines).strip()
    return s


def _balanced_json(text: str) -> str:
    """Return the first balanced JSON object *or array* from model text.

    Models occasionally wrap valid JSON in prose/fences or return the requested
    candidate list as a top-level array.  Parsing robustness is not a trust
    relaxation: recovered hypotheses still pass ACSL/type filters and WP.
    """
    s = _strip_fence(text)
    starts = [(i, ch) for i, ch in enumerate(s) if ch in "{["]
    for start, opener in starts:
        closer = "}" if opener == "{" else "]"
        depth = 0; quote = False; esc = False
        for i in range(start, len(s)):
            ch = s[i]
            if quote:
                if esc: esc = False
                elif ch == "\\": esc = True
                elif ch == '"': quote = False
                continue
            if ch == '"':
                quote = True; continue
            if ch == opener: depth += 1
            elif ch == closer:
                depth -= 1
                if depth == 0:
                    return s[start:i+1]
    return ""


def _json_payload_from_model(text: str) -> Tuple[Any, str]:
    """Parse common structured model response shapes without semantic guessing."""
    stripped = _strip_fence(text)
    attempts: List[str] = []
    if stripped:
        attempts.append(stripped)
    # Prefer fenced JSON blocks even when prose surrounds them.
    for match in re.finditer(r"```(?:json)?\s*(.*?)```", str(text or ""), re.I | re.S):
        block = match.group(1).strip()
        if block:
            attempts.append(block)
    balanced = _balanced_json(text)
    if balanced:
        attempts.append(balanced)
    seen: Set[str] = set()
    last_error = ""
    for raw in attempts:
        if raw in seen: continue
        seen.add(raw)
        try:
            return json.loads(raw), ""
        except Exception as exc:
            last_error = f"MODEL_JSON_PARSE: {exc}"
    return None, last_error or "MODEL_RESPONSE_NOT_JSON"


def _plain_ensures_candidates(text: str) -> List[Mapping[str, Any]]:
    """Recover explicit ENSURES lines from otherwise unstructured model output.

    This fallback never invents coverage IDs or repairs arbitrary prose.  It only
    extracts syntactically explicit ``ensures ...;`` clauses; callers bind them
    to the already-selected residual opportunity and every clause still passes
    candidate_type_safety plus Frama-C/WP before admission.
    """
    s = str(text or "")
    out: List[Mapping[str, Any]] = []
    seen: Set[str] = set()
    for match in re.finditer(r"(?is)(?:^|[\n\r])\s*(ensures\s+[^;\n\r]+;)", s):
        clause = re.sub(r"\s+", " ", match.group(1)).strip()
        if clause and clause not in seen:
            seen.add(clause)
            out.append({"ensures": clause, "rationale": "Recovered explicit ENSURES from non-JSON model response."})
    return out


def _extract_content(result: Any) -> str:
    if isinstance(result, str): return result
    if isinstance(result, Mapping):
        for key in ("content", "text", "response", "output"):
            if isinstance(result.get(key), str): return str(result.get(key))
        choices = result.get("choices")
        if isinstance(choices, list) and choices:
            c0 = choices[0]
            if isinstance(c0, Mapping):
                msg = c0.get("message")
                if isinstance(msg, Mapping) and isinstance(msg.get("content"), str): return str(msg.get("content"))
                if isinstance(c0.get("text"), str): return str(c0.get("text"))
    return str(result or "")


def _invoke_project_api(messages: Sequence[Mapping[str, str]], *, api_function: str, timeout: int, project_root: str) -> Dict[str, Any]:
    worker = Path(__file__).with_name("stage_e_llm_worker.py")
    argv = [sys.executable, str(worker), "--callable", api_function, "--project-root", project_root]
    started = time.monotonic()
    try:
        proc = subprocess.run(
            argv,
            input=json.dumps({"messages": list(messages)}, ensure_ascii=False),
            text=True, capture_output=True, timeout=max(5, int(timeout)), check=False,
        )
    except Exception as exc:
        return {"ok": False, "error": f"{type(exc).__name__}: {exc}", "duration_seconds": time.monotonic()-started}
    elapsed = time.monotonic()-started
    if proc.returncode != 0:
        return {"ok": False, "error": f"worker exit={proc.returncode}", "stderr_tail": (proc.stderr or "")[-2000:], "duration_seconds": elapsed}
    try:
        env = json.loads(proc.stdout)
    except Exception as exc:
        return {"ok": False, "error": f"WORKER_PROTOCOL: {exc}", "stdout_tail": (proc.stdout or "")[-2000:], "duration_seconds": elapsed}
    if not isinstance(env, Mapping) or not bool(env.get("ok", False)):
        return {
            "ok": False,
            "error": str(as_mapping(env).get("failure_message", "project api failure")),
            "failure_code": str(as_mapping(env).get("failure_code", "")),
            "module_file": str(as_mapping(env).get("module_file", "")),
            "duration_seconds": elapsed,
        }
    return {
        "ok": True,
        "content": _extract_content(env.get("result")),
        "module_file": str(env.get("module_file", "")),
        "duration_seconds": elapsed,
    }


def _pack_by_function(stage_d: Mapping[str, Any]) -> Dict[str, Mapping[str, Any]]:
    out: Dict[str, Mapping[str, Any]] = {}
    for p in as_list(stage_d.get("target_packs")):
        if not isinstance(p, Mapping): continue
        fn = str(p.get("target_function", ""))
        slot = str(p.get("interface_slot", "")).upper().replace(" ", "_")
        if fn and (fn not in out or slot == "ENSURES"):
            out[fn] = p
    return out


def _selected_by_function(stage_d: Mapping[str, Any], baseline_ids: Sequence[str]) -> Dict[str, List[Mapping[str, Any]]]:
    ids = set(str(x) for x in baseline_ids if str(x))
    out: Dict[str, List[Mapping[str, Any]]] = {}
    for c in as_list(stage_d.get("candidates")):
        if not isinstance(c, Mapping) or str(c.get("candidate_id", "")) not in ids: continue
        out.setdefault(str(c.get("target_function", "")), []).append(c)
    return out


def _function_excerpt(source: str, function: str, fallback: str, max_chars: int = 9000) -> str:
    """Best-effort full function extraction without depending on a C parser.

    Falls back to Stage-D source_excerpt.  The extractor tracks braces while
    ignoring strings/comments, so it is substantially safer than a regex-only
    body grab and remains benchmark-independent.
    """
    if not function: return str(fallback or "")[:max_chars]
    pat = re.compile(r"\b" + re.escape(function) + r"\s*\(")
    for m in pat.finditer(source):
        # Skip calls: require a '{' before a ';' after the matching-ish header.
        pos = m.start(); brace = source.find("{", m.end())
        semi = source.find(";", m.end())
        if brace < 0 or (semi >= 0 and semi < brace): continue
        start = source.rfind("\n", 0, pos) + 1
        i = brace; depth = 0; state = "CODE"; esc = False
        while i < len(source):
            ch = source[i]; nxt = source[i+1] if i+1 < len(source) else ""
            if state == "LINE":
                if ch == "\n": state = "CODE"
            elif state == "BLOCK":
                if ch == "*" and nxt == "/": state = "CODE"; i += 1
            elif state in {"STR", "CHR"}:
                if esc: esc = False
                elif ch == "\\": esc = True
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
                        return source[start:i+1][:max_chars]
            i += 1
    return str(fallback or "")[:max_chars]


def _insertion(pack: Mapping[str, Any], source_path: str) -> Dict[str, Any]:
    fn = as_mapping(pack.get("function"))
    line = int(fn.get("original_line", fn.get("line", 0)) or 0)
    fid = str(pack.get("target_function_id", "") or fn.get("function_id", "") or fn.get("entity_id", ""))
    return {"source_path": source_path, "anchor_entity_id": fid, "function_original_line": line,
            "entity_original_line": line, "placement": "BEFORE_FUNCTION_DEFINITION"}



def _normalize_model_acsl(text: str) -> Tuple[str, str, List[str]]:
    """Normalize only JSON escape damage that has an unambiguous ACSL token.

    JSON accepts ``\\r``, ``\\t``, ``\\f`` and ``\\n`` as control escapes.  A
    model that forgets to double the slash in ``\\result``/``\\true``/etc. can
    therefore produce syntactically valid JSON whose decoded ACSL is corrupted.
    Repair only exact known ACSL spellings; arbitrary model syntax is never
    guessed or silently rewritten.
    """
    value = str(text or "")
    repairs: List[str] = []
    exact_repairs = (
        ("\result", r"\result", "JSON_CR_RESULT"),
        ("\true", r"\true", "JSON_TAB_TRUE"),
        ("\forall", r"\forall", "JSON_FF_FORALL"),
        ("\false", r"\false", "JSON_FF_FALSE"),
        ("\null", r"\null", "JSON_NL_NULL"),
        ("\nothing", r"\nothing", "JSON_NL_NOTHING"),
    )
    for damaged, repaired, tag in exact_repairs:
        if damaged in value:
            value = value.replace(damaged, repaired)
            repairs.append(tag)

    # Remaining C0 controls are never legal in a one-line ACSL clause.  Normal
    # JSON formatting whitespace is flattened only after the exact repairs.
    if re.search(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", value):
        return "", "UNREPAIRED_CONTROL_CHARACTER", repairs
    value = re.sub(r"[\t\r\n]+", " ", value).strip()
    value = re.sub(r"\s+", " ", value)
    # Normalize only unambiguous logical spellings. Raw C helper calls are
    # rejected by candidate_type_safety before Stage A/WP.
    value = re.sub(r"\\implies\b", "==>", value)
    value = re.sub(r"\\iff\b", "<==>", value)

    # Some model backends occasionally escape the ACSL clause keyword itself or
    # repeat it in an ``ensures`` field (``\\ensures P`` or
    # ``ensures \\ensures P``).  This is an unambiguous envelope-format error,
    # not a semantic rewrite, so normalize only the leading duplicated keyword.
    # Accept the singular ``\ensure`` only when it is unmistakably the leading
    # clause envelope.  Several model backends emit this typo even though the
    # body is otherwise valid ACSL.  We never rewrite an internal occurrence.
    if re.match(r"^\s*\\ensure(?:s)?\b", value, re.I):
        singular = bool(re.match(r"^\s*\\ensure\b", value, re.I))
        value = re.sub(r"^\s*\\ensure(?:s)?\b\s*", "ensures ", value, count=1, flags=re.I)
        repairs.append("BACKSLASH_ENSURE_KEYWORD" if singular else "BACKSLASH_ENSURES_KEYWORD")
    if re.match(r"^\s*ensures\s+(?:\\ensure(?:s)?|ensure(?:s)?)\b", value, re.I):
        plural = bool(re.match(r"^\s*ensures\s+(?:\\ensures|ensures)\b", value, re.I))
        value = re.sub(r"^\s*ensures\s+(?:\\ensure(?:s)?|ensure(?:s)?)\b\s*", "ensures ", value, count=1, flags=re.I)
        repairs.append("DUPLICATED_ENSURES_KEYWORD" if plural else "DUPLICATED_ENSURE_ENVELOPE")

    # Fail closed on characteristic remnants instead of trying broad typo repair.
    if re.search(r"\\ensure(?:s)?\b", value, re.I) or re.search(r"^\s*ensures\s+(?:\\ensure(?:s)?|ensure(?:s)?)\b", value, re.I):
        return "", "NESTED_ENSURES_KEYWORD", repairs
    if re.search(r"(?<![\\A-Za-z_])(?:esult|orall)\b", value):
        return "", "DAMAGED_ACSL_BUILTIN", repairs
    if not value.lower().startswith("ensures "):
        value = "ensures " + value.rstrip(";") + ";"
    elif not value.endswith(";"):
        value += ";"
    if not re.match(r"^ensures\s+.+;\s*$", value, re.I | re.S):
        return "", "INVALID_ENSURES_SHAPE", repairs
    return value, "", repairs

def _candidate(pack: Mapping[str, Any], source_path: str, rendered: str, *, atom_ids: Sequence[str], rationale: str, round_index: int) -> Dict[str, Any]:
    rendered, normalization_error, repairs = _normalize_model_acsl(rendered)
    if normalization_error:
        raise ValueError(normalization_error)
    fn = str(pack.get("target_function", "")); fid = str(pack.get("target_function_id", ""))
    cid = _sid("e11abd", fid, rendered, round_index)
    return {
        "candidate_id": cid,
        "target_pack_id": str(pack.get("target_pack_id", "")),
        "target_function_id": fid,
        "target_function": fn,
        "target_entity_id": str(pack.get("target_entity_id", "") or fid),
        "target_entity_kind": "FUNCTION",
        "clause_kind": "ENSURES",
        "rendered_acsl": rendered,
        "insertion": _insertion(pack, source_path),
        "status": "STATICALLY_ADMISSIBLE",
        "certification_state": "UNCERTIFIED",
        "generation_strategy": "PROOF_DEMAND_CONDITIONED_ABDUCTION",
        "generation_channels": ["RESIDUAL_ABDUCTION", "PROOF_DEMAND", "SOURCE_EVIDENCE"],
        "semantic_gap": {"atom_ids": sorted_unique(atom_ids), "completion_slot_ids": []},
        "source_recovery": {
            "policy_version": ABDUCTION_POLICY_VERSION,
            "strategy": "PROOF_DEMAND_CONDITIONED_ABDUCTION",
            "evidence_ids": sorted_unique(atom_ids),
            "priority": 84.0,
            "interface_observable": True,
        },
        "abduction": {"rationale": rationale, "round_index": round_index, "trust": "UNTRUSTED_UNTIL_WP", "normalization_repairs": repairs},
    }


def _parse_model_candidates(content: str) -> Tuple[List[Mapping[str, Any]], str]:
    payload, parse_error = _json_payload_from_model(content)
    if isinstance(payload, list):
        return [x for x in payload if isinstance(x, Mapping)], ""
    if isinstance(payload, Mapping):
        candidates = payload.get("candidates", [])
        if isinstance(candidates, list):
            return [x for x in candidates if isinstance(x, Mapping)], ""
        # Some backends return a single candidate object despite the requested
        # envelope.  Accept only if an explicit ACSL field exists.
        if any(k in payload for k in ("ensures", "rendered_acsl", "acsl")):
            return [payload], ""
        return [], "CANDIDATES_NOT_LIST"
    plain = _plain_ensures_candidates(content)
    if plain:
        return plain, "RECOVERED_EXPLICIT_ENSURES_FROM_NON_JSON"
    return [], parse_error or "MODEL_RESPONSE_NOT_JSON"


def _opportunities(semantic_gap: Mapping[str, Any], deterministic_recovery: Mapping[str, Any], max_functions: int, *, proof_diversified: bool = True) -> List[Tuple[str, List[Mapping[str, Any]]]]:
    # Candidate *availability* is not semantic closure.  E12.2 suppressed LLM
    # abduction whenever a deterministic/dormant-D candidate existed, even if
    # every such candidate later failed WP.  In diversified mode all real gap
    # atoms remain eligible; deterministic candidates are supplied to the model
    # as already-tried hypothesis shapes so it must propose complementary forms.
    recovered = set(str(x) for x in as_list(deterministic_recovery.get("recoverable_semantic_atom_ids")) if str(x))
    gap_ids = set(str(x) for x in as_list(semantic_gap.get("gap_atom_ids")) if str(x))
    if not gap_ids:
        return []
    by_fn: Dict[str, List[Mapping[str, Any]]] = {}
    for a in as_list(semantic_gap.get("atoms")):
        if not isinstance(a, Mapping):
            continue
        aid = str(a.get("atom_id", "")); fn = str(a.get("function", ""))
        if not aid or not fn or aid not in gap_ids:
            continue
        if (not proof_diversified) and aid in recovered:
            continue
        kind = str(a.get("atom_kind", "")).upper()
        if kind not in {"RETURN", "WRITE", "PATH_STABILITY", "RELATION", "BOUNDARY_RELATION"}:
            continue
        by_fn.setdefault(fn, []).append(a)
    ranked = sorted(
        by_fn.items(),
        key=lambda kv: (-sum(float(x.get("salience", 0.0) or 0.0) for x in kv[1]), -len(kv[1]), kv[0]),
    )
    return ranked[:max(0, int(max_functions))]


def _residual_demand_opportunities(
    stage_c: Mapping[str, Any],
    residual_map: Mapping[str, Any],
) -> Dict[str, List[Mapping[str, Any]]]:
    """Return residual Stage-C observations that require semantic generalization.

    Stage C deliberately marks caller observations as non-universal.  E12.2 does
    not copy those predicates into contracts.  It uses them only as *abduction
    targets* when the demand remains uncovered after Stage D, and the proposed
    generalization must still be justified by source evidence and independently WP
    certified.
    """
    residual_ids = {
        str(x) for x in as_list(residual_map.get("residual_stage_c_demand_ids")) if str(x)
    }
    if not residual_ids:
        return {}
    by_fn: Dict[str, List[Mapping[str, Any]]] = {}
    for raw in as_list(stage_c.get("demands")):
        if not isinstance(raw, Mapping):
            continue
        did = str(raw.get("demand_id", ""))
        if not did or did not in residual_ids:
            continue
        slot = str(raw.get("interface_slot", raw.get("goal_kind", raw.get("property_kind", "")))).upper().replace(" ", "_")
        if slot not in {"ENSURES", "POSTCONDITION", "POST_CONDITION"}:
            continue
        if raw.get("synthesis_eligible") is False or bool(raw.get("deferred_non_generation", False)):
            continue
        # Directly universal predicates already have a deterministic Stage-C lane.
        # The new channel is for observations/facets that require generalization.
        semantics = str(raw.get("demand_semantics", "")).upper()
        requires_generalization = bool(raw.get("requires_generalization", False))
        universal = bool(raw.get("candidate_usable_as_universal", False))
        if universal and not requires_generalization and semantics not in {"INSTANCE_OBSERVATION", "OBSERVATION"}:
            continue
        if raw.get("observation_context_complete") is False:
            continue
        fn = str(raw.get("target_function", raw.get("function", "")))
        if not fn:
            continue
        by_fn.setdefault(fn, []).append(raw)
    for items in by_fn.values():
        items.sort(key=lambda d: (str(d.get("demand_class", "")), str(d.get("demand_id", ""))))
    return by_fn


def _rank_combined_opportunities(
    atom_opportunities: Sequence[Tuple[str, List[Mapping[str, Any]]]],
    demand_opportunities: Mapping[str, Sequence[Mapping[str, Any]]],
    *,
    max_functions: int,
) -> List[Tuple[str, List[Mapping[str, Any]], List[Mapping[str, Any]]]]:
    atom_by_fn = {fn: list(items) for fn, items in atom_opportunities}
    functions = set(atom_by_fn) | set(demand_opportunities)
    ranked = []
    for fn in functions:
        atoms = atom_by_fn.get(fn, [])
        demands = list(demand_opportunities.get(fn, []))
        atom_score = sum(float(x.get("salience", 0.0) or 0.0) for x in atoms)
        # A residual proof demand is already a caller-visible need.  Give it a
        # stable schema-level priority without using benchmark/oracle knowledge.
        score = atom_score + 95.0 * len(demands)
        ranked.append((score, fn, atoms, demands))
    ranked.sort(key=lambda x: (-x[0], -(len(x[2]) + len(x[3])), x[1]))
    return [(fn, atoms, demands) for _, fn, atoms, demands in ranked[:max(0, int(max_functions))]]

def _messages(
    *,
    function: str,
    excerpt: str,
    pack: Mapping[str, Any],
    atoms: Sequence[Mapping[str, Any]],
    residual_demands: Sequence[Mapping[str, Any]],
    selected: Sequence[Mapping[str, Any]],
    existing_residual_hypotheses: Sequence[Mapping[str, Any]],
    stage_c: Mapping[str, Any],
    round_index: int,
    max_candidates: int,
) -> List[Dict[str, str]]:
    atom_payload = [{
        "atom_id": str(a.get("atom_id", "")), "kind": str(a.get("atom_kind", "")),
        "subject": str(a.get("subject", "")), "expression": str(a.get("expression", "")),
        "path_predicates": [str(x) for x in as_list(a.get("path_predicates")) if str(x)],
        "evidence_ids": [str(x) for x in as_list(a.get("evidence_ids")) if str(x)],
        "residual_recovery_hint": str(a.get("residual_recovery_hint", "")),
        "requires_exit_path_guard": bool(a.get("requires_exit_path_guard", False)),
    } for a in atoms[:16]]
    selected_text = [str(c.get("rendered_acsl", "")) for c in selected if str(c.get("rendered_acsl", ""))][:24]
    existing_residual_text = [
        str(c.get("rendered_acsl", "")) for c in existing_residual_hypotheses
        if str(c.get("rendered_acsl", ""))
    ][:20]

    demand_payload = []
    for d in residual_demands[:12]:
        ctx = as_mapping(d.get("observation_context"))
        demand_payload.append({
            "demand_id": str(d.get("demand_id", "")),
            "demand_class": str(d.get("demand_class", "")),
            "demand_semantics": str(d.get("demand_semantics", "")),
            "observation_predicate": str(d.get("demand_predicate", d.get("predicate", ""))),
            "requires_generalization": bool(d.get("requires_generalization", False)),
            "candidate_usable_as_universal": bool(d.get("candidate_usable_as_universal", False)),
            "path_condition": [str(x) for x in as_list(ctx.get("expanded_path_condition")) if str(x)][:8],
            "formal_actual_map": dict(as_mapping(ctx.get("formal_actual_map"))),
            "semantic_transition_ids": [str(x) for x in as_list(ctx.get("semantic_transition_ids")) if str(x)][:12],
        })

    # Other Stage-C demands are supporting context, not automatic targets.
    supporting_demands = []
    residual_ids = {str(d.get("demand_id", "")) for d in residual_demands}
    for d in as_list(stage_c.get("demands")):
        if not isinstance(d, Mapping) or str(d.get("target_function", d.get("function", ""))) != function:
            continue
        if str(d.get("demand_id", "")) in residual_ids:
            continue
        supporting_demands.append({k: d.get(k) for k in ("demand_id", "demand_class", "demand_semantics", "demand_predicate", "predicate") if d.get(k) not in (None, "")})
        if len(supporting_demands) >= 8:
            break

    desired_facets = []
    kinds = {str(a.get("atom_kind", "")).upper() for a in atoms}
    if "RETURN" in kinds:
        desired_facets.append("RESULT_RELATION")
    write_subjects = sorted_unique(str(a.get("subject", "")) for a in atoms if str(a.get("atom_kind", "")).upper() in {"WRITE", "PATH_STABILITY"} and str(a.get("subject", "")))
    desired_facets.extend(f"STATE_RELATION:{x}" for x in write_subjects[:6])
    if any(as_list(a.get("path_predicates")) for a in atoms):
        desired_facets.append("PATH_RELATION")
    if residual_demands:
        desired_facets.append("OBSERVATION_GENERALIZATION")

    packet = {
        "target_function": function,
        "function_signature": str(as_mapping(pack.get("function")).get("declaration", "") or as_mapping(pack.get("function")).get("signature", "")),
        "source": excerpt,
        "selected_stage_d_contract": selected_text,
        "existing_deterministic_residual_hypotheses": existing_residual_text,
        "residual_boundary_atoms": atom_payload,
        "residual_stage_c_observation_facets": demand_payload,
        "supporting_stage_c_demands": supporting_demands,
        "desired_contract_facets": desired_facets,
        "round": round_index,
    }
    system = (
        "You are the residual-abduction component of a formal specification synthesizer for C/ACSL. "
        "Stage D has already performed broad contract synthesis. Your task is narrower: propose only NEW, boundary-observable ENSURES clauses "
        "that are semantic consequences of the given implementation/evidence and that cover listed residual atoms or explain residual Stage-C observation facets. "
        "IMPORTANT: Stage-C instance observations are examples at caller contexts, NOT universal contracts. Never copy/generalize an observation unless the function source and semantic transitions justify it for all executions under the existing Stage-D preconditions. "
        "Do not propose requires, assigns, loop annotations, assertions, source patches, benchmark-specific rules, or invented library semantics. "
        "Use only function-boundary-visible entities: parameters, globals, dereferences reachable from them, \\result, \\old, and quantified integer variables. "
        "Never call C functions from ACSL (for example size(), getArr(), isValid(), helper predicates, or the target function itself). Use ACSL built-ins such as \\abs only when justified, and use ==> / <==> rather than pseudo-keywords. "
        "Never mention automatic local variables. Prefer exact relational facets (result/state, pre/post state, path-conditioned, quantified array relations). "
        "If a WRITE atom is marked requires_exit_path_guard, the write is not executed on every return path: derive a boundary-visible guard from the source (for example a return-result branch or an equivalent parameter/prestate condition) and emit a guarded implication; never erase the path condition or assert the write unconditionally. "
        "When independent facts exist, emit separate atomic ENSURES rather than one large conjunction; avoid tautologies, type-range trivia, and remote weak consequences that merely follow from a stronger selected relation. "
        "The packet may contain existing deterministic residual hypotheses. Their existence does NOT mean the residual is solved; do not repeat them. Prefer a complementary exact relation, an equivalent proof-friendly shape, a branch-conditioned consequence, or an independently useful state/result correlation. "
        "Every clause will be independently checked by Frama-C/WP. Return JSON only."
    )
    emphasis = (
        "the strongest direct result/state transition justified by source evidence, with exact guards and explicit pre/post relations"
        if round_index == 1 else
        "an alternative exact or semantically equivalent caller-visible formulation of the same residual target; prefer path partitioning, direct equalities, quantified array relations, or state/result correlations over weaker corollaries"
    )
    user = (
        "Generate at most %d semantically distinct candidate postconditions. Round %d should emphasize %s.\n"
        "Return exactly {\"candidates\":[{\"ensures\":\"ensures ...;\",\"covers_atom_ids\":[...],\"covers_demand_ids\":[...],\"rationale\":\"...\"}]}.\n"
        "Claim only IDs from the packet. A candidate must claim at least one residual atom or residual demand. Do not repeat selected Stage-D clauses. Packet:\n%s"
        % (max_candidates, round_index, emphasis, json.dumps(packet, ensure_ascii=False))
    )
    return [{"role": "system", "content": system}, {"role": "user", "content": user}]

def run_residual_abduction(
    *,
    source_path: str,
    source_text: str,
    stage_b: Mapping[str, Any],
    stage_c: Mapping[str, Any],
    stage_d: Mapping[str, Any],
    baseline_candidate_ids: Sequence[str],
    semantic_gap: Mapping[str, Any],
    deterministic_recovery: Mapping[str, Any],
    residual_map: Mapping[str, Any] | None = None,
    demand_facet_enabled: bool = True,
    proof_diversified_abduction_enabled: bool = True,
    enabled: bool = True,
    api_function: str = DEFAULT_API_FUNCTION,
    timeout_seconds: int = 300,
    max_calls: int = 8,
    rounds_per_function: int = 2,
    max_candidates_per_call: int = 5,
    max_functions: int = 8,
    runtime_progress: bool = True,
) -> Dict[str, Any]:
    llm_progress = (lambda msg: print(f"[StageE.12.14][LLM][ResidualAbduction] {msg}", flush=True)) if runtime_progress else (lambda msg: None)
    if not enabled:
        return {"policy_version": ABDUCTION_POLICY_VERSION, "enabled": False, "calls": [], "candidates": [], "units": [], "summary": {"num_calls": 0, "num_candidates": 0, "proof_diversified_abduction_enabled": bool(proof_diversified_abduction_enabled), "llm_console_observability_enabled": bool(runtime_progress)}}
    atom_opps = _opportunities(
        semantic_gap, deterministic_recovery, max_functions=max_functions,
        proof_diversified=proof_diversified_abduction_enabled,
    )
    demand_opps = _residual_demand_opportunities(stage_c, residual_map or {}) if demand_facet_enabled else {}
    opportunities = _rank_combined_opportunities(atom_opps, demand_opps, max_functions=max_functions)
    if not opportunities:
        return {
            "policy_version": ABDUCTION_POLICY_VERSION, "enabled": True, "calls": [], "candidates": [], "units": [],
            "summary": {"num_calls": 0, "num_candidates": 0, "num_residual_demand_opportunities": 0, "proof_diversified_abduction_enabled": bool(proof_diversified_abduction_enabled), "skip_reason": "NO_ACTIONABLE_BOUNDARY_ATOMS_OR_DEMAND_FACETS"},
        }
    pack_index = _pack_by_function(stage_d)
    selected_index = _selected_by_function(stage_d, baseline_candidate_ids)
    selected_all = [c for cs in selected_index.values() for c in cs]
    deterministic_by_fn: Dict[str, List[Mapping[str, Any]]] = {}
    exit_guard_atoms: Set[str] = set()
    for d in as_list(deterministic_recovery.get("diagnostics")):
        if not isinstance(d, Mapping):
            continue
        if str(d.get("status", "")) == "EXIT_STATE_FILTERED" and str(d.get("reason", "")) == "WRITE_NOT_ON_ALL_EXIT_PATHS":
            aid = str(d.get("atom_id", ""))
            if aid:
                exit_guard_atoms.add(aid)
    for c in as_list(deterministic_recovery.get("candidates")):
        if isinstance(c, Mapping):
            fn0 = str(c.get("target_function", ""))
            if fn0:
                deterministic_by_fn.setdefault(fn0, []).append(c)
    calls: List[Dict[str, Any]] = []
    candidates: Dict[str, Dict[str, Any]] = {}
    units: List[Dict[str, Any]] = []
    diagnostics: List[Dict[str, Any]] = []
    project_root = str(Path(__file__).resolve().parent)
    call_count = 0
    demand_candidate_count = 0
    seen_semantic = set(semantic_key(c) for c in selected_all)
    for fn, atoms, residual_demands in opportunities:
        if call_count >= max_calls:
            break
        pack = pack_index.get(fn)
        if not pack:
            diagnostics.append({"function": fn, "status": "NO_TARGET_PACK"})
            continue
        excerpt = _function_excerpt(source_text, fn, str(pack.get("source_excerpt", "")))
        for round_index in range(1, max(1, int(rounds_per_function)) + 1):
            if call_count >= max_calls:
                break
            call_count += 1
            model_atoms = []
            for a in atoms:
                aa = dict(a)
                aid = str(aa.get("atom_id", ""))
                if aid in exit_guard_atoms:
                    aa["requires_exit_path_guard"] = True
                    aa["residual_recovery_hint"] = "WRITE_NOT_ON_ALL_EXIT_PATHS: infer an exact caller-visible success/path guard from source before lifting this write to ENSURES"
                model_atoms.append(aa)
            msg = _messages(
                function=fn, excerpt=excerpt, pack=pack, atoms=model_atoms, residual_demands=residual_demands,
                selected=selected_index.get(fn, []), existing_residual_hypotheses=deterministic_by_fn.get(fn, []),
                stage_c=stage_c, round_index=round_index,
                max_candidates=max_candidates_per_call,
            )
            llm_progress(f"fn={fn} round={round_index} request=START timeout={int(timeout_seconds)}s")
            result = _invoke_project_api(msg, api_function=api_function, timeout=timeout_seconds, project_root=project_root)
            record = {
                "index": call_count, "function": fn, "round": round_index, "ok": bool(result.get("ok")),
                "duration_seconds": float(result.get("duration_seconds", 0.0) or 0.0), "error": str(result.get("error", "")),
                "module_file": str(result.get("module_file", "")), "num_residual_atoms": len(atoms),
                "num_residual_demand_facets": len(residual_demands),
            }
            content = str(result.get("content", "") or "")
            raw, parse_error = _parse_model_candidates(content) if result.get("ok") else ([], "")
            response_nonempty = bool(content.strip())
            parse_status = "NOT_ATTEMPTED"
            if result.get("ok"):
                if not response_nonempty:
                    parse_status = "EMPTY_RESPONSE"
                elif parse_error and raw:
                    parse_status = "RECOVERED"
                elif parse_error:
                    parse_status = "ERROR"
                else:
                    parse_status = "OK"
            record["response_nonempty"] = response_nonempty
            record["response_chars"] = len(content)
            record["num_raw_candidates"] = len(raw); record["parse_error"] = parse_error
            record["parse_status"] = parse_status
            accepted_this = 0
            atom_ids_available = {str(a.get("atom_id", "")) for a in atoms if str(a.get("atom_id", ""))}
            demand_ids_available = {str(d.get("demand_id", "")) for d in residual_demands if str(d.get("demand_id", ""))}
            for item in raw[:max(0, int(max_candidates_per_call))]:
                rendered = str(item.get("ensures", item.get("rendered_acsl", "")) or "").strip()
                if not rendered:
                    continue
                claimed_atoms = [str(x) for x in as_list(item.get("covers_atom_ids")) if str(x) in atom_ids_available]
                claimed_demands = [str(x) for x in as_list(item.get("covers_demand_ids")) if str(x) in demand_ids_available]
                # Backward-compatible model outputs that omit IDs may inherit a
                # small local atom family, but demand observations are NEVER
                # implicitly claimed because they require explicit generalization.
                if not claimed_atoms and not claimed_demands and atoms:
                    claimed_atoms = [str(a.get("atom_id", "")) for a in atoms[:4] if str(a.get("atom_id", ""))]
                if not claimed_atoms and not claimed_demands:
                    diagnostics.append({"function": fn, "status": "MODEL_CANDIDATE_WITHOUT_RESIDUAL_CLAIM", "rendered_excerpt": rendered[:240]})
                    continue
                normalized, norm_error, repairs = _normalize_model_acsl(rendered)
                if norm_error:
                    diagnostics.append({"function": fn, "status": "MODEL_ACSL_FILTERED", "reason": norm_error, "rendered_excerpt": rendered[:240]})
                    continue
                c = _candidate(pack, source_path, normalized, atom_ids=claimed_atoms, rationale=str(item.get("rationale", "")), round_index=round_index)
                if isinstance(c.get("abduction"), dict):
                    c["abduction"]["residual_demand_ids"] = sorted_unique(claimed_demands)
                    c["abduction"]["demand_facet_abduction"] = bool(claimed_demands)
                    if repairs:
                        c["abduction"]["normalization_repairs"] = repairs
                c["generation_strategy"] = "RESIDUAL_DEMAND_FACET_ABDUCTION" if claimed_demands else "PROOF_DEMAND_CONDITIONED_ABDUCTION"
                if claimed_demands:
                    c["generation_channels"] = sorted_unique(as_list(c.get("generation_channels")) + ["RESIDUAL_DEMAND_FACET"])
                ok, why = candidate_type_safety(c, stage_d)
                if not ok:
                    diagnostics.append({"candidate_id": c["candidate_id"], "function": fn, "status": "TYPE_FILTERED", "reason": why})
                    continue
                dominated = False; domwhy = ""
                for d in selected_all:
                    dominated, domwhy = baseline_dominates_candidate(d, c)
                    if dominated:
                        break
                if not dominated:
                    dominated, domwhy = baseline_theory_dominates_candidate(selected_all, c)
                skey = semantic_key(c)
                if dominated or skey in seen_semantic:
                    diagnostics.append({"candidate_id": c["candidate_id"], "function": fn, "status": "BASELINE_SEMANTIC_NOOP", "reason": domwhy or "SEMANTIC_DUPLICATE"})
                    continue
                seen_semantic.add(skey); candidates[c["candidate_id"]] = c; accepted_this += 1
                if claimed_demands:
                    demand_candidate_count += 1
                units.append({
                    "unit_id": _sid("e124unit", c["candidate_id"]), "target_function": fn,
                    "target_function_id": str(c.get("target_function_id", "")), "target_pack_id": str(c.get("target_pack_id", "")),
                    "candidate_ids": [c["candidate_id"]], "semantic_gap_atom_ids": claimed_atoms,
                    "residual_completion_slot_ids": [], "residual_demand_ids": sorted_unique(claimed_demands),
                    "priority": 87.0 if claimed_demands else 84.0, "semantic_strength": 84.0 if claimed_demands else 82.0,
                    "source_channel": "RESIDUAL_DEMAND_FACET_ABDUCTION" if claimed_demands else "PROOF_DEMAND_CONDITIONED_ABDUCTION",
                })
                for child in expand_candidate_consequences(c, max_variants=6):
                    ok2, _ = candidate_type_safety(child, stage_d)
                    if not ok2:
                        continue
                    key2 = semantic_key(child)
                    if key2 in seen_semantic:
                        continue
                    seen_semantic.add(key2); candidates[str(child["candidate_id"])] = child
                    units.append({
                        "unit_id": _sid("e124unit", child["candidate_id"]), "target_function": fn,
                        "target_function_id": str(child.get("target_function_id", "")), "target_pack_id": str(child.get("target_pack_id", "")),
                        "candidate_ids": [str(child["candidate_id"])], "semantic_gap_atom_ids": claimed_atoms,
                        "residual_completion_slot_ids": [], "residual_demand_ids": sorted_unique(claimed_demands),
                        "priority": 91.0 if claimed_demands else 89.0, "semantic_strength": 90.0 if claimed_demands else 88.0,
                        "source_channel": "DEMAND_FACET_PROOF_SHAPE_REFORMULATION" if claimed_demands else "ABDUCTIVE_PROOF_SHAPE_REFORMULATION",
                    })
            record["num_admitted_candidates"] = accepted_this
            record["normal_data_returned"] = bool(result.get("ok") and response_nonempty and parse_status in {"OK", "RECOVERED"})
            transport = "OK" if result.get("ok") else "ERROR"
            response = "NONEMPTY" if response_nonempty else "EMPTY"
            err = str(result.get("error", "") or parse_error or "").replace("\n", " ").strip()
            if len(err) > 180:
                err = err[:177] + "..."
            suffix = f" error={err}" if err else ""
            llm_progress(
                f"fn={fn} round={round_index} transport={transport} response={response} "
                f"chars={len(content)} parse={parse_status} raw={len(raw)} admitted={accepted_this}{suffix}"
            )
            calls.append(record)
    return {
        "policy_version": ABDUCTION_POLICY_VERSION, "enabled": True, "calls": calls,
        "candidates": list(candidates.values()), "candidate_ids": list(candidates.keys()), "units": units,
        "diagnostics": diagnostics,
        "summary": {
            "num_calls": len(calls), "num_candidates": len(candidates), "num_units": len(units),
            "num_functions": len({str(u.get("target_function", "")) for u in units}),
            "num_failed_calls": sum(1 for c in calls if not c.get("ok")),
            "num_llm_transport_failures": sum(1 for c in calls if not c.get("ok")),
            "num_llm_nonempty_responses": sum(1 for c in calls if bool(c.get("response_nonempty"))),
            "num_llm_empty_responses": sum(1 for c in calls if c.get("ok") and not bool(c.get("response_nonempty"))),
            "num_llm_parse_failures": sum(1 for c in calls if str(c.get("parse_status", "")) == "ERROR"),
            "num_llm_parse_recoveries": sum(1 for c in calls if str(c.get("parse_status", "")) == "RECOVERED"),
            "num_llm_normal_data_responses": sum(1 for c in calls if bool(c.get("normal_data_returned"))),
            "llm_console_observability_enabled": bool(runtime_progress),
            "num_residual_demand_opportunities": sum(len(v) for v in demand_opps.values()),
            "num_demand_facet_candidates": demand_candidate_count,
            "demand_facet_enabled": bool(demand_facet_enabled),
            "proof_diversified_abduction_enabled": bool(proof_diversified_abduction_enabled),
            "num_proof_diversified_atom_opportunities": sum(len(items) for _, items in atom_opps),
            "num_exit_path_guard_abduction_atoms": len(exit_guard_atoms),
        },
        "oracle_used": False, "stage_d_preview_c_used": False,
    }

def _candidate_proof_cost(candidate: Mapping[str, Any]) -> float:
    """Cheap, syntax-only estimate used for scheduling, never for trust."""
    text = str(candidate.get("rendered_acsl", "") or "")
    compact = re.sub(r"\s+", "", text)
    cost = min(10.0, len(compact) / 180.0)
    cost += 3.0 * len(re.findall(r"\\(?:forall|exists)\b", text))
    cost += 1.5 * text.count("?")
    cost += 0.55 * len(re.findall(r"\\(?:old|at)\s*\(", text))
    cost += 0.20 * text.count("[") + 0.15 * text.count("->")
    cost += 0.20 * text.count("&&") + 0.20 * text.count("||")
    return round(min(cost, 18.0), 3)


def _schedule_units(
    units: Sequence[Mapping[str, Any]],
    candidates: Mapping[str, Mapping[str, Any]],
    *,
    max_units: int,
    max_units_per_function: int,
) -> List[Dict[str, Any]]:
    """Globally rank D/deterministic/abductive units with bounded function fairness.

    E11.0 appended abductive units *after* an already capped deterministic list,
    so a high-priority residual hypothesis could be starved by lower-priority
    legacy units.  E11.1 schedules the combined frontier before applying caps.
    The score is heuristic only; every selected unit still requires exact WP.
    """
    dedup: Dict[str, Dict[str, Any]] = {}
    for raw in units:
        if not isinstance(raw, Mapping):
            continue
        u = dict(raw)
        uid = str(u.get("unit_id", "")) or _sid("e111sched", u.get("target_function", ""), as_list(u.get("candidate_ids")))
        u["unit_id"] = uid
        # Keep the first stable occurrence when duplicated across channels.
        dedup.setdefault(uid, u)

    prepared: List[Dict[str, Any]] = []
    for u in dedup.values():
        ids = [str(x) for x in as_list(u.get("candidate_ids")) if str(x) in candidates]
        if not ids:
            continue
        costs = [_candidate_proof_cost(candidates[x]) for x in ids]
        proof_cost = max(costs) if costs else 0.0
        base = float(u.get("priority", 0.0) or 0.0)
        channel = str(u.get("source_channel", ""))
        # Abduction is a genuine residual channel; a small bonus breaks ties but
        # cannot outrank a substantially higher-priority deterministic claim.
        residual_bonus = 1.25 if "ABDUCT" in channel or "PROOF_DEMAND" in channel else 0.0
        score = base + residual_bonus - 0.55 * proof_cost
        u["candidate_ids"] = ids
        u["proof_cost_estimate"] = proof_cost
        u["scheduler_base_priority"] = base
        u["scheduler_score"] = round(score, 3)
        prepared.append(u)

    by_fn: Dict[str, List[Dict[str, Any]]] = {}
    for u in prepared:
        by_fn.setdefault(str(u.get("target_function", "")), []).append(u)
    for queue in by_fn.values():
        queue.sort(key=lambda x: (-float(x.get("scheduler_score", 0.0)), -float(x.get("semantic_strength", 0.0) or 0.0), str(x.get("unit_id", ""))))

    selected: List[Dict[str, Any]] = []
    counts: Dict[str, int] = {}
    cap = max(0, int(max_units))
    per_fn = max(1, int(max_units_per_function))
    while len(selected) < cap:
        active = [fn for fn, queue in by_fn.items() if queue and counts.get(fn, 0) < per_fn]
        if not active:
            break
        # E12.9 function-fair frontier rounds: every function with a residual
        # hypothesis gets its k-th opportunity before any function gets k+1.
        # Priority still selects the best head *within* the current round.  This
        # prevents a proof-hard function with many similar hypotheses from
        # starving unrelated boundary semantics under a global WP budget.
        min_used = min(counts.get(fn, 0) for fn in active)
        round_fns = [fn for fn in active if counts.get(fn, 0) == min_used]
        choices: List[Tuple[float, str, Dict[str, Any]]] = []
        for fn in round_fns:
            head = by_fn[fn][0]
            choices.append((float(head.get("scheduler_score", 0.0)), fn, head))
        choices.sort(key=lambda x: (-x[0], x[1], str(x[2].get("unit_id", ""))))
        _, fn, chosen = choices[0]
        by_fn[fn].pop(0)
        counts[fn] = counts.get(fn, 0) + 1
        chosen = dict(chosen)
        chosen["scheduler_rank"] = len(selected) + 1
        chosen["scheduler_function_ordinal"] = counts[fn]
        chosen["scheduler_fairness_round"] = min_used + 1
        selected.append(chosen)
    return selected


def _coverage_tokens(unit: Mapping[str, Any]) -> Set[str]:
    tokens = {"A:" + str(x) for x in as_list(unit.get("semantic_gap_atom_ids")) if str(x)}
    tokens.update("D:" + str(x) for x in as_list(unit.get("residual_demand_ids")) if str(x))
    tokens.update("R:" + str(x) for x in as_list(unit.get("semantic_refinement_atom_ids")) if str(x))
    tokens.update("C:" + str(x) for x in as_list(unit.get("residual_completion_slot_ids")) if str(x))
    return tokens


def _coalesced_probe_units(
    scheduled: Sequence[Mapping[str, Any]],
    candidates: Mapping[str, Mapping[str, Any]],
    *,
    enabled: bool,
    max_batch_size: int,
    max_probes: int,
) -> List[Dict[str, Any]]:
    """Build focused-WP batch probes while preserving every singleton fallback.

    Only independent same-function singleton ENSURES with disjoint residual
    ownership are batched.  A probe is attempted once in the focused intrinsic
    lane; failure never suppresses its singleton units.  Success certifies two
    independent facets with one Stage-A launch.
    """
    if not enabled or max_batch_size < 2 or max_probes <= 0:
        return []
    by_fn: Dict[str, List[Mapping[str, Any]]] = {}
    for u in scheduled:
        ids = [str(x) for x in as_list(u.get("candidate_ids")) if str(x) in candidates]
        if len(ids) != 1 or as_list(u.get("semantic_fragment_ids")):
            continue
        c = candidates[ids[0]]
        if str(c.get("clause_kind", "")).upper() != "ENSURES":
            continue
        if not _coverage_tokens(u):
            continue
        by_fn.setdefault(str(u.get("target_function", "")), []).append(u)
    probes: List[Dict[str, Any]] = []
    for fn in sorted(by_fn, key=lambda f: min(int(x.get("scheduler_rank", 10**9) or 10**9) for x in by_fn[f])):
        if len(probes) >= max_probes:
            break
        chosen: List[Mapping[str, Any]] = []
        owned: Set[str] = set()
        for u in sorted(by_fn[fn], key=lambda x: int(x.get("scheduler_rank", 10**9) or 10**9)):
            cov = _coverage_tokens(u)
            if cov & owned:
                continue
            cid = str(as_list(u.get("candidate_ids"))[0])
            c = candidates[cid]
            parent = str(c.get("parent_candidate_id", "") or as_mapping(c.get("reformulation")).get("parent_candidate_id", ""))
            chosen_ids = {str(as_list(x.get("candidate_ids"))[0]) for x in chosen}
            if parent and parent in chosen_ids:
                continue
            if any(str(candidates[str(as_list(x.get("candidate_ids"))[0])].get("parent_candidate_id", "")) == cid for x in chosen):
                continue
            chosen.append(u); owned.update(cov)
            if len(chosen) >= max_batch_size:
                break
        if len(chosen) < 2:
            continue
        ids = [str(as_list(x.get("candidate_ids"))[0]) for x in chosen]
        probes.append({
            "unit_id": _sid("e124batch", fn, *ids), "target_function": fn,
            "target_function_id": str(chosen[0].get("target_function_id", "")),
            "target_pack_id": str(chosen[0].get("target_pack_id", "")),
            "candidate_ids": ids,
            "semantic_gap_atom_ids": sorted_unique(str(x) for u in chosen for x in as_list(u.get("semantic_gap_atom_ids")) if str(x)),
            "semantic_refinement_atom_ids": sorted_unique(str(x) for u in chosen for x in as_list(u.get("semantic_refinement_atom_ids")) if str(x)),
            "residual_demand_ids": sorted_unique(str(x) for u in chosen for x in as_list(u.get("residual_demand_ids")) if str(x)),
            "residual_completion_slot_ids": sorted_unique(str(x) for u in chosen for x in as_list(u.get("residual_completion_slot_ids")) if str(x)),
            "priority": max(float(u.get("priority", 0.0) or 0.0) for u in chosen) + 2.0,
            "semantic_strength": max(float(u.get("semantic_strength", 0.0) or 0.0) for u in chosen),
            "source_channel": "COALESCED_CERTIFICATION_PROBE",
            "coalesced_probe": True,
            "coalesced_fallback_unit_ids": [str(u.get("unit_id", "")) for u in chosen],
            "scheduler_rank": min(int(u.get("scheduler_rank", 10**9) or 10**9) for u in chosen),
        })
    return probes


def merge_abduction_into_recovery(
    recovery: Mapping[str, Any],
    abduction: Mapping[str, Any],
    *,
    semantic_gap: Mapping[str, Any],
    max_units: int,
    max_units_per_function: int,
    coalesced_certification_enabled: bool = True,
    coalesced_max_batch_size: int = 2,
    coalesced_max_probes: int = 6,
) -> Dict[str, Any]:
    """Merge, globally schedule, then add bounded same-function proof probes."""
    out = dict(recovery)
    base_candidates = {
        str(c.get("candidate_id", "")): dict(c)
        for c in as_list(recovery.get("candidates"))
        if isinstance(c, Mapping) and str(c.get("candidate_id", ""))
    }
    for c in as_list(abduction.get("candidates")):
        if isinstance(c, Mapping) and str(c.get("candidate_id", "")):
            base_candidates[str(c.get("candidate_id"))] = dict(c)

    all_units = [dict(u) for u in as_list(recovery.get("units")) if isinstance(u, Mapping)]
    all_units.extend(dict(u) for u in as_list(abduction.get("units")) if isinstance(u, Mapping))
    singleton_units = _schedule_units(
        all_units, base_candidates, max_units=max_units, max_units_per_function=max_units_per_function,
    )
    probes = _coalesced_probe_units(
        singleton_units, base_candidates, enabled=coalesced_certification_enabled,
        max_batch_size=max(2, int(coalesced_max_batch_size)), max_probes=max(0, int(coalesced_max_probes)),
    )
    # Probes are opportunistic and do not consume the semantic-frontier cap.
    # Their singleton fallbacks remain in the scheduled list.
    units = probes + singleton_units
    cids = sorted_unique(str(cid) for u in units for cid in as_list(u.get("candidate_ids")) if str(cid) in base_candidates)

    gap_ids = {str(x) for x in as_list(semantic_gap.get("gap_atom_ids")) if str(x)}
    if not gap_ids:
        gap_ids = {str(a.get("atom_id", "")) for a in as_list(semantic_gap.get("atoms")) if isinstance(a, Mapping) and str(a.get("atom_id", ""))}
    recover_atoms = {str(x) for u in singleton_units for x in as_list(u.get("semantic_gap_atom_ids")) if str(x) in gap_ids}
    recover_completion = sorted_unique(str(x) for u in singleton_units for x in as_list(u.get("residual_completion_slot_ids")) if str(x))
    recover_demands = sorted_unique(str(x) for u in singleton_units for x in as_list(u.get("residual_demand_ids")) if str(x))

    summary = dict(as_mapping(recovery.get("summary")))
    denom = len(gap_ids)
    absum = as_mapping(abduction.get("summary"))
    summary.update({
        "num_units": len(units), "num_semantic_frontier_units": len(singleton_units), "num_candidates": len(cids),
        "num_abductive_candidates": len(as_list(abduction.get("candidates"))),
        "num_abductive_units": len(as_list(abduction.get("units"))),
        "num_llm_calls": int(absum.get("num_calls", 0) or 0),
        "num_residual_demand_opportunities": int(absum.get("num_residual_demand_opportunities", 0) or 0),
        "num_demand_facet_candidates": int(absum.get("num_demand_facet_candidates", 0) or 0),
        "proof_diversified_abduction_enabled": bool(absum.get("proof_diversified_abduction_enabled", False)),
        "num_proof_diversified_atom_opportunities": int(absum.get("num_proof_diversified_atom_opportunities", 0) or 0),
        "num_coalesced_certification_probes": len(probes),
        "coalesced_certification_enabled": bool(coalesced_certification_enabled),
        "num_recoverable_semantic_atoms": len(recover_atoms),
        "semantic_atom_recoverability_coverage": len(recover_atoms) / denom if denom else 1.0,
        "num_recoverable_completion_slots": len(recover_completion),
        "completion_recoverability_coverage": (len(recover_completion) / int(summary.get("num_residual_completion_slots", 0) or 0)) if int(summary.get("num_residual_completion_slots", 0) or 0) else 1.0,
        "num_recoverable_stage_c_demands": len(recover_demands),
        "demand_recoverability_coverage": (len(recover_demands) / int(summary.get("num_residual_stage_c_demands", 0) or 0)) if int(summary.get("num_residual_stage_c_demands", 0) or 0) else 1.0,
        "scheduler_policy": "GLOBAL_PROOF_COST_AWARE_FAIR_FRONTIER_WITH_COALESCED_PROBES_V2",
    })
    out.update({
        "units": units, "candidates": [base_candidates[x] for x in cids], "candidate_ids": cids,
        "recoverable_semantic_atom_ids": sorted(recover_atoms), "recoverable_completion_slot_ids": recover_completion,
        "recoverable_stage_c_demand_ids": recover_demands, "summary": summary,
        "abductive_synthesis": dict(abduction), "llm_used": bool(absum.get("num_calls", 0)),
        "coalesced_certification_probes": probes,
    })
    return out


"""Strict, optional LLM fallback for proof gaps and semantic completion.

Deterministic semantic lifting is always preferred. In hybrid mode an LLM is
called only when a Stage-C demand or a required Stage-D.3 completion slot
remains uncovered. The LLM sees a bounded function/loop packet, must return
strict JSON, and every clause is reparsed into Typed ACSL IR and remains
UNCERTIFIED.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time
from typing import Any, Dict, Iterable, List, Mapping, MutableMapping, Optional, Sequence, Tuple

from candidate_generators import CandidateStore
from interface_closure import normalize_declared_lvalue_target, syntactic_tautology
from stage_d_schema import CandidateStrength
from stage_d_settings import (
    DEFAULT_LLM_API_FUNCTION,
    DEFAULT_LLM_BACKEND,
    DEFAULT_LLM_CACHE_DIR,
    DEFAULT_LLM_MAX_REQUESTS,
    DEFAULT_LLM_MAX_CONSECUTIVE_BACKEND_FAILURES,
    DEFAULT_LLM_TIMEOUT_SECONDS,
    MAX_LLM_CLAUSES_PER_GROUP,
    MAX_LLM_GROUPS_PER_REQUEST,
    MAX_LLM_RESPONSE_BYTES,
)
from stage_d_utils import canonical_json, stable_hash, unique_preserve
from typed_acsl_ir import contains_node, free_symbols, parse_expression, render_expression

_ALLOWED_NODES = [
    "LITERAL", "SYMBOL", "RESULT", "OLD", "UNARY", "BINARY", "CONDITIONAL",
    "CAST", "FIELD", "INDEX", "RANGE", "POINTER_RANGE", "ACSL_PREDICATE",
    "QUANTIFIER",
]
_ALLOWED_CLAUSES = ["REQUIRES", "ENSURES", "ASSIGNS", "LOOP_INVARIANT", "LOOP_ASSIGNS", "LOOP_VARIANT"]
_SLOT_CLAUSES = {
    "ENSURES": {"REQUIRES", "ENSURES", "ASSIGNS"},
    "REQUIRES": {"REQUIRES"},
    "ASSIGNS": {"ASSIGNS"},
    "LOOP_INVARIANT": {"LOOP_INVARIANT"},
    "LOOP_ASSIGNS": {"LOOP_ASSIGNS"},
    "LOOP_VARIANT": {"LOOP_VARIANT"},
}

def _console(config: Mapping[str, Any], message: str) -> None:
    if bool(config.get("runtime_progress", True)):
        print(message, file=sys.stderr, flush=True)


def _request_label(request: Mapping[str, Any]) -> str:
    payload = request.get("payload", {})
    fn = str(payload.get("target_function", "") or "?")
    slot = str(payload.get("interface_slot", "") or "?")
    entity = str(payload.get("target_entity_kind", "") or "?")
    demands = len(payload.get("uncovered_demand_ids", []) or [])
    completion = len(payload.get("uncovered_completion_slot_ids", []) or [])
    return f"function={fn} entity={entity} slot={slot} demands={demands} completion={completion}"


def _stage_elapsed(config: Mapping[str, Any]) -> float:
    started = config.get("stage_started_perf")
    try:
        if started is not None:
            return max(0.0, time.perf_counter() - float(started))
    except (TypeError, ValueError):
        pass
    return 0.0


def _emit_dialogue_request(request: Mapping[str, Any], config: Mapping[str, Any], messages: Sequence[Mapping[str, str]]) -> None:
    if not bool(config.get("show_dialogue", False)):
        return
    index = int(config.get("request_index", 0) or 0)
    total = int(config.get("request_total", 0) or 0)
    _console(config, f"[Stage D][LLM {index}/{total}] ===== REQUEST DIALOGUE BEGIN =====")
    for message in messages:
        role = str(message.get("role", "unknown")).upper()
        _console(config, f"[Stage D][LLM {index}/{total}] --- {role} ---")
        _console(config, str(message.get("content", "")))
    _console(config, f"[Stage D][LLM {index}/{total}] ===== REQUEST DIALOGUE END =====")


def _emit_dialogue_response(content: str, config: Mapping[str, Any]) -> None:
    if not bool(config.get("show_dialogue", False)):
        return
    index = int(config.get("request_index", 0) or 0)
    total = int(config.get("request_total", 0) or 0)
    _console(config, f"[Stage D][LLM {index}/{total}] ===== RESPONSE DIALOGUE BEGIN =====")
    _console(config, str(content or ""))
    _console(config, f"[Stage D][LLM {index}/{total}] ===== RESPONSE DIALOGUE END =====")


def _run_process_with_heartbeat(
    argv: Sequence[str],
    *,
    input_text: str,
    timeout_seconds: float,
    config: Mapping[str, Any],
) -> Tuple[int, str, str, float]:
    """Run one synchronous backend call while periodically exposing liveness.

    This intentionally remains single-threaded from Stage D's perspective: the
    child process is the same isolation boundary as before, while the parent
    polls it only to print elapsed time. Candidate order and LLM request order
    therefore do not change.
    """
    started = time.perf_counter()
    interval = max(0.05, float(config.get("progress_interval_seconds", 5.0) or 5.0))
    deadline = started + max(0.05, float(timeout_seconds))
    proc = subprocess.Popen(
        list(argv),
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    first = True
    while True:
        remaining = deadline - time.perf_counter()
        if remaining <= 0:
            proc.kill()
            stdout, stderr = proc.communicate()
            elapsed = time.perf_counter() - started
            raise subprocess.TimeoutExpired(list(argv), timeout_seconds, output=stdout, stderr=stderr)
        try:
            if first:
                stdout, stderr = proc.communicate(input=input_text, timeout=min(interval, remaining))
                first = False
            else:
                stdout, stderr = proc.communicate(timeout=min(interval, remaining))
            return proc.returncode, stdout, stderr, time.perf_counter() - started
        except subprocess.TimeoutExpired:
            first = False
            index = int(config.get("request_index", 0) or 0)
            total = int(config.get("request_total", 0) or 0)
            elapsed = time.perf_counter() - started
            _console(
                config,
                f"[Stage D][LLM {index}/{total}] still waiting... "
                f"request_elapsed={elapsed:.1f}s stage_elapsed={_stage_elapsed(config):.1f}s",
            )



def build_fallback_requests(
    target_packs: Sequence[Mapping[str, Any]],
    covered_demand_ids: Iterable[str],
    covered_completion_slot_ids: Iterable[str] = (),
    *,
    generation_mode: str = "hybrid",
    semantics: Any = None,
    types: Any = None,
) -> List[Dict[str, Any]]:
    covered_demands = set(str(x) for x in covered_demand_ids)
    covered_completion = set(str(x) for x in covered_completion_slot_ids)
    requests: List[Dict[str, Any]] = []
    for pack in target_packs:
        demand_ids = [str(x) for x in pack.get("demand_ids", []) if str(x)]
        completion_ids = [str(x) for x in pack.get("completion_slot_ids", []) if str(x)]
        uncovered_demands = demand_ids if generation_mode == "llm" else [x for x in demand_ids if x not in covered_demands]
        uncovered_completion = completion_ids if generation_mode == "llm" else [x for x in completion_ids if x not in covered_completion]
        if not uncovered_demands and not uncovered_completion:
            continue
        observations = [x for x in pack.get("observations", []) if str(x.get("demand_id", "")) in set(uncovered_demands)]
        function_id = str(pack.get("target_function_id", ""))
        interface_symbols: List[str] = []
        forbidden_locals: List[str] = []
        if types is not None:
            try:
                public_context = types.clone_for_function(function_id, include_locals=False)
                full_context = types.clone_for_function(function_id)
                interface_symbols = sorted(public_context.allowed_interface_symbols())
                forbidden_locals = sorted(set(full_context.symbols) - set(interface_symbols))
            except Exception:
                interface_symbols = []
                forbidden_locals = []
        normalized_transitions = []
        for item in pack.get("semantic_transitions", []) or []:
            view = dict(item)
            if semantics is not None:
                for key in ("target", "value", "expression", "path_predicate"):
                    if isinstance(view.get(key), str) and view.get(key):
                        view[key] = semantics.normalize_expression(view[key])
                if isinstance(view.get("path_predicates"), list):
                    view["path_predicates"] = [semantics.normalize_expression(x) for x in view["path_predicates"]]
            normalized_transitions.append(view)
        payload = {
            "target_pack_id": str(pack.get("target_pack_id", "")),
            "target_function_id": str(pack.get("target_function_id", "")),
            "target_function": str(pack.get("target_function", "")),
            "target_entity_id": str(pack.get("target_entity_id", "")),
            "target_entity_kind": str(pack.get("target_entity_kind", "")),
            "interface_slot": str(pack.get("interface_slot", "")),
            "function_signature": str(pack.get("function", {}).get("signature", "")),
            "parameters": list(pack.get("function", {}).get("parameters", [])),
            "uncovered_demand_ids": uncovered_demands,
            "uncovered_completion_slot_ids": uncovered_completion,
            "completion_requirements": [
                dict(x) for x in pack.get("completion_requirements", [])
                if str(x.get("completion_slot_id", "")) in set(uncovered_completion)
            ],
            "family_ids": list(pack.get("family_ids", [])),
            "observations": observations,
            "semantic_transitions": normalized_transitions,
            "allowed_interface_symbols": interface_symbols,
            "forbidden_function_locals": forbidden_locals,
            "transparent_expression_macros": semantics.transparent_macro_names() if semantics is not None else [],
            "normalization_policy": "SOURCE_PROVEN_TRANSPARENT_MACROS_AND_ACSL_SPELLING_V2",
            "temporal_policy": {
                "function_postcondition_old_allowed": str(pack.get("interface_slot", "")) == "ENSURES",
                "loop_old_forbidden": str(pack.get("interface_slot", "")).startswith("LOOP_"),
                "acsl_builtin_spelling": "Use exactly one ACSL backslash after JSON decoding, e.g. \\result, \\old(x), \\true, \\false, \\null.",
            },
            "function_summary": dict(pack.get("function_summary", {})),
            "loop": dict(pack.get("loop", {})),
            "source_excerpt": str(pack.get("source_excerpt", "")),
            "hard_constraint_ids": list(pack.get("hard_constraint_ids", [])),
            "analysis_grade": str(pack.get("analysis_grade", "UNKNOWN")),
            "generation_channels": list(pack.get("generation_channels", [])),
        }
        allowed = sorted(_SLOT_CLAUSES.get(payload["interface_slot"], set(_ALLOWED_CLAUSES)))
        requests.append({
            "fallback_request_id": stable_hash(payload, prefix="llmreq:"),
            "request_kind": "STRICT_TYPED_ACSL_INTERFACE_CLOSURE_IR_V2",
            "status": "NOT_EXECUTED",
            "payload": payload,
            "output_contract": {
                "format": "JSON_ONLY",
                "max_candidate_groups": MAX_LLM_GROUPS_PER_REQUEST,
                "max_clauses_per_group": MAX_LLM_CLAUSES_PER_GROUP,
                "allowed_clause_kinds": allowed,
                "allowed_ir_nodes": _ALLOWED_NODES,
                "allowed_quantifier_form": "\\forall integer k; predicate (or \\exists integer k; predicate)",
                "forbidden": [
                    "free-form source patches",
                    "new C declarations",
                    "benchmark-specific rules",
                    "claims of verification or validity",
                    "direct promotion of INSTANCE_OBSERVATION",
                    "invented library semantics not present in the packet",
                    "function-local symbols listed in forbidden_function_locals",
                    "residual C function or macro calls in ACSL terms",
                    "unbackslashed old(...) or OLD(...); use \\old(...) only in ENSURES",
                    "\\old(...) in LOOP_INVARIANT/LOOP_ASSIGNS/LOOP_VARIANT",
                    "type declarations inside ASSIGNS/LOOP_ASSIGNS targets",
                    "tautologies or self-equalities such as x==x or 1==1",
                ],
            },
        })
    return requests

def _messages(request: Mapping[str, Any]) -> List[Dict[str, str]]:
    schema = {
        "candidate_groups": [{
            "covered_demand_ids": ["demand:..."],
            "covered_completion_slot_ids": ["cslot:..."],
            "rationale": "brief",
            "clauses": [{
                "clause_kind": "ENSURES",
                "expression": "\\result == ...",
            }],
        }]
    }
    return [
        {
            "role": "system",
            "content": (
                "You synthesize conservative ACSL candidates from a bounded typed proof-demand and semantic-completion packet. "
                "Return one parseable JSON object ONLY. No markdown, no preamble, no explanation. Never claim verification. Never copy a concrete "
                "INSTANCE_OBSERVATION as a universal contract without a generalizing relation. "
                "Use only source/evidence in the packet; if semantics are insufficient, return no group rather than inventing facts. "
                "Every function-contract term must use only allowed_interface_symbols, ACSL built-ins, literals, and quantified binders. "
                "Eliminate function locals by source-supported substitution and never emit residual C calls or source macros. "
                "Use canonical ACSL spelling after JSON decoding: \\result, \\old(expr), \\true, \\false, \\null and ==>; never write old(...), OLD(...), or =>. "
                "Use \\old only in function ENSURES; loop clauses describe loop-head state and must not contain \\old. "
                "ASSIGNS/LOOP_ASSIGNS targets are lvalues/ranges only, never C declarations. "
                "Do not emit tautologies, self-equalities, or vacuous quantified predicates."
            ),
        },
        {
            "role": "user",
            "content": canonical_json({
                "task": "Generate bounded typed ACSL candidate groups for uncovered proof demands and/or required completion slots.",
                "request": request,
                "response_schema": schema,
            }),
        },
    ]


def _extract_content(value: Any) -> str:
    if isinstance(value, str):
        return value
    if isinstance(value, Mapping):
        if isinstance(value.get("content"), str):
            return str(value["content"])
        message = value.get("message")
        if isinstance(message, Mapping) and isinstance(message.get("content"), str):
            return str(message["content"])
    return json.dumps(value, ensure_ascii=False)


def _strip_json_fence(text: str) -> str:
    value = str(text or "").strip()
    if value.startswith("```"):
        lines = value.splitlines()
        if lines and lines[0].startswith("```"):
            lines = lines[1:]
        if lines and lines[-1].strip() == "```":
            lines = lines[:-1]
        value = "\n".join(lines).strip()
    return value


class ProjectApiFailure(RuntimeError):
    """A failure reported by the project-api bridge rather than by ACSL parsing."""

    def __init__(self, code: str, message: str, *, metadata: Optional[Mapping[str, Any]] = None) -> None:
        super().__init__(f"{code}: {message}")
        self.code = str(code or "PROJECT_API_FAILURE")
        self.metadata = dict(metadata or {})


def _redact_sensitive(text: str) -> str:
    value = str(text or "")
    value = re.sub(r"(?i)(authorization\s*[:=]\s*bearer\s+)[^\s,;]+", r"\1<redacted>", value)
    value = re.sub(r"(?i)(bearer\s+)[A-Za-z0-9._\-]{12,}", r"\1<redacted>", value)
    value = re.sub(r"\bsk-[A-Za-z0-9_\-]{8,}\b", "<redacted-api-key>", value)
    return value


def _safe_log_tail(value: Any, limit: int = 1600) -> str:
    text = _redact_sensitive(str(value or "")).strip()
    return text[-limit:] if len(text) > limit else text


def _worker_argv(config: Mapping[str, Any], *, probe: bool = False) -> List[str]:
    callable_name = str(config.get("api_function") or DEFAULT_LLM_API_FUNCTION)
    project_root = str(config.get("project_root") or os.getcwd())
    worker = Path(__file__).with_name("stage_d_llm_worker.py")
    argv = [
        sys.executable, str(worker),
        "--callable", callable_name,
        "--project-root", project_root,
    ]
    if probe:
        argv.append("--probe")
    return argv


def _decode_worker_envelope(stdout: str, *, elapsed: float, config: Mapping[str, Any]) -> Tuple[str, Dict[str, Any]]:
    try:
        envelope = json.loads(str(stdout or ""))
    except json.JSONDecodeError as exc:
        raise ProjectApiFailure(
            "PROJECT_API_BRIDGE_PROTOCOL_ERROR",
            f"worker stdout is not a single JSON envelope: {exc}; stdout_tail={_safe_log_tail(stdout)!r}",
            metadata={"backend_duration_seconds": elapsed},
        ) from exc
    if not isinstance(envelope, Mapping):
        raise ProjectApiFailure(
            "PROJECT_API_BRIDGE_PROTOCOL_ERROR",
            "worker envelope is not a JSON object",
            metadata={"backend_duration_seconds": elapsed},
        )
    metadata = {
        "backend": "project_api",
        "callable": str(config.get("api_function") or DEFAULT_LLM_API_FUNCTION),
        "project_root": str(config.get("project_root") or os.getcwd()),
        "module_file": str(envelope.get("module_file", "")),
        "bridge_protocol": str(envelope.get("protocol", "")),
        "backend_duration_seconds": elapsed,
        "project_stdout_tail": _safe_log_tail(envelope.get("captured_stdout", "")),
        "project_stderr_tail": _safe_log_tail(envelope.get("captured_stderr", "")),
    }
    if not bool(envelope.get("ok", False)):
        code = str(envelope.get("failure_code") or "PROJECT_API_FAILURE")
        message = str(envelope.get("failure_message") or "project api bridge reported failure")
        log_tail = metadata.get("project_stdout_tail") or metadata.get("project_stderr_tail")
        if log_tail:
            message += f"; api_log_tail={log_tail}"
        raise ProjectApiFailure(code, message, metadata=metadata)
    content = _extract_content(envelope.get("result"))
    return content, metadata


def _probe_project_api(config: Mapping[str, Any]) -> Dict[str, Any]:
    timeout = min(180, int(config.get("timeout_seconds") or DEFAULT_LLM_TIMEOUT_SECONDS))
    started = time.perf_counter()
    proc = subprocess.run(
        _worker_argv(config, probe=True),
        text=True, capture_output=True, timeout=timeout, check=False,
    )
    elapsed = time.perf_counter() - started
    if proc.returncode != 0:
        raise ProjectApiFailure(
            "PROJECT_API_BRIDGE_PROCESS_ERROR",
            f"preflight worker failed rc={proc.returncode}; stderr_tail={_safe_log_tail(proc.stderr)!r}",
            metadata={"backend_duration_seconds": elapsed},
        )
    try:
        envelope = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        raise ProjectApiFailure(
            "PROJECT_API_BRIDGE_PROTOCOL_ERROR",
            f"preflight stdout is not JSON: {exc}; stdout_tail={_safe_log_tail(proc.stdout)!r}",
            metadata={"backend_duration_seconds": elapsed},
        ) from exc
    if not isinstance(envelope, Mapping) or not bool(envelope.get("ok", False)):
        code = str(envelope.get("failure_code") if isinstance(envelope, Mapping) else "PROJECT_API_IMPORT_ERROR")
        message = str(envelope.get("failure_message") if isinstance(envelope, Mapping) else "invalid preflight envelope")
        raise ProjectApiFailure(code or "PROJECT_API_IMPORT_ERROR", message, metadata={"backend_duration_seconds": elapsed})
    return {
        "ok": True,
        "callable": str(config.get("api_function") or DEFAULT_LLM_API_FUNCTION),
        "project_root": str(config.get("project_root") or os.getcwd()),
        "module_file": str(envelope.get("module_file", "")),
        "bridge_protocol": str(envelope.get("protocol", "")),
        "duration_seconds": elapsed,
        "api_fingerprint": _project_api_fingerprint(config),
    }


def _invoke_backend(request: Mapping[str, Any], config: Mapping[str, Any]) -> Tuple[str, Dict[str, Any]]:
    backend = str(config.get("backend") or DEFAULT_LLM_BACKEND)
    timeout = int(config.get("timeout_seconds") or DEFAULT_LLM_TIMEOUT_SECONDS)
    messages = _messages(request)
    _emit_dialogue_request(request, config, messages)
    if backend == "project_api":
        rc, stdout, stderr, elapsed = _run_process_with_heartbeat(
            _worker_argv(config),
            input_text=json.dumps({"messages": messages}, ensure_ascii=False),
            timeout_seconds=timeout,
            config=config,
        )
        if rc != 0:
            raise ProjectApiFailure(
                "PROJECT_API_BRIDGE_PROCESS_ERROR",
                f"worker failed rc={rc}; stderr_tail={_safe_log_tail(stderr)!r}",
                metadata={"backend_duration_seconds": elapsed},
            )
        content, metadata = _decode_worker_envelope(stdout, elapsed=elapsed, config=config)
        _emit_dialogue_response(content, config)
        return content, metadata
    if backend == "subprocess":
        command = str(config.get("command") or "").strip()
        if not command:
            raise ValueError("subprocess LLM backend requires --llm-command")
        rc, stdout, stderr, elapsed = _run_process_with_heartbeat(
            shlex.split(command),
            input_text=json.dumps({"messages": messages, "request": request}, ensure_ascii=False),
            timeout_seconds=timeout,
            config=config,
        )
        if rc != 0:
            raise RuntimeError(f"LLM subprocess failed rc={rc}: {_safe_log_tail(stderr)}")
        _emit_dialogue_response(stdout, config)
        return stdout, {
            "backend": backend,
            "command": command,
            "backend_duration_seconds": elapsed,
        }
    raise ValueError(f"unsupported or disabled LLM backend: {backend}")


def _project_api_fingerprint(config: Mapping[str, Any]) -> str:
    if str(config.get("backend") or "") != "project_api":
        return ""
    callable_name = str(config.get("api_function") or DEFAULT_LLM_API_FUNCTION)
    module_name, sep, _ = callable_name.partition(":")
    if not sep or not module_name:
        return ""
    root = Path(str(config.get("project_root") or os.getcwd())).resolve()
    candidate = root / (module_name.replace(".", "/") + ".py")
    if not candidate.is_file():
        return stable_hash(callable_name, str(root), prefix="api-missing:")
    digest = hashlib.sha256(candidate.read_bytes()).hexdigest()
    return stable_hash(callable_name, digest, prefix="api:")


def _cache_path(request: Mapping[str, Any], config: Mapping[str, Any]) -> Path:
    root = Path(str(config.get("cache_dir") or DEFAULT_LLM_CACHE_DIR))
    root.mkdir(parents=True, exist_ok=True)
    key = stable_hash(
        request.get("fallback_request_id", ""),
        config.get("backend", "none"),
        config.get("model_label", ""),
        _project_api_fingerprint(config),
        prefix="",
    )
    return root / f"{key}.json"


def _balanced_json_object(text: str) -> str:
    """Extract one balanced JSON object from benign prose/fence wrappers."""
    start = text.find("{")
    if start < 0:
        return ""
    depth = 0
    in_string = False
    escape = False
    for index in range(start, len(text)):
        ch = text[index]
        if in_string:
            if escape:
                escape = False
            elif ch == "\\":
                escape = True
            elif ch == '"':
                in_string = False
            continue
        if ch == '"':
            in_string = True
        elif ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return text[start:index + 1]
    return ""


def _parse_response(text: str) -> Dict[str, Any]:
    encoded = str(text or "").encode("utf-8", errors="replace")
    if len(encoded) > MAX_LLM_RESPONSE_BYTES:
        raise ValueError("LLM_RESPONSE_BYTE_BUDGET_EXCEEDED")
    stripped = _strip_json_fence(str(text or "")).strip()
    if not stripped:
        raise ValueError("EMPTY_LLM_RESPONSE")
    try:
        value = json.loads(stripped)
    except json.JSONDecodeError:
        candidate = _balanced_json_object(stripped)
        if not candidate:
            raise ValueError("LLM_RESPONSE_NOT_JSON")
        try:
            value = json.loads(candidate)
        except json.JSONDecodeError as exc:
            raise ValueError(f"LLM_RESPONSE_NOT_JSON: {exc}") from exc
    if not isinstance(value, dict):
        raise ValueError("LLM response must be a JSON object")
    groups = value.get("candidate_groups", [])
    if not isinstance(groups, list):
        raise ValueError("candidate_groups must be a list")
    return value


def _direct_instance_copy(expression: str, observations: Sequence[Mapping[str, Any]]) -> bool:
    normalized = "".join(str(expression or "").split())
    for item in observations:
        if item.get("demand_semantics") != "INSTANCE_OBSERVATION":
            continue
        observed = "".join(str(item.get("demand_predicate", "")).split())
        if normalized and normalized == observed:
            return True
    return False



def _normalize_llm_acsl_expression(text: str, clause_kind: str) -> str:
    """Repair only notation-level ACSL spelling, never missing semantics."""
    value = str(text or "").strip()
    # Some model/provider layers double the logical ACSL backslash even after
    # JSON decoding. Collapse only known ACSL builtin prefixes.
    value = re.sub(
        r"\\{2,}(?=(?:result|old|valid|valid_read|forall|exists|true|false|null)\b)",
        lambda _m: "\\",
        value,
    )
    if str(clause_kind) == "ENSURES":
        value = re.sub(
            r"(?<![\\A-Za-z0-9_])(?:OLD|old)\s*\(",
            lambda _m: "\\old(",
            value,
        )
    # A single implication arrow is a common model notation error. This is a
    # lexical normalization to ACSL ==> and does not alter proposition content.
    value = re.sub(r"(?<![=<>!])=>(?!=)", "==>", value)
    return value


def _llm_temporal_syntax_allowed(expression: Mapping[str, Any], clause_kind: str) -> bool:
    if str(clause_kind).startswith("LOOP_"):
        stack = [expression]
        while stack:
            current = stack.pop()
            if not isinstance(current, Mapping):
                continue
            if current.get("node") == "OLD":
                return False
            for child in current.values():
                if isinstance(child, Mapping):
                    stack.append(child)
                elif isinstance(child, list):
                    stack.extend(x for x in child if isinstance(x, Mapping))
    return True

def _subject_root(subject: str) -> str:
    value = str(subject or "").strip()
    match = re.search(r"[A-Za-z_][A-Za-z0-9_]*", value)
    return match.group(0) if match else ""


def _canonical_location_text(text: str) -> str:
    value = re.sub(r"\s+", "", str(text or ""))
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


def _location_family_shape(text: str) -> str:
    return re.sub(r"\[[^\[\]]*\]", "[]", _canonical_location_text(text))


def _poststate_locations(expression: Optional[Mapping[str, Any]]) -> set[str]:
    r"""Collect public-looking lvalue paths outside every ``\old`` subtree."""
    result: set[str] = set()

    def visit(current: Mapping[str, Any]) -> None:
        if not isinstance(current, Mapping):
            return
        if current.get("node") == "OLD":
            return
        kind = str(current.get("node", ""))
        if kind in {"SYMBOL", "FIELD", "INDEX"} or (kind == "UNARY" and current.get("operator") == "*"):
            rendered = _canonical_location_text(render_expression(current))
            if rendered:
                result.add(rendered)
        for value in current.values():
            if isinstance(value, Mapping) and "node" in value:
                visit(value)
            elif isinstance(value, list):
                for item in value:
                    if isinstance(item, Mapping) and "node" in item:
                        visit(item)

    if expression is not None:
        visit(expression)
    return result


def _write_subject_supported(expression: Optional[Mapping[str, Any]], subject: str) -> bool:
    if expression is None:
        return False
    wanted = _canonical_location_text(subject)
    if not wanted:
        return False
    locations = _poststate_locations(expression)
    if wanted in locations:
        return True
    # A completion subject may denote a recovered indexed family.  Only a
    # quantified clause may claim a shape-level match across different indices.
    if "[" in wanted and ".." in wanted and contains_node(expression, "QUANTIFIER"):
        wanted_shape = _location_family_shape(wanted)
        return any(_location_family_shape(item) == wanted_shape for item in locations)
    return False


def _pointer_parameter_names(pack: Mapping[str, Any]) -> set[str]:
    return {
        str(item.get("name", ""))
        for item in (pack.get("function", {}).get("parameters", []) or [])
        if str(item.get("name", "")) and int(item.get("pointer_depth", 0) or 0) > 0
    }


def _frame_target_covers_write(target: str, write: str, pointer_parameters: set[str]) -> bool:
    target_c = _canonical_location_text(target)
    write_c = _canonical_location_text(write)
    if not target_c or not write_c:
        return False
    if target_c == write_c:
        return True
    # A global/by-value aggregate object frame covers its member fields.  A
    # pointer parameter symbol itself does *not* cover its pointee.
    if target_c not in pointer_parameters and (write_c.startswith(target_c + ".") or write_c.startswith(target_c + "[")):
        return True
    root = _subject_root(write_c)
    if root and root in pointer_parameters:
        if target_c in {f"*{root}", f"(*{root})", f"{root}[0]"} and (write_c.startswith(root + "->") or write_c.startswith(root + "[")):
            return True
    # A location range over the same array base is a sound over-approximation.
    if "[" in target_c and ".." in target_c and "[" in write_c:
        return target_c.split("[", 1)[0] == write_c.split("[", 1)[0]
    return False


def _public_function_writes(pack: Mapping[str, Any]) -> List[str]:
    summary = pack.get("function_summary", {}) or {}
    locals_ = set(str(x) for x in summary.get("local_symbols", []) or [] if str(x))
    writes = list(
        summary.get("abstract_effect_write_expressions", [])
        or summary.get("effect_write_expressions", [])
        or summary.get("transitive_write_expressions", [])
        or []
    )
    result = []
    for item in writes:
        text = str(item or "").strip()
        root = _subject_root(text)
        if text and root not in locals_:
            result.append(text)
    return unique_preserve(result)


def _llm_supported_completion_slots(
    pack: Mapping[str, Any],
    declared_completion: Sequence[str],
    *,
    clause_kind: str,
    expression: Optional[Mapping[str, Any]] = None,
    assigns_targets: Sequence[Mapping[str, Any]] = (),
) -> List[str]:
    """Credit only completion slots structurally supported by one LLM clause.

    LLM declarations are proposals, not evidence.  D3.4 attached every declared
    completion id to every statically admissible clause, which allowed vacuous
    postconditions or ``assigns \nothing`` to close unrelated semantic slots.
    This gate uses only the completion role and source-visible interface shape;
    it does not decide semantic validity (Stage E/WP still does that).
    """
    requirements = {
        str(item.get("completion_slot_id", "")): item
        for item in pack.get("completion_requirements", []) or []
        if str(item.get("completion_slot_id", ""))
    }
    expr_symbols = set(free_symbols(expression)) if expression is not None else set()
    target_texts = [render_expression(x) for x in assigns_targets]
    supported: List[str] = []
    for slot_id in declared_completion:
        req = requirements.get(str(slot_id))
        if not req:
            continue
        role = str(req.get("completion_role", ""))
        subject = str(req.get("subject", ""))
        root = _subject_root(subject)

        if role == "RETURN_RELATION":
            if clause_kind == "ENSURES" and expression is not None and contains_node(expression, "RESULT"):
                supported.append(str(slot_id))
            continue
        if role == "WRITE_RELATION":
            if clause_kind == "ENSURES" and _write_subject_supported(expression, subject):
                supported.append(str(slot_id))
            continue
        if role == "POINTER_MEMORY_SAFETY":
            if clause_kind != "REQUIRES" or expression is None or not root or root not in expr_symbols:
                continue
            stack = [expression]
            valid_predicate = False
            while stack:
                current = stack.pop()
                if not isinstance(current, Mapping):
                    continue
                if current.get("node") == "ACSL_PREDICATE" and str(current.get("name", "")) in {"\\valid", "\\valid_read"}:
                    valid_predicate = True
                    break
                for value in current.values():
                    if isinstance(value, Mapping):
                        stack.append(value)
                    elif isinstance(value, list):
                        stack.extend(x for x in value if isinstance(x, Mapping))
            if valid_predicate:
                supported.append(str(slot_id))
            continue
        if role == "FUNCTION_FRAME":
            if clause_kind != "ASSIGNS":
                continue
            public_writes = _public_function_writes(pack)
            if not public_writes:
                supported.append(str(slot_id))
                continue
            if not assigns_targets:
                continue
            pointer_parameters = _pointer_parameter_names(pack)
            if all(
                any(_frame_target_covers_write(target, write, pointer_parameters) for target in target_texts)
                for write in public_writes
            ):
                supported.append(str(slot_id))
            continue
        if role == "LOOP_FRAME":
            if clause_kind == "LOOP_ASSIGNS" and bool(assigns_targets):
                supported.append(str(slot_id))
            continue
        if role == "LOOP_TERMINATION":
            if clause_kind == "LOOP_VARIANT" and expression is not None and (not root or root in expr_symbols):
                supported.append(str(slot_id))
            continue
        if role == "LOOP_CONTROL_INVARIANT":
            if clause_kind == "LOOP_INVARIANT" and expression is not None and root and root in expr_symbols:
                supported.append(str(slot_id))
            continue
        if role == "LOOP_WRITE_INVARIANT":
            if clause_kind == "LOOP_INVARIANT" and _write_subject_supported(expression, subject):
                supported.append(str(slot_id))
            continue
    return unique_preserve(supported)


def execute_fallback_requests(
    requests: List[Dict[str, Any]],
    *,
    store: CandidateStore,
    pack_by_id: Mapping[str, Mapping[str, Any]],
    config: Mapping[str, Any],
) -> Dict[str, Any]:
    backend = str(config.get("backend") or DEFAULT_LLM_BACKEND)
    max_requests = int(config.get("max_requests") or DEFAULT_LLM_MAX_REQUESTS)
    executed = accepted_groups = accepted_clauses = failures = cache_hits = 0
    request_durations: List[float] = []
    backend_durations: List[float] = []
    active_requests = min(len(requests), max_requests)
    preflight: Dict[str, Any] = {}
    failure_codes: Dict[str, int] = {}
    circuit_opened = False
    circuit_failure_code = ""
    circuit_skipped_requests = 0
    consecutive_backend_failures = 0
    previous_backend_failure_code = ""
    max_consecutive_backend_failures = max(
        1,
        int(
            config.get(
                "max_consecutive_backend_failures",
                DEFAULT_LLM_MAX_CONSECUTIVE_BACKEND_FAILURES,
            )
            or DEFAULT_LLM_MAX_CONSECUTIVE_BACKEND_FAILURES
        ),
    )
    if backend == "none":
        return {
            "backend": "none", "executed": 0, "accepted_groups": 0,
            "accepted_clauses": 0, "failures": 0, "cache_hits": 0,
            "total_duration_seconds": 0.0, "backend_duration_seconds": 0.0,
            "average_request_duration_seconds": 0.0, "max_request_duration_seconds": 0.0,
            "preflight": {}, "failure_codes": {}, "circuit_opened": False,
            "circuit_failure_code": "", "circuit_skipped_requests": 0,
        }

    if backend == "project_api":
        try:
            preflight = _probe_project_api(config)
            _console(
                config,
                f"[Stage D][LLM] project_api preflight OK "
                f"api_file={preflight.get('module_file', '')} callable={preflight.get('callable', '')} "
                f"duration={float(preflight.get('duration_seconds', 0.0) or 0.0):.2f}s",
            )
        except ProjectApiFailure as exc:
            code = exc.code
            failure_codes[code] = failure_codes.get(code, 0) + 1
            preflight = {
                "ok": False,
                "failure_code": code,
                "failure_message": str(exc),
                **dict(getattr(exc, "metadata", {}) or {}),
            }
            for request in requests:
                request["status"] = "BACKEND_UNAVAILABLE"
                request["error_code"] = code
                request["failure_stage"] = "PROJECT_API_PREFLIGHT"
                request["error"] = str(exc)
            store.diagnostic(
                "LLM_PROJECT_API_PREFLIGHT_FAILED", str(exc), severity="WARNING",
                failure_code=code,
            )
            _console(config, f"[Stage D][LLM] project_api preflight FAILED code={code} detail={_safe_log_tail(exc)}")
            return {
                "backend": backend, "executed": 0, "accepted_groups": 0,
                "accepted_clauses": 0, "failures": 0, "cache_hits": 0,
                "total_duration_seconds": 0.0, "backend_duration_seconds": 0.0,
                "average_request_duration_seconds": 0.0, "max_request_duration_seconds": 0.0,
                "preflight": preflight, "failure_codes": failure_codes,
                "circuit_opened": True, "circuit_failure_code": code,
                "circuit_skipped_requests": len(requests),
            }

    llm_phase_started = time.perf_counter()
    for request_index, request in enumerate(requests[:max_requests], start=1):
        executed += 1
        request_started = time.perf_counter()
        request["status"] = "EXECUTING"
        call_config = dict(config)
        call_config["request_index"] = request_index
        call_config["request_total"] = active_requests
        payload = request.get("payload", {})
        _console(
            call_config,
            f"[Stage D][LLM {request_index}/{active_requests}] START {_request_label(request)} "
            f"backend={backend} timeout={int(config.get('timeout_seconds') or DEFAULT_LLM_TIMEOUT_SECONDS)}s "
            f"stage_elapsed={_stage_elapsed(call_config):.1f}s",
        )
        cache = _cache_path(request, config)
        cache_hit = False
        backend_meta: Dict[str, Any] = {}
        content = ""
        accepted_before_groups = accepted_groups
        accepted_before_clauses = accepted_clauses
        try:
            parsed: Dict[str, Any]
            if cache.exists():
                cached = json.loads(cache.read_text(encoding="utf-8"))
                content = str(cached.get("content", ""))
                backend_meta = dict(cached.get("backend_metadata", {}))
                backend_meta["backend_duration_seconds"] = 0.0
                cache_hits += 1
                cache_hit = True
                _console(
                    call_config,
                    f"[Stage D][LLM {request_index}/{active_requests}] CACHE HIT "
                    f"stage_elapsed={_stage_elapsed(call_config):.1f}s",
                )
                if bool(call_config.get("show_dialogue", False)):
                    _emit_dialogue_request(request, call_config, _messages(request))
                    _emit_dialogue_response(content, call_config)
                try:
                    parsed = _parse_response(content)
                except Exception:
                    # D3.2 and earlier could cache an invalid raw model response
                    # before protocol validation.  Do not let such a stale entry
                    # permanently poison later runs.
                    try:
                        cache.unlink()
                    except OSError:
                        pass
                    cache_hits -= 1
                    cache_hit = False
                    _console(
                        call_config,
                        f"[Stage D][LLM {request_index}/{active_requests}] STALE CACHE DISCARDED; "
                        "re-invoking project backend",
                    )
                    content, backend_meta = _invoke_backend(request, call_config)
                    parsed = _parse_response(content)
                    cache.write_text(
                        json.dumps({"content": content, "backend_metadata": backend_meta}, ensure_ascii=False, indent=2),
                        encoding="utf-8",
                    )
            else:
                content, backend_meta = _invoke_backend(request, call_config)
                parsed = _parse_response(content)
                # Cache only protocol-valid model responses.  Candidate
                # admission can still reject them later without conflating that
                # with transport/format failure.
                cache.write_text(
                    json.dumps({"content": content, "backend_metadata": backend_meta}, ensure_ascii=False, indent=2),
                    encoding="utf-8",
                )
            # The backend successfully returned a protocol-valid response.
            # Any later rejection is request/candidate-specific, not evidence
            # that api.py or its provider is unavailable.
            consecutive_backend_failures = 0
            previous_backend_failure_code = ""
            pack = pack_by_id.get(str(payload.get("target_pack_id", "")))
            if not pack:
                raise ValueError("fallback target pack no longer exists")
            allowed_demands = set(str(x) for x in payload.get("uncovered_demand_ids", []))
            allowed_completion = set(str(x) for x in payload.get("uncovered_completion_slot_ids", []))
            allowed_kinds = _SLOT_CLAUSES.get(str(pack.get("interface_slot", "")), set(_ALLOWED_CLAUSES))
            observations = list(payload.get("observations", []))
            context = store.inputs.types.clone_for_function(str(pack.get("target_function_id", "")))
            group_results = []
            for group_index, group in enumerate(parsed.get("candidate_groups", [])[:MAX_LLM_GROUPS_PER_REQUEST]):
                if not isinstance(group, Mapping):
                    continue
                declared_covered = [str(x) for x in group.get("covered_demand_ids", []) if str(x) in allowed_demands]
                declared_completion = [str(x) for x in group.get("covered_completion_slot_ids", []) if str(x) in allowed_completion]
                clause_ids: List[str] = []
                for clause in list(group.get("clauses", []))[:MAX_LLM_CLAUSES_PER_GROUP]:
                    if not isinstance(clause, Mapping):
                        continue
                    kind = str(clause.get("clause_kind", ""))
                    if kind not in allowed_kinds:
                        continue
                    expression_text = str(clause.get("expression", "")).strip()
                    if not expression_text or _direct_instance_copy(expression_text, observations):
                        continue
                    if kind in {"ASSIGNS", "LOOP_ASSIGNS"}:
                        targets = clause.get("targets", [])
                        if not isinstance(targets, list):
                            continue
                        parsed_targets = [
                            parse_expression(
                                store.semantics.normalize_expression(normalize_declared_lvalue_target(str(x))),
                                context,
                            )
                            for x in targets
                        ]
                        clause_completion = _llm_supported_completion_slots(
                            pack, declared_completion, clause_kind=kind, assigns_targets=parsed_targets,
                        )
                        if not declared_covered and not clause_completion:
                            continue
                        candidate_id = store.add_clause(
                            pack=pack, clause_kind=kind, assigns_targets=parsed_targets,
                            generation_strategy="LLM_TYPED_FALLBACK",
                            candidate_strength=CandidateStrength.LLM_HEURISTIC_GENERALIZATION.value,
                            source_demand_ids=declared_covered,
                            supported_demand_ids=declared_covered,
                            covered_completion_slot_ids=clause_completion,
                            source_family_ids=list(pack.get("family_ids", [])),
                            support_kind="LLM_PROPOSED",
                            risk_flags=["LLM_GENERATED_REQUIRES_CERTIFICATION"],
                            metadata={"fallback_request_id": request.get("fallback_request_id"), "group_index": group_index, "completion_slot_ids": clause_completion},
                            context=context,
                        )
                    else:
                        expression_text = _normalize_llm_acsl_expression(expression_text, kind)
                        expression_text = store.semantics.normalize_expression(expression_text)
                        expression = parse_expression(expression_text, context)
                        if not _llm_temporal_syntax_allowed(expression, kind) or syntactic_tautology(expression):
                            continue
                        clause_completion = _llm_supported_completion_slots(
                            pack, declared_completion, clause_kind=kind, expression=expression,
                        )
                        if not declared_covered and not clause_completion:
                            continue
                        candidate_id = store.add_clause(
                            pack=pack, clause_kind=kind, expression=expression,
                            generation_strategy="LLM_TYPED_FALLBACK",
                            candidate_strength=CandidateStrength.LLM_HEURISTIC_GENERALIZATION.value,
                            source_demand_ids=declared_covered,
                            supported_demand_ids=declared_covered,
                            covered_completion_slot_ids=clause_completion,
                            source_family_ids=list(pack.get("family_ids", [])),
                            support_kind="LLM_PROPOSED",
                            risk_flags=["LLM_GENERATED_REQUIRES_CERTIFICATION"],
                            metadata={"fallback_request_id": request.get("fallback_request_id"), "group_index": group_index, "completion_slot_ids": clause_completion},
                            context=context,
                        )
                    if candidate_id:
                        clause_ids.append(candidate_id)
                admitted_completion = unique_preserve(
                    slot_id
                    for candidate_id in clause_ids
                    for slot_id in store.clauses.get(candidate_id, {}).get("covered_completion_slot_ids", [])
                )
                if not declared_covered and not admitted_completion:
                    continue
                group_id = store.add_group(
                    pack=pack,
                    clause_ids=clause_ids,
                    strategy="LLM_TYPED_FALLBACK",
                    source_demand_ids=declared_covered,
                    source_family_ids=list(pack.get("family_ids", [])),
                    alternative_kind="LLM_FALLBACK_MODEL",
                    covered_demand_ids=declared_covered,
                    covered_completion_slot_ids=admitted_completion,
                    coverage_basis="LLM_EXACT_SUBJECT_ROLE_GATED_UNCERTIFIED_V2",
                    notes=[str(group.get("rationale", "")), "All LLM clauses remain uncertified and require Stage E."],
                )
                if group_id:
                    accepted_groups += 1
                    accepted_clauses += len(clause_ids)
                    group_results.append(group_id)
            request["status"] = "COMPLETED" if group_results else "NO_ADMISSIBLE_OUTPUT"
            request["accepted_group_ids"] = group_results
            request["backend_metadata"] = backend_meta
        except Exception as exc:
            failures += 1
            request["status"] = "FAILED"
            request["error"] = f"{type(exc).__name__}: {exc}"
            error_text = str(exc)
            if isinstance(exc, ProjectApiFailure):
                backend_meta = dict(getattr(exc, "metadata", {}) or backend_meta)
                error_code = exc.code
                failure_stage = "PROJECT_API_BACKEND"
                diagnostic_code = "LLM_PROJECT_API_BACKEND_FAILED"
                if error_code == previous_backend_failure_code:
                    consecutive_backend_failures += 1
                else:
                    previous_backend_failure_code = error_code
                    consecutive_backend_failures = 1
            elif "EMPTY_LLM_RESPONSE" in error_text:
                error_code = "LLM_EMPTY_RESPONSE"
                failure_stage = "MODEL_RESPONSE_PROTOCOL"
                diagnostic_code = "LLM_BACKEND_EMPTY_RESPONSE"
                consecutive_backend_failures = 0
                previous_backend_failure_code = ""
            elif "LLM_RESPONSE_NOT_JSON" in error_text:
                error_code = "LLM_RESPONSE_NOT_JSON"
                failure_stage = "MODEL_RESPONSE_PROTOCOL"
                diagnostic_code = "LLM_RESPONSE_PARSE_FAILED"
                consecutive_backend_failures = 0
                previous_backend_failure_code = ""
            else:
                error_code = type(exc).__name__
                failure_stage = "FALLBACK_PROCESSING"
                diagnostic_code = "LLM_FALLBACK_FAILED"
                consecutive_backend_failures = 0
                previous_backend_failure_code = ""
            failure_codes[error_code] = failure_codes.get(error_code, 0) + 1
            request["error_code"] = error_code
            request["failure_stage"] = failure_stage
            request["backend_metadata"] = backend_meta
            if content:
                request["response_excerpt"] = _safe_log_tail(content, 4000)
            store.diagnostic(
                diagnostic_code, error_text, severity="WARNING",
                fallback_request_id=request.get("fallback_request_id", ""),
                error_code=error_code, failure_stage=failure_stage,
            )
            _console(
                call_config,
                f"[Stage D][LLM {request_index}/{active_requests}] FAILURE "
                f"stage={failure_stage} code={error_code} detail={_safe_log_tail(error_text)}",
            )
        finally:
            request_elapsed = time.perf_counter() - request_started
            request_durations.append(request_elapsed)
            backend_elapsed = float(backend_meta.get("backend_duration_seconds", 0.0) or 0.0)
            if not cache_hit and request.get("status") == "FAILED" and backend_elapsed <= 0.0:
                # A timeout/worker failure can occur before backend metadata is
                # returned.  The request was nevertheless waiting in the LLM
                # backend path, so use request elapsed time as the conservative
                # performance attribution rather than reporting zero.
                backend_elapsed = request_elapsed
            backend_durations.append(backend_elapsed)
            request["runtime"] = {
                "duration_seconds": request_elapsed,
                "backend_duration_seconds": backend_elapsed,
                "cache_hit": cache_hit,
                "stage_elapsed_seconds_at_end": _stage_elapsed(call_config),
            }
            accepted_now_groups = accepted_groups - accepted_before_groups
            accepted_now_clauses = accepted_clauses - accepted_before_clauses
            _console(
                call_config,
                f"[Stage D][LLM {request_index}/{active_requests}] END status={request.get('status')} "
                f"request={request_elapsed:.2f}s accepted_groups={accepted_now_groups} "
                f"accepted_clauses={accepted_now_clauses} "
                f"llm_phase_elapsed={time.perf_counter() - llm_phase_started:.2f}s "
                f"stage_elapsed={_stage_elapsed(call_config):.2f}s",
            )

        if (
            request.get("status") == "FAILED"
            and str(request.get("failure_stage", "")) == "PROJECT_API_BACKEND"
            and consecutive_backend_failures >= max_consecutive_backend_failures
        ):
            circuit_opened = True
            circuit_failure_code = str(request.get("error_code", "PROJECT_API_FAILURE"))
            remaining = requests[request_index:]
            circuit_skipped_requests = len(remaining)
            for skipped in remaining:
                skipped["status"] = "BACKEND_CIRCUIT_OPEN"
                skipped["error_code"] = circuit_failure_code
                skipped["failure_stage"] = "PROJECT_API_CIRCUIT_BREAKER"
                skipped["error"] = (
                    f"project_api circuit opened after {consecutive_backend_failures} consecutive "
                    f"backend failures with code {circuit_failure_code}"
                )
            store.diagnostic(
                "LLM_PROJECT_API_CIRCUIT_OPEN",
                "remaining LLM fallback requests were skipped after repeated systemic project-api failures",
                severity="WARNING",
                failure_code=circuit_failure_code,
                consecutive_failures=consecutive_backend_failures,
                skipped_requests=circuit_skipped_requests,
            )
            _console(
                config,
                f"[Stage D][LLM] CIRCUIT OPEN code={circuit_failure_code} "
                f"consecutive_failures={consecutive_backend_failures} skipped={circuit_skipped_requests}",
            )
            break

    if len(requests) > max_requests and not circuit_opened:
        for request in requests[max_requests:]:
            request["status"] = "REQUEST_BUDGET_EXHAUSTED"
        store.diagnostic(
            "LLM_REQUEST_BUDGET_EXHAUSTED",
            "not all fallback requests were executed",
            severity="WARNING",
            num_requests=len(requests), max_requests=max_requests,
        )
    total_duration = sum(request_durations)
    backend_duration = sum(backend_durations)
    result = {
        "backend": backend,
        "executed": executed,
        "accepted_groups": accepted_groups,
        "accepted_clauses": accepted_clauses,
        "failures": failures,
        "cache_hits": cache_hits,
        "total_duration_seconds": total_duration,
        "backend_duration_seconds": backend_duration,
        "average_request_duration_seconds": (total_duration / executed) if executed else 0.0,
        "max_request_duration_seconds": max(request_durations) if request_durations else 0.0,
        "preflight": preflight,
        "failure_codes": failure_codes,
        "circuit_opened": circuit_opened,
        "circuit_failure_code": circuit_failure_code,
        "circuit_skipped_requests": circuit_skipped_requests,
    }
    _console(
        config,
        f"[Stage D][LLM] SUMMARY executed={executed} failures={failures} cache_hits={cache_hits} "
        f"accepted_groups={accepted_groups} total={total_duration:.2f}s "
        f"backend={backend_duration:.2f}s average={result['average_request_duration_seconds']:.2f}s "
        f"max={result['max_request_duration_seconds']:.2f}s circuit_open={circuit_opened} "
        f"stage_elapsed={_stage_elapsed(config):.2f}s",
    )
    return result


"""Provider-reported LLM token accounting for independent Stage-D/E worker processes.

Records only provider usage metadata; never stores prompts, model responses, or keys.
No token estimates are represented as exact provider usage.  Version-neutral utility.
"""
from __future__ import annotations

import contextlib
import functools
import json
import os
from pathlib import Path
import tempfile
from typing import Any, Dict, Mapping, Optional
from unittest.mock import patch

_USAGE_ENV = "ABDUCESPEC_LLM_USAGE_LOG"


def _obj(value: Any) -> Mapping[str, Any]:
    if isinstance(value, Mapping):
        return value
    if value is None:
        return {}
    if callable(getattr(value, "model_dump", None)):
        try:
            data = value.model_dump(exclude_none=True)
            if isinstance(data, Mapping):
                return data
        except Exception:
            pass
    if callable(getattr(value, "dict", None)):
        try:
            data = value.dict()
            if isinstance(data, Mapping):
                return data
        except Exception:
            pass
    return {}


def _number(source: Any, *keys: str) -> Optional[int]:
    data = _obj(source)
    for key in keys:
        val = data.get(key, getattr(source, key, None))
        if val is None or isinstance(val, bool):
            continue
        try:
            n = int(val)
        except (ValueError, TypeError, OverflowError):
            continue
        if n >= 0:
            return n
    return None


def normalized_usage(response: Any, provider: str = "") -> Optional[Dict[str, Any]]:
    """Extract observed provider usage. None means genuinely unavailable."""
    r = _obj(response)
    raw = r.get("usage", getattr(response, "usage", None))
    usage = _obj(raw)
    prompt = _number(usage, "prompt_tokens", "input_tokens")
    output = _number(usage, "completion_tokens", "output_tokens")
    total = _number(usage, "total_tokens")

    # Ollama's native, non-streaming response names.
    if prompt is None:
        prompt = _number(response, "prompt_eval_count")
    if output is None:
        output = _number(response, "eval_count")
    if prompt is None and output is None and total is None:
        return None
    if total is None and prompt is not None and output is not None:
        total = prompt + output

    input_details = _obj(usage.get("prompt_tokens_details") or usage.get("input_tokens_details"))
    output_details = _obj(usage.get("completion_tokens_details") or usage.get("output_tokens_details"))
    return {
        "provider": provider or str(r.get("provider", "") or ""),
        "model": str(r.get("model", getattr(response, "model", "")) or ""),
        "input_tokens": prompt,
        "output_tokens": output,
        "total_tokens": total,
        # These are subsets and MUST NOT be added a second time to total_tokens.
        "cached_input_tokens": _number(input_details, "cached_tokens"),
        "reasoning_output_tokens": _number(output_details, "reasoning_tokens"),
        "source": "PROVIDER_REPORTED",
    }


def _append_usage(usage: Dict[str, Any]) -> bool:
    path = os.environ.get(_USAGE_ENV, "")
    if not path:
        return False
    # O_APPEND + one write prevents request workers from overwriting each other.
    line = (json.dumps(usage, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o600)
    try:
        return os.write(fd, line) == len(line)
    finally:
        os.close(fd)


@contextlib.contextmanager
def capture_provider_usage():
    """Intercept real OpenAI/Ollama SDK responses inside an isolated worker.

    API wrappers which discard `response.usage` require this interception.
    Returns a callback to register wrapper-supplied usage when no SDK call was
    captured (e.g. another compatible project API).  One provider response is
    recorded exactly once.  A wrapper's own retries are captured independently.
    """
    captured = [0]

    def record(response: Any, provider: str) -> None:
        usage = normalized_usage(response, provider)
        if usage is not None and _append_usage(usage):
            captured[0] += 1

    def wrapper_result(response: Any) -> None:
        if captured[0] == 0:
            record(response, "wrapper")

    with contextlib.ExitStack() as stack:
        # Importing an SDK before the user's wrapper does not perform an API call.
        try:
            from openai.resources.chat.completions import Completions
            original = Completions.create

            @functools.wraps(original)
            def tracked_chat(*args: Any, **kwargs: Any) -> Any:
                result = original(*args, **kwargs)
                record(result, "openai.chat.completions")
                return result

            stack.enter_context(patch.object(Completions, "create", tracked_chat))
        except (ImportError, AttributeError):
            pass
        try:
            from openai.resources.responses import Responses
            original_responses = Responses.create

            @functools.wraps(original_responses)
            def tracked_responses(*args: Any, **kwargs: Any) -> Any:
                result = original_responses(*args, **kwargs)
                record(result, "openai.responses")
                return result

            stack.enter_context(patch.object(Responses, "create", tracked_responses))
        except (ImportError, AttributeError):
            pass
        try:
            from ollama import Client
            original_ollama = Client.chat

            @functools.wraps(original_ollama)
            def tracked_ollama(*args: Any, **kwargs: Any) -> Any:
                result = original_ollama(*args, **kwargs)
                record(result, "ollama")
                return result

            stack.enter_context(patch.object(Client, "chat", tracked_ollama))
        except (ImportError, AttributeError):
            pass
        yield wrapper_result


@contextlib.contextmanager
def token_usage_session():
    """Give one Stage invocation a private, inherited worker usage log."""
    previous = os.environ.get(_USAGE_ENV)
    with tempfile.TemporaryDirectory(prefix="abducespec_llm_usage_") as dirname:
        path = str(Path(dirname) / "provider_usage.jsonl")
        os.environ[_USAGE_ENV] = path
        try:
            yield path
        finally:
            if previous is None:
                os.environ.pop(_USAGE_ENV, None)
            else:
                os.environ[_USAGE_ENV] = previous


def summarize_token_usage(
    log_path: str, *, reported_calls: int = 0, cache_hits: int = 0,
    backend: str = "project_api",
) -> Dict[str, Any]:
    """Keep missing provider usage distinct from true zero-Token invocations."""
    records = []
    malformed = 0
    path = Path(log_path)
    if path.exists():
        for line in path.read_text(encoding="utf-8").splitlines():
            try:
                record = json.loads(line)
                if isinstance(record, dict) and record.get("source") == "PROVIDER_REPORTED":
                    records.append(record)
                else:
                    malformed += 1
            except (TypeError, ValueError):
                malformed += 1
    count = max(0, int(reported_calls))
    cache = max(0, int(cache_hits))
    observed = len(records)
    input_known = all(x.get("input_tokens") is not None for x in records)
    output_known = all(x.get("output_tokens") is not None for x in records)
    total_known = all(x.get("total_tokens") is not None for x in records)
    complete = observed >= count and input_known and output_known and total_known and malformed == 0

    if count == 0 and observed == 0:
        status = "CACHED_ONLY" if cache else "NOT_USED"
    elif complete:
        status = "EXACT_PROVIDER_REPORTED"
    elif observed:
        status = "PARTIAL_PROVIDER_REPORTED"
    else:
        status = "UNAVAILABLE"

    def summed(key: str) -> int:
        return sum(int(x.get(key) or 0) for x in records)

    return {
        "status": status,
        "backend": str(backend),
        "reported_llm_calls": count,
        "cached_requests": cache,
        "provider_responses_with_usage": observed,
        "malformed_usage_records": malformed,
        "input_tokens": summed("input_tokens") if complete else None,
        "output_tokens": summed("output_tokens") if complete else None,
        "total_tokens": summed("total_tokens") if complete else None,
        "known_input_tokens": summed("input_tokens"),
        "known_output_tokens": summed("output_tokens"),
        "known_total_tokens": summed("total_tokens"),
        "known_cached_input_tokens": (
            summed("cached_input_tokens") if records and all(x.get("cached_input_tokens") is not None for x in records)
            else None
        ),
        "known_reasoning_output_tokens": (
            summed("reasoning_output_tokens") if records and all(x.get("reasoning_output_tokens") is not None for x in records)
            else None
        ),
        "missing_provider_usage_at_least": max(0, count - observed),
        "models": sorted(set(x["model"] for x in records if x.get("model"))),
        "note": (
            "Only provider-reported usage is counted; cache hits consume no new model tokens "
            "in this Stage invocation. Detailed cached/reasoning tokens are subsets, not added "
            "again. Unknown/failed requests may prevent an exact total. Subprocess backends "
            "without a compatible usage envelope cannot be measured."
        ),
    }


def token_summary_fields(usage: Mapping[str, Any]) -> Dict[str, Any]:
    return {
        "llm_token_usage_status": usage["status"],
        "llm_input_tokens": usage["input_tokens"],
        "llm_output_tokens": usage["output_tokens"],
        "llm_total_tokens": usage["total_tokens"],
        "llm_known_input_tokens": usage["known_input_tokens"],
        "llm_known_output_tokens": usage["known_output_tokens"],
        "llm_known_total_tokens": usage["known_total_tokens"],
        "llm_cached_input_tokens": usage["known_cached_input_tokens"],
        "llm_reasoning_output_tokens": usage["known_reasoning_output_tokens"],
        "llm_usage_provider_responses": usage["provider_responses_with_usage"],
        "llm_usage_missing_at_least": usage["missing_provider_usage_at_least"],
    }

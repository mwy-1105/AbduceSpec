#!/usr/bin/env python3
"""Isolated bridge for invoking the project's existing ``api.py`` wrapper.

The worker deliberately keeps provider-specific code out of Stage D.  It imports
and calls the project's configured wrapper (normally ``api:gpt_request_wrapper``)
and returns exactly one JSON envelope on stdout.  Any stdout/stderr produced by
``api.py`` itself is captured inside the envelope so provider diagnostics cannot
corrupt the Stage-D machine protocol.
"""
from __future__ import annotations

import argparse
import contextlib
import importlib
import inspect
import io
import json
from pathlib import Path
import sys
import traceback
from typing import Any, Callable, Dict, Tuple

from llm_token_usage import capture_provider_usage


def _split_callable(name: str) -> Tuple[str, str]:
    module_name, sep, function_name = str(name or "").partition(":")
    if not sep or not module_name or not function_name:
        raise ValueError("callable must use module:function syntax")
    return module_name, function_name


def _load(name: str, project_root: str) -> Tuple[Callable[..., Any], str]:
    module_name, function_name = _split_callable(name)
    root = Path(project_root or ".").resolve()
    root_text = str(root)
    if root_text not in sys.path:
        sys.path.insert(0, root_text)
    importlib.invalidate_caches()
    module = importlib.import_module(module_name)
    module_file = str(Path(getattr(module, "__file__", "") or "").resolve()) if getattr(module, "__file__", None) else ""

    # The research configuration intentionally uses the project's api.py.
    # Fail closed if Python resolved an unrelated installed module called api.
    expected = root / (module_name.replace(".", "/") + ".py")
    if expected.is_file() and module_file and Path(module_file) != expected.resolve():
        raise ImportError(
            f"resolved {module_name!r} to {module_file}, expected project module {expected.resolve()}"
        )

    function = getattr(module, function_name)
    if not callable(function):
        raise TypeError(f"not callable: {name}")
    return function, module_file


def _accepts_temperature(function: Callable[..., Any]) -> bool:
    try:
        signature = inspect.signature(function)
    except (TypeError, ValueError):
        return True
    parameters = signature.parameters
    if "temperature" in parameters:
        return True
    return any(p.kind == inspect.Parameter.VAR_KEYWORD for p in parameters.values())


def _envelope(**values: Any) -> Dict[str, Any]:
    result: Dict[str, Any] = {
        "protocol": "ABDUCESPEC_PROJECT_API_BRIDGE_V2",
        "ok": False,
        "failure_code": "",
        "failure_message": "",
        "module_file": "",
        "captured_stdout": "",
        "captured_stderr": "",
        "result": None,
    }
    result.update(values)
    return result


def _probe(callable_name: str, project_root: str) -> Dict[str, Any]:
    try:
        function, module_file = _load(callable_name, project_root)
        return _envelope(
            ok=True,
            module_file=module_file,
            callable=callable_name,
            accepts_temperature=_accepts_temperature(function),
        )
    except Exception as exc:  # noqa: BLE001 - protocol boundary
        return _envelope(
            failure_code="PROJECT_API_IMPORT_ERROR",
            failure_message=f"{type(exc).__name__}: {exc}",
            traceback=traceback.format_exc(limit=8),
            callable=callable_name,
        )


def _invoke(callable_name: str, project_root: str, request: Dict[str, Any]) -> Dict[str, Any]:
    stdout_buffer = io.StringIO()
    stderr_buffer = io.StringIO()
    try:
        function, module_file = _load(callable_name, project_root)
    except Exception as exc:  # noqa: BLE001
        return _envelope(
            failure_code="PROJECT_API_IMPORT_ERROR",
            failure_message=f"{type(exc).__name__}: {exc}",
            traceback=traceback.format_exc(limit=8),
            callable=callable_name,
        )

    messages = request.get("messages", [])
    try:
        with contextlib.redirect_stdout(stdout_buffer), contextlib.redirect_stderr(stderr_buffer):
            with capture_provider_usage() as record_wrapper_usage:
                if _accepts_temperature(function):
                    result: Any = function(messages, temperature=0)
                else:
                    result = function(messages)
                # SDK interception has priority.  If the wrapper itself returns
                # usage, record it only when no underlying SDK call was logged.
                record_wrapper_usage(result)
    except Exception as exc:  # noqa: BLE001 - provider/project wrapper boundary
        return _envelope(
            failure_code="PROJECT_API_EXCEPTION",
            failure_message=f"{type(exc).__name__}: {exc}",
            traceback=traceback.format_exc(limit=12),
            module_file=module_file,
            callable=callable_name,
            captured_stdout=stdout_buffer.getvalue(),
            captured_stderr=stderr_buffer.getvalue(),
        )

    if result is None:
        return _envelope(
            failure_code="PROJECT_API_RETURNED_NONE",
            failure_message="api.py wrapper returned None; inspect captured project-api output for the provider error",
            module_file=module_file,
            callable=callable_name,
            captured_stdout=stdout_buffer.getvalue(),
            captured_stderr=stderr_buffer.getvalue(),
        )

    return _envelope(
        ok=True,
        module_file=module_file,
        callable=callable_name,
        captured_stdout=stdout_buffer.getvalue(),
        captured_stderr=stderr_buffer.getvalue(),
        result=result,
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--callable", required=True)
    parser.add_argument("--project-root", default=".")
    parser.add_argument("--probe", action="store_true")
    args = parser.parse_args()

    if args.probe:
        payload = _probe(args.callable, args.project_root)
    else:
        request = json.load(sys.stdin)
        payload = _invoke(args.callable, args.project_root, request)

    # stdout is reserved for exactly one protocol object.
    sys.stdout.write(json.dumps(payload, ensure_ascii=False))
    sys.stdout.write("\n")
    sys.stdout.flush()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

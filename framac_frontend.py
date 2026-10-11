"""Cached Frama-C normalization front-end for AbduceSpec Stage B."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shlex
import signal
import subprocess
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

import settings


def sha256_bytes(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def sha256_text(value: str) -> str:
    return sha256_bytes(value.encode("utf-8", errors="replace"))


def detect_framac_version(framac_bin: str) -> str:
    try:
        process = subprocess.run(
            [framac_bin, "-version"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=15,
            check=False,
        )
        return (process.stdout or process.stderr or "").strip()
    except (OSError, subprocess.SubprocessError):
        return ""


def normalize_with_framac(
    source_path: str,
    *,
    project_root: Optional[str] = None,
    framac_bin: Optional[str] = None,
    process_timeout: Optional[int] = None,
    extra_args: Optional[Sequence[str]] = None,
    cache_dir: Optional[str] = None,
    use_cache: bool = True,
    keep_temps: bool = False,
) -> Dict[str, Any]:
    started = time.monotonic()
    path = Path(source_path).resolve()
    root = Path(project_root).resolve() if project_root else path.parent
    framac = framac_bin or settings.FRAMA_C_BIN
    timeout = process_timeout or settings.STAGE_B_PROCESS_TIMEOUT
    args = list(extra_args if extra_args is not None else settings.STAGE_B_FRAMAC_ARGS)
    source_bytes = path.read_bytes()
    source_hash = sha256_bytes(source_bytes)
    version = detect_framac_version(framac)
    fingerprint_payload = json.dumps(
        {
            "source_sha256": source_hash,
            "frama_c_bin": framac,
            "frama_c_version": version,
            "extra_args": args,
            "project_root": str(root),
            "schema": "stageB.frontend.v1",
        },
        sort_keys=True,
    )
    fingerprint = sha256_text(fingerprint_payload)
    cache_root = Path(cache_dir or settings.STAGE_B_CACHE_DIR)
    if not cache_root.is_absolute():
        cache_root = root / cache_root
    entry = cache_root / fingerprint
    cached_normalized = entry / "normalized.c"
    cached_metadata = entry / "metadata.json"

    if use_cache and cached_normalized.exists() and cached_metadata.exists():
        try:
            metadata = json.loads(cached_metadata.read_text(encoding="utf-8"))
            normalized_source = cached_normalized.read_text(encoding="utf-8")
            if metadata.get("source_sha256") == source_hash:
                return {
                    **metadata,
                    "status": "COMPLETED",
                    "cache_hit": True,
                    "duration_seconds": time.monotonic() - started,
                    "normalized_source_path": str(cached_normalized),
                    "_normalized_source": normalized_source,
                }
        except (OSError, ValueError, json.JSONDecodeError):
            pass

    temporary = Path(tempfile.mkdtemp(prefix=f"stageB_{path.stem}_"))
    normalized_path = temporary / "normalized.c"
    command = [
        framac,
        str(path),
        "-print",
        "-ocode",
        str(normalized_path),
        *args,
    ]
    execution = _run_process(command, timeout=timeout, cwd=root)
    stdout = execution.get("stdout", "")
    stderr = execution.get("stderr", "")
    normalized_source = ""
    diagnostics: List[Dict[str, Any]] = []
    if execution.get("tool_missing"):
        status = "TOOL_MISSING"
        diagnostics.append(
            {
                "category": "FRAMAC_MISSING",
                "severity": "error",
                "message": stderr or f"Unable to execute {framac}",
            }
        )
    elif execution.get("timed_out"):
        status = "TIMEOUT"
        diagnostics.append(
            {
                "category": "FRAMAC_TIMEOUT",
                "severity": "error",
                "message": f"Frama-C normalization exceeded {timeout} seconds.",
            }
        )
    elif execution.get("return_code") != 0:
        status = "FAILED"
        diagnostics.append(
            {
                "category": "FRAMAC_FRONTEND_ERROR",
                "severity": "error",
                "message": "Frama-C normalization returned a non-zero exit code.",
                "raw": (stderr or stdout)[-8000:],
            }
        )
    elif not normalized_path.exists():
        status = "NO_OUTPUT"
        diagnostics.append(
            {
                "category": "FRAMAC_NO_NORMALIZED_OUTPUT",
                "severity": "error",
                "message": "Frama-C completed but did not create the -ocode file.",
            }
        )
    else:
        try:
            normalized_source = normalized_path.read_text(encoding="utf-8", errors="replace")
        except OSError as error:
            status = "READ_ERROR"
            diagnostics.append(
                {
                    "category": "NORMALIZED_READ_ERROR",
                    "severity": "error",
                    "message": str(error),
                }
            )
        else:
            status = "COMPLETED"

    metadata = {
        "status": status,
        "source_path": str(path),
        "project_root": str(root),
        "source_sha256": source_hash,
        "frama_c_bin": framac,
        "frama_c_version": version,
        "fingerprint": fingerprint,
        "command": command,
        "return_code": execution.get("return_code"),
        "process_timeout": timeout,
        "timed_out": bool(execution.get("timed_out")),
        "cache_hit": False,
        "normalized_source_sha256": sha256_text(normalized_source) if normalized_source else "",
        "normalized_source_size": len(normalized_source.encode("utf-8")) if normalized_source else 0,
        "diagnostics": diagnostics,
        "stdout_tail": stdout[-4000:],
        "stderr_tail": stderr[-4000:],
        "duration_seconds": time.monotonic() - started,
    }

    if status == "COMPLETED" and use_cache:
        try:
            entry.mkdir(parents=True, exist_ok=True)
            cached_normalized.write_text(normalized_source, encoding="utf-8")
            cached_metadata.write_text(
                json.dumps(
                    {
                        key: value
                        for key, value in metadata.items()
                        if key not in {"duration_seconds", "cache_hit"}
                    },
                    ensure_ascii=False,
                    indent=2,
                ),
                encoding="utf-8",
            )
            metadata["normalized_source_path"] = str(cached_normalized)
        except OSError as error:
            metadata["diagnostics"].append(
                {
                    "category": "CACHE_WRITE_ERROR",
                    "severity": "warning",
                    "message": str(error),
                }
            )
            metadata["normalized_source_path"] = str(normalized_path)
    else:
        metadata["normalized_source_path"] = str(normalized_path) if normalized_path.exists() else ""

    metadata["temporary_directory"] = str(temporary) if keep_temps else None
    metadata["_normalized_source"] = normalized_source
    if not keep_temps:
        _remove_tree(temporary)
        if not use_cache:
            metadata["normalized_source_path"] = None
    return metadata


def _run_process(command: Sequence[str], timeout: int, cwd: Path) -> Dict[str, Any]:
    process: Optional[subprocess.Popen[str]] = None
    started = time.monotonic()
    try:
        process = subprocess.Popen(
            list(command),
            cwd=str(cwd),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            start_new_session=(os.name == "posix"),
        )
        stdout, stderr = process.communicate(timeout=timeout)
        return {
            "return_code": process.returncode,
            "stdout": stdout or "",
            "stderr": stderr or "",
            "timed_out": False,
            "duration_seconds": time.monotonic() - started,
        }
    except subprocess.TimeoutExpired:
        if process is not None:
            _terminate_process_group(process)
            try:
                stdout, stderr = process.communicate(timeout=2)
            except Exception:
                stdout, stderr = "", ""
        else:
            stdout, stderr = "", ""
        return {
            "return_code": None,
            "stdout": stdout or "",
            "stderr": stderr or "",
            "timed_out": True,
            "duration_seconds": time.monotonic() - started,
        }
    except FileNotFoundError as error:
        return {
            "return_code": None,
            "stdout": "",
            "stderr": str(error),
            "timed_out": False,
            "tool_missing": True,
            "duration_seconds": time.monotonic() - started,
        }
    except OSError as error:
        return {
            "return_code": None,
            "stdout": "",
            "stderr": str(error),
            "timed_out": False,
            "tool_error": True,
            "duration_seconds": time.monotonic() - started,
        }


def _terminate_process_group(process: subprocess.Popen[str]) -> None:
    try:
        if os.name == "posix":
            os.killpg(os.getpgid(process.pid), signal.SIGTERM)
            try:
                process.wait(timeout=3)
            except subprocess.TimeoutExpired:
                os.killpg(os.getpgid(process.pid), signal.SIGKILL)
        else:
            process.kill()
    except (ProcessLookupError, PermissionError, OSError):
        try:
            process.kill()
        except OSError:
            pass


def _remove_tree(path: Path) -> None:
    try:
        for child in path.iterdir():
            if child.is_dir():
                _remove_tree(child)
            else:
                child.unlink(missing_ok=True)
        path.rmdir()
    except OSError:
        pass

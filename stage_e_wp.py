"""Stage-A-backed verification service used by Stage E.

Stage E deliberately invokes the frozen Stage-A CLI instead of copying Frama-C
parsing logic.  Candidate reports are cached by source bytes, the transitive Stage-A Python
runtime fingerprint advertised by ``stage_a.py --version``, and the expected
config fingerprint.  Cached producer time is kept separate from wall time
consumed by the current Stage-E run.
"""
from __future__ import annotations

COMPONENT_REVISION = "StageE.12.14"

from dataclasses import dataclass
import json
import os
import re
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence

from stage_e_build import CACHE_POLICY_VERSION, SUPPORTED_STAGE_A_PIPELINES, SUPPORTED_STAGE_A_SCHEMAS
from stage_e_utils import (
    as_list,
    as_mapping,
    atomic_write_json,
    atomic_write_text,
    load_json,
    report_impl,
    sha256_file,
    sha256_text,
    stable_id,
    stage_a_report_usable,
    stage_a_scoped_report_usable,
    stage_a_certification_eligible, stage_a_soundness_clear,
    non_smoke_goals, goal_passed,
)


def _normalized_postcondition_body(text: Any) -> str:
    """Normalize an ACSL/WP postcondition for exact target matching only.

    This is intentionally structural and conservative: whitespace, a leading
    ``ensures`` keyword, one trailing semicolon, and redundant outer
    parentheses are ignored.  No algebraic rewriting is performed.
    """
    value = re.sub(r"\s+", "", str(text or "")).rstrip(";")
    value = re.sub(r"^ensures", "", value, flags=re.I)
    # Peel only genuinely balanced outer parentheses.
    changed = True
    while changed and len(value) >= 2 and value[0] == "(" and value[-1] == ")":
        depth = 0
        changed = False
        for i, ch in enumerate(value):
            if ch == "(": depth += 1
            elif ch == ")": depth -= 1
            if depth == 0 and i != len(value) - 1:
                break
        else:
            if depth == 0:
                value = value[1:-1]
                changed = True
    return value


def direct_target_postcondition_certificates(
    report: Mapping[str, Any], candidates: Sequence[Mapping[str, Any]],
) -> Dict[str, Dict[str, Any]]:
    """Return exact WP certificates for candidate ENSURES clauses.

    E12.8 deliberately makes this shared between E0 and E1.  A full-module
    Stage-A run can contain unrelated baseline goals that fluctuate between
    VALID and TIMEOUT.  Such drift must not erase the narrower fact that an
    exact newly inserted postcondition is itself WP-VALID.  The certificate is
    admitted only from a soundness-clear, certification-eligible Stage-A report
    and never applies to REQUIRES/ASSIGNS/loop annotations.
    """
    result: Dict[str, Dict[str, Any]] = {}
    eligible = bool(
        stage_a_report_usable(report)
        and stage_a_soundness_clear(report)
        and stage_a_certification_eligible(report)
    )
    goals = non_smoke_goals(report) if eligible else []
    for candidate in candidates:
        cid = str(candidate.get("candidate_id", ""))
        kind = str(candidate.get("clause_kind", "")).upper()
        base = {"certified": False, "reason": "", "matched_goals": []}
        if not cid:
            continue
        if kind != "ENSURES":
            base["reason"] = "NOT_ENSURES"; result[cid] = base; continue
        if not eligible:
            base["reason"] = "REPORT_NOT_CERTIFICATION_ELIGIBLE"; result[cid] = base; continue
        function = str(candidate.get("target_function", ""))
        wanted = _normalized_postcondition_body(candidate.get("rendered_acsl", ""))
        if not function or not wanted:
            base["reason"] = "MISSING_TARGET_IDENTITY"; result[cid] = base; continue
        matched = []
        for goal in goals:
            gkind = str(goal.get("kind", "")).upper()
            if gkind not in {"POSTCONDITION", "ENSURES"}:
                continue
            gfn = str(goal.get("function", "") or goal.get("caller", ""))
            if gfn != function:
                continue
            if _normalized_postcondition_body(goal.get("property_text", "")) == wanted:
                matched.append(goal)
        refs = [{
            "goal_id": str(g.get("goal_id", "")),
            "property_id": str(g.get("property_id", "")),
            "function": str(g.get("function", "")),
            "kind": str(g.get("kind", "")),
            "verdict": str(g.get("verdict", "")),
            "passed": bool(goal_passed(g)),
            "property_text": str(g.get("property_text", "")),
        } for g in matched]
        if not matched:
            base.update(reason="TARGET_PROPERTY_NOT_FOUND", matched_goals=refs)
        elif not all(goal_passed(g) for g in matched):
            base.update(reason="TARGET_PROPERTY_NOT_ALL_VALID", matched_goals=refs)
        else:
            base.update(
                certified=True,
                reason="DIRECT_TARGET_POSTCONDITION_WP_VALID",
                matched_goals=refs,
            )
        result[cid] = base
    return result


def direct_target_postcondition_certificate(
    report: Mapping[str, Any], candidate: Mapping[str, Any],
) -> Dict[str, Any]:
    cid = str(candidate.get("candidate_id", ""))
    return direct_target_postcondition_certificates(report, [candidate]).get(
        cid, {"certified": False, "reason": "MISSING_CANDIDATE_ID", "matched_goals": []}
    )


@dataclass
class TrialArtifact:
    report: Dict[str, Any]
    source_path: str
    report_path: str
    execution: Dict[str, Any]


class StageAVerifier:
    def __init__(
        self,
        *,
        stage_a_path: str,
        original_source_path: str,
        module_name: str,
        cache_dir: str,
        process_timeout: int = 600,
        use_cache: bool = True,
        python_executable: str = "",
        extra_args: Optional[Sequence[str]] = None,
        runtime_identity: Optional[Mapping[str, Any]] = None,
        focus_capability: Optional[Mapping[str, Any]] = None,
    ) -> None:
        self.stage_a_path = str(Path(stage_a_path).resolve())
        self.original_source_path = str(Path(original_source_path).resolve())
        self.module_name = module_name
        self.cache_dir = Path(cache_dir).resolve()
        self.process_timeout = max(1, int(process_timeout))
        self.use_cache = bool(use_cache)
        self.python_executable = python_executable or sys.executable
        self.extra_args = list(extra_args or [])
        self.runtime_identity = dict(runtime_identity or {})
        self._focus_capability = dict(focus_capability or {})
        self.wp_function_scope: List[str] = []
        self.requested_wp_function_scope: List[str] = []
        self.focus_mode = "UNSCOPED"
        self.original_source_sha256 = sha256_file(self.original_source_path)
        # Python text I/O normalizes CRLF/CR newlines to LF before Stage E
        # materializes a candidate.  Stage-A reports produced from either the
        # raw benchmark file or that canonical text view are therefore valid
        # identities for baseline reuse.  Keep both explicitly; raw bytes stay
        # in the cache/provenance key and normalized text is only a reuse alias.
        self.original_source_text_sha256 = sha256_text(
            Path(self.original_source_path).read_text(encoding="utf-8", errors="replace")
        )
        self.stage_a_sha256 = sha256_file(self.stage_a_path) if Path(self.stage_a_path).is_file() else ""
        self.runtime_dependency_snapshot = self._runtime_dependency_snapshot()
        self.runtime_dependency_fingerprint = stable_id(
            "stage_a_runtime",
            CACHE_POLICY_VERSION,
            self.runtime_dependency_snapshot,
            sys.version,
            length=32,
        )
        self.cache_dir.mkdir(parents=True, exist_ok=True)

    def _detect_focus_capability(self) -> Dict[str, Any]:
        """Probe Stage A for an explicit, supported function-focus interface.

        StageA.4.4 exposes native ``--focus-function`` / ``--focus-property``
        options and marks those reports as direct-certification scopes.  Prefer
        that public interface.  The historical ``--extra-arg=-wp-fct`` route is
        retained only as a compatibility fallback for other Stage-A builds; if
        neither interface is advertised, remain unscoped rather than guessing.
        """
        if self._focus_capability:
            return dict(self._focus_capability)
        command = [self.python_executable, self.stage_a_path, "--help"]
        text = ""
        return_code = None
        error = ""
        try:
            cp = subprocess.run(command, text=True, capture_output=True, timeout=8.0)
            return_code = cp.returncode
            text = (cp.stdout or "") + "\n" + (cp.stderr or "")
        except Exception as exc:
            error = f"{type(exc).__name__}: {exc}"
        supports_native_function = "--focus-function" in text
        supports_native_property = "--focus-property" in text
        supports_extra_arg = "--extra-arg" in text
        supports_function_focus = bool(supports_native_function or supports_extra_arg)
        if supports_native_function:
            mode = "NATIVE_STAGE_A44_FOCUS_FUNCTION"
        elif supports_extra_arg:
            mode = "EXPLICIT_EXTRA_ARG_WP_FCT"
        else:
            mode = "UNSCOPED_SAFE_FALLBACK"
        self._focus_capability = {
            "policy_version": "STAGE_A_NATIVE_FOCUS_CAPABILITY_PROBE_V2",
            "probe_command": command,
            "probe_return_code": return_code,
            "probe_error": error,
            "supports_native_focus_function": bool(supports_native_function),
            "supports_native_focus_property": bool(supports_native_property),
            "supports_extra_arg": bool(supports_extra_arg),
            "supports_function_focus": supports_function_focus,
            "mode": mode,
        }
        return dict(self._focus_capability)

    def with_wp_function_scope(self, functions: Sequence[str]) -> "StageAVerifier":
        """Return a verifier scoped through Stage A's advertised interface.

        Native StageA.4.4 focus is preferred and receives one
        ``--focus-function`` option per requested function.  Older explicit
        ``--extra-arg`` pass-through remains a fallback.  Both routes carry the
        same Stage-E scope authority decoration; unadvertised focus is never
        synthesized.
        """
        names = sorted({str(x).strip() for x in functions if re.match(r"^[A-Za-z_]\w*$", str(x).strip())})
        if not names:
            return self
        scope = ",".join(names)
        capability = self._detect_focus_capability()
        native = bool(capability.get("supports_native_focus_function"))
        legacy = bool(capability.get("supports_extra_arg")) and not native
        supported = bool(native or legacy)
        extra = list(self.extra_args)
        cache_suffix = "unscoped_fallback"
        if native:
            for name in names:
                extra += ["--focus-function", name]
            cache_suffix = stable_id("a44_scope", scope, length=16).replace(":", "_")
        elif legacy:
            extra += ["--extra-arg=-wp-fct", f"--extra-arg={scope}"]
            cache_suffix = stable_id("wp_scope", scope, length=16).replace(":", "_")
        child = StageAVerifier(
            stage_a_path=self.stage_a_path,
            original_source_path=self.original_source_path,
            module_name=self.module_name,
            cache_dir=str(self.cache_dir / "focused" / cache_suffix),
            process_timeout=self.process_timeout,
            use_cache=self.use_cache,
            python_executable=self.python_executable,
            extra_args=extra,
            runtime_identity=self.runtime_identity,
            focus_capability=capability,
        )
        child.requested_wp_function_scope = names
        child.focus_mode = str(capability.get("mode", "UNSCOPED_SAFE_FALLBACK"))
        if supported:
            child.wp_function_scope = names
        return child

    def _decorate_scoped_report(self, report: Mapping[str, Any], execution: Mapping[str, Any]) -> Dict[str, Any]:
        value = dict(report)
        if not self.wp_function_scope:
            return value
        return_code = execution.get("return_code")
        execution_ok = bool(
            not execution.get("timed_out")
            and not execution.get("error")
            and (return_code is None or int(return_code) == 0)
        )
        scope_config_fingerprint = stable_id(
            "stage_e_scoped_config",
            self.runtime_dependency_fingerprint,
            self.module_name,
            list(self.extra_args),
            list(self.wp_function_scope),
            length=32,
        )
        proof_service = value.get("metadata", {}).get("proof_service", {}) if isinstance(value.get("metadata", {}), Mapping) else {}
        native_scope = proof_service.get("scope", {}) if isinstance(proof_service, Mapping) else {}
        direct_certification = proof_service.get("direct_certification", {}) if isinstance(proof_service, Mapping) else {}
        value["_stage_e_scoped_authority"] = {
            "policy_version": "NATIVE_A44_OR_EXPLICIT_WP_FCT_AUTHORITY_V3",
            "enabled": True,
            "wp_function_scope": list(self.wp_function_scope),
            "execution_ok": execution_ok,
            "report_materialized": bool(execution.get("report_materialized", True)),
            "stage_a_extra_args": list(self.extra_args),
            "focus_mode": self.focus_mode,
            "native_stage_a_scope": dict(native_scope) if isinstance(native_scope, Mapping) else {},
            "native_direct_certification": dict(direct_certification) if isinstance(direct_certification, Mapping) else {},
            "scope_config_fingerprint": scope_config_fingerprint,
        }
        return value

    def _runtime_dependency_snapshot(self) -> Dict[str, Any]:
        """Hash the Stage-A Python dependency surface advertised by --version.

        Candidate-cache soundness must not depend only on stage_a.py itself:
        verifier/settings/report-normalization modules can change while the
        entrypoint bytes stay constant.  Stage A.4.3 advertises those paths in
        its runtime identity; hash every advertised *_path file plus the actual
        entrypoint.  Unknown/missing paths remain explicit in the snapshot.
        """
        path_values = [self.stage_a_path]
        for key, value in sorted(self.runtime_identity.items()):
            if str(key).endswith("_path") and str(value or ""):
                path_values.append(str(value))
        records: List[Dict[str, Any]] = []
        seen = set()
        for raw in path_values:
            try:
                path = str(Path(raw).resolve())
            except Exception:
                path = str(raw)
            if path in seen:
                continue
            seen.add(path)
            is_file = Path(path).is_file()
            records.append({
                "path": path,
                "is_file": is_file,
                "sha256": sha256_file(path) if is_file else "",
            })
        return {
            "identity": dict(sorted((str(k), v) for k, v in self.runtime_identity.items() if not str(k).endswith("_path"))),
            "dependency_files": records,
        }

    def _cache_key(self, source_text: str, expected_config_fingerprint: str) -> str:
        return stable_id(
            "etrial",
            CACHE_POLICY_VERSION,
            sha256_text(source_text),
            self.original_source_sha256,
            self.module_name,
            self.stage_a_sha256,
            self.runtime_dependency_fingerprint,
            list(self.extra_args),
            expected_config_fingerprint,
            length=32,
        ).replace(":", "_")

    def _command(self, source_path: Path, report_path: Path) -> Sequence[str]:
        return [
            self.python_executable,
            self.stage_a_path,
            "--file", str(source_path),
            "--original-file", self.original_source_path,
            "--module", self.module_name,
            "--out", str(report_path),
            *self.extra_args,
        ]

    def verify_text(
        self,
        source_text: str,
        *,
        label: str,
        expected_config_fingerprint: str = "",
        force: bool = False,
        timeout_override: Optional[float] = None,
        heartbeat_callback: Optional[Callable[[Dict[str, Any]], None]] = None,
        heartbeat_interval_seconds: float = 15.0,
    ) -> TrialArtifact:
        key = self._cache_key(source_text, expected_config_fingerprint)
        work = self.cache_dir / key
        # Cache artifacts are canonical within a source/config-keyed directory.
        # E1.0 used label-dependent filenames here, which defeated cross-phase
        # cache reuse even though the directory key itself was identical.
        source_path = work / f"{self.module_name}.candidate.c"
        report_path = work / f"{self.module_name}.stageA.json"
        execution_path = work / "execution.json"
        work.mkdir(parents=True, exist_ok=True)

        if self.use_cache and not force and report_path.is_file() and execution_path.is_file():
            try:
                report = load_json(str(report_path))
                execution = load_json(str(execution_path))
                report = self._decorate_scoped_report(report, execution)
                cached_fp = str(report.get("config_fingerprint", "") or "")
                if (not expected_config_fingerprint or cached_fp == expected_config_fingerprint) and stage_a_report_usable(report):
                    execution = dict(execution)
                    origin_label = str(execution.get("label", ""))
                    execution["cache_hit"] = True
                    execution["cache_origin_label"] = origin_label
                    execution["label"] = label
                    execution["cache_reused_across_phase_label"] = bool(origin_label and origin_label != label)
                    execution["cache_origin_duration_seconds"] = float(execution.get("duration_seconds", 0.0) or 0.0)
                    # A cache hit consumed no verifier wall time in this run.
                    # Keep the historical producer duration separately so the
                    # performance report does not over-count cached trials.
                    execution["duration_seconds"] = 0.0
                    execution["stage_a_runtime_dependency_fingerprint"] = self.runtime_dependency_fingerprint
                    execution["stage_a_extra_args"] = list(self.extra_args)
                    execution["wp_function_scope"] = list(self.wp_function_scope)
                    execution["focused_verification"] = bool(self.wp_function_scope)
                    execution["requested_wp_function_scope"] = list(self.requested_wp_function_scope)
                    execution["focus_mode"] = self.focus_mode
                    execution["focus_capability"] = dict(self._focus_capability)
                    execution["report_usable"] = stage_a_report_usable(report)
                    execution["scoped_authority_usable"] = stage_a_scoped_report_usable(report) if self.wp_function_scope else False
                    return TrialArtifact(report, str(source_path), str(report_path), execution)
            except Exception:
                pass

        atomic_write_text(str(source_path), source_text)
        command = list(self._command(source_path, report_path))
        started = time.monotonic()
        stdout = ""
        stderr = ""
        returncode = None
        timed_out = False
        error = ""
        timeout_seconds = float(self.process_timeout)
        if timeout_override is not None:
            try:
                timeout_seconds = min(timeout_seconds, max(1.0, float(timeout_override)))
            except (TypeError, ValueError):
                timeout_seconds = float(self.process_timeout)
        heartbeat_interval = max(1.0, float(heartbeat_interval_seconds or 15.0))
        process: Optional[subprocess.Popen] = None
        try:
            popen_kwargs: Dict[str, Any] = {
                "text": True,
                "stdout": subprocess.PIPE,
                "stderr": subprocess.PIPE,
            }
            if os.name != "nt":
                # Stage A launches Frama-C/prover children.  A dedicated process
                # group lets Stage E terminate the complete trial tree when the
                # module-level E3 wall budget or per-trial timeout is reached.
                popen_kwargs["start_new_session"] = True
            process = subprocess.Popen(command, **popen_kwargs)
            deadline = started + timeout_seconds
            while True:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise subprocess.TimeoutExpired(command, timeout_seconds)
                try:
                    stdout, stderr = process.communicate(timeout=min(heartbeat_interval, remaining))
                    returncode = process.returncode
                    break
                except subprocess.TimeoutExpired:
                    if heartbeat_callback is not None:
                        try:
                            heartbeat_callback({
                                "label": label,
                                "elapsed_seconds": time.monotonic() - started,
                                "timeout_seconds": timeout_seconds,
                                "pid": process.pid,
                            })
                        except Exception:
                            # Progress reporting is observability only; it must
                            # never influence verifier semantics.
                            pass
        except subprocess.TimeoutExpired:
            timed_out = True
            error = f"Stage-A verification exceeded {timeout_seconds:.1f}s"
            if process is not None and process.poll() is None:
                try:
                    if os.name != "nt":
                        os.killpg(process.pid, signal.SIGTERM)
                    else:
                        process.terminate()
                    try:
                        process.wait(timeout=2.0)
                    except subprocess.TimeoutExpired:
                        if os.name != "nt":
                            os.killpg(process.pid, signal.SIGKILL)
                        else:
                            process.kill()
                except (OSError, ProcessLookupError):
                    pass
                try:
                    tail_out, tail_err = process.communicate(timeout=2.0)
                    stdout = tail_out or stdout
                    stderr = tail_err or stderr
                except Exception:
                    pass
        except OSError as exc:
            error = f"{type(exc).__name__}: {exc}"
            if process is not None and process.poll() is None:
                try:
                    process.kill()
                except OSError:
                    pass

        duration = time.monotonic() - started
        report: Dict[str, Any] = {}
        parse_error = ""
        if report_path.is_file():
            try:
                report = load_json(str(report_path))
            except Exception as exc:
                parse_error = f"{type(exc).__name__}: {exc}"
        if not report:
            report = {
                "schema_version": "",
                "module_name": self.module_name,
                "run_status": "TOOL_ERROR" if not timed_out else "PROCESS_TIMEOUT",
                "goals": [],
                "diagnostics": [{
                    "category": "STAGE_E_STAGE_A_EXECUTION_FAILURE",
                    "severity": "error",
                    "message": error or parse_error or "Stage A did not produce a readable report.",
                }],
                "summary": {
                    "goal_accounting_complete": False,
                    "smoke_assessment_complete": False,
                },
            }

        execution = {
            "label": label,
            "command": command,
            "return_code": returncode,
            "timed_out": timed_out,
            "error": error or parse_error,
            "duration_seconds": duration,
            "timeout_seconds": timeout_seconds,
            "stdout_tail": stdout[-6000:],
            "stderr_tail": stderr[-6000:],
            "cache_hit": False,
            "source_sha256": sha256_text(source_text),
            "stage_a_entrypoint_sha256": self.stage_a_sha256,
            "stage_a_runtime_dependency_fingerprint": self.runtime_dependency_fingerprint,
            "stage_a_runtime_dependency_snapshot": self.runtime_dependency_snapshot,
            "report_materialized": report_path.is_file(),
            "report_usable": False,
            "report_config_fingerprint": str(report.get("config_fingerprint", "") or ""),
            "stage_a_extra_args": list(self.extra_args),
            "wp_function_scope": list(self.wp_function_scope),
            "focused_verification": bool(self.wp_function_scope),
            "requested_wp_function_scope": list(self.requested_wp_function_scope),
            "focus_mode": self.focus_mode,
            "focus_capability": dict(self._focus_capability),
        }
        report = self._decorate_scoped_report(report, execution)
        execution["report_usable"] = stage_a_report_usable(report)
        execution["scoped_authority_usable"] = stage_a_scoped_report_usable(report) if self.wp_function_scope else False
        atomic_write_json(str(execution_path), execution, compact=False)
        return TrialArtifact(report, str(source_path), str(report_path), execution)


class BaselineSession:
    """Own the E0 baseline and auto-refresh it on a real config mismatch."""

    def __init__(
        self,
        *,
        verifier: StageAVerifier,
        source_text: str,
        provided_report: Mapping[str, Any],
        baseline_mode: str = "auto",
    ) -> None:
        self.verifier = verifier
        self.source_text = source_text
        self.provided_report = dict(provided_report)
        self.baseline_mode = baseline_mode
        self.report: Dict[str, Any] = {}
        self.origin = ""
        self.execution: Dict[str, Any] = {}
        self.refreshed_after_mismatch = False
        self._initialize()

    def _provided_source_match_basis(self) -> str:
        report_sha = str(self.provided_report.get("source_sha256", "") or "")
        if report_sha and report_sha == self.verifier.original_source_sha256:
            return "RAW_BYTES"
        if report_sha and report_sha == self.verifier.original_source_text_sha256:
            return "NORMALIZED_TEXT"
        return ""

    def _provided_reusable(self) -> bool:
        report = self.provided_report
        impl = report_impl(report)
        return bool(
            str(report.get("schema_version", "")) in SUPPORTED_STAGE_A_SCHEMAS
            and str(impl.get("pipeline_id", "")) in SUPPORTED_STAGE_A_PIPELINES
            and bool(self._provided_source_match_basis())
            and stage_a_report_usable(report)
        )

    def _initialize(self) -> None:
        mode = self.baseline_mode.lower()
        if mode not in {"auto", "reuse", "refresh"}:
            raise ValueError(f"unsupported baseline mode: {self.baseline_mode}")
        if mode == "refresh" or (mode == "auto" and not self._provided_reusable()):
            self.refresh(reason="BASELINE_MODE_REFRESH" if mode == "refresh" else "PROVIDED_BASELINE_NOT_REUSABLE")
            return
        if not self._provided_reusable():
            raise ValueError("--baseline-mode reuse requested but provided Stage-A baseline is not reusable")
        self.report = dict(self.provided_report)
        self.origin = "REUSED_STAGE_A_REPORT"
        self.execution = {
            "cache_hit": True,
            "reused_existing_report": True,
            "reason": "Provided Stage-A report passed source/schema/materialization gates.",
            "source_match_basis": self._provided_source_match_basis(),
            "original_source_raw_sha256": self.verifier.original_source_sha256,
            "original_source_text_sha256": self.verifier.original_source_text_sha256,
        }

    def refresh(self, *, reason: str) -> None:
        artifact = self.verifier.verify_text(
            self.source_text,
            label="e0_baseline",
            expected_config_fingerprint="",
            force=True,
        )
        if not stage_a_report_usable(artifact.report):
            raise RuntimeError("Fresh E0 Stage-A baseline is not usable")
        self.report = dict(artifact.report)
        self.origin = "REFRESHED_STAGE_A_BASELINE"
        self.execution = dict(artifact.execution)
        self.execution["refresh_reason"] = reason


    def synchronize_current_configuration(self) -> None:
        """Resolve AUTO baseline config before lazy E1/E3 consumes it.

        E1.7 may intentionally execute no standalone candidate trial.  The old
        AUTO logic discovered a settings/config-fingerprint mismatch on the
        first candidate, which would be too late after E0/E2 were materialized.
        Probe the original source once (cacheable) and adopt that report directly
        if the current Stage-A configuration differs.
        """
        if self.baseline_mode.lower() != "auto" or self.origin != "REUSED_STAGE_A_REPORT":
            return
        artifact = self.verifier.verify_text(
            self.source_text,
            label="e0_config_probe",
            expected_config_fingerprint=self.config_fingerprint,
        )
        if not stage_a_report_usable(artifact.report):
            raise RuntimeError("AUTO E0 configuration probe produced an unusable Stage-A report")
        candidate_fp = str(artifact.report.get("config_fingerprint", "") or "")
        if self.config_fingerprint and candidate_fp and candidate_fp != self.config_fingerprint:
            self.report = dict(artifact.report)
            self.origin = "REFRESHED_STAGE_A_BASELINE"
            self.execution = dict(artifact.execution)
            self.execution["refresh_reason"] = "E0_CONFIG_PROBE_FINGERPRINT_MISMATCH"
            self.refreshed_after_mismatch = True
        else:
            self.execution = dict(self.execution)
            self.execution["config_probe"] = {
                "performed": True,
                "cache_hit": bool(artifact.execution.get("cache_hit", False)),
                "duration_seconds": float(artifact.execution.get("duration_seconds", 0.0) or 0.0),
                "report_config_fingerprint": candidate_fp,
                "matched_provided_baseline": bool(not self.config_fingerprint or candidate_fp == self.config_fingerprint),
            }

    @property
    def config_fingerprint(self) -> str:
        return str(self.report.get("config_fingerprint", "") or "")

    def verify_candidate(
        self,
        source_text: str,
        *,
        label: str,
        timeout_override: Optional[float] = None,
        heartbeat_callback: Optional[Callable[[Dict[str, Any]], None]] = None,
        heartbeat_interval_seconds: float = 15.0,
    ) -> TrialArtifact:
        artifact = self.verifier.verify_text(
            source_text,
            label=label,
            expected_config_fingerprint=self.config_fingerprint,
            timeout_override=timeout_override,
            heartbeat_callback=heartbeat_callback,
            heartbeat_interval_seconds=heartbeat_interval_seconds,
        )
        candidate_fp = str(artifact.report.get("config_fingerprint", "") or "")
        if (
            self.baseline_mode.lower() == "auto"
            and self.origin == "REUSED_STAGE_A_REPORT"
            and self.config_fingerprint
            and candidate_fp
            and candidate_fp != self.config_fingerprint
            and not self.refreshed_after_mismatch
        ):
            # Settings may have changed without changing the Stage-A source file.
            # Refresh exactly once; the just-generated candidate report already
            # used the current verifier configuration and can be compared to it.
            self.refresh(reason="CANDIDATE_CONFIG_FINGERPRINT_MISMATCH")
            self.refreshed_after_mismatch = True
        return artifact


def probe_stage_a(stage_a_path: str, python_executable: str = "") -> Dict[str, Any]:
    command = [python_executable or sys.executable, str(Path(stage_a_path).resolve()), "--version"]
    try:
        completed = subprocess.run(command, text=True, capture_output=True, timeout=30, check=False)
        payload: Dict[str, Any] = {}
        if completed.returncode == 0:
            try:
                payload = json.loads(completed.stdout)
            except Exception:
                payload = {}
        return {
            "command": command,
            "return_code": completed.returncode,
            "identity": payload,
            "stdout_tail": (completed.stdout or "")[-4000:],
            "stderr_tail": (completed.stderr or "")[-4000:],
        }
    except Exception as exc:
        return {
            "command": command,
            "return_code": None,
            "identity": {},
            "error": f"{type(exc).__name__}: {exc}",
        }


class MaterializedBaselineSession:
    """Stage-A baseline session for an internally materialized D baseline.

    Unlike ``BaselineSession`` this session is intentionally not tied to the raw
    original-source hash.  Stage E reconstructs D from original C + Stage-D JSON
    and needs that reconstructed text to be the comparison baseline.  The
    verifier still receives ``--original-file`` for source mapping, but the
    cached baseline report is keyed by the materialized D source bytes.
    """

    def __init__(
        self,
        *,
        verifier: StageAVerifier,
        source_text: str,
        baseline_mode: str = "auto",
        label: str = "stage_d_baseline",
        timeout_override: Optional[float] = None,
    ) -> None:
        self.verifier = verifier
        self.source_text = source_text
        self.baseline_mode = str(baseline_mode or "auto").lower()
        self.label = label
        self.timeout_override = timeout_override
        self.report: Dict[str, Any] = {}
        self.execution: Dict[str, Any] = {}
        self.origin = ""
        self._initialize()

    def _initialize(self) -> None:
        if self.baseline_mode not in {"auto", "reuse", "refresh"}:
            raise ValueError(f"unsupported baseline mode: {self.baseline_mode}")
        artifact = self.verifier.verify_text(
            self.source_text,
            label=self.label,
            expected_config_fingerprint="",
            force=(self.baseline_mode == "refresh"),
            timeout_override=self.timeout_override,
        )
        baseline_usable = (
            stage_a_scoped_report_usable(artifact.report)
            if self.verifier.wp_function_scope
            else stage_a_report_usable(artifact.report)
        )
        if not baseline_usable:
            scoped_meta = as_mapping(artifact.report.get("_stage_e_scoped_authority"))
            diagnostics = [
                {
                    "category": str(x.get("category", "")),
                    "severity": str(x.get("severity", "")),
                    "message": str(x.get("message", ""))[:280],
                }
                for x in as_list(artifact.report.get("diagnostics"))[:4]
                if isinstance(x, Mapping)
            ]
            detail = {
                "run_status": str(artifact.report.get("run_status", "")),
                "config_fingerprint": str(artifact.report.get("config_fingerprint", "") or ""),
                "scoped_authority": dict(scoped_meta),
                "execution": {
                    "return_code": artifact.execution.get("return_code"),
                    "timed_out": bool(artifact.execution.get("timed_out")),
                    "error": str(artifact.execution.get("error", "")),
                    "report_materialized": bool(artifact.execution.get("report_materialized", False)),
                },
                "diagnostics": diagnostics,
            }
            raise RuntimeError(
                "Materialized Stage-D baseline Stage-A report is not usable: "
                + json.dumps(detail, ensure_ascii=False, sort_keys=True)
            )
        self.report = dict(artifact.report)
        self.execution = dict(artifact.execution)
        self.origin = "MATERIALIZED_STAGE_D_BASELINE"
        self.execution["baseline_mode"] = self.baseline_mode

    @property
    def config_fingerprint(self) -> str:
        return str(self.report.get("config_fingerprint", "") or "")

    def verify_candidate(
        self,
        source_text: str,
        *,
        label: str,
        timeout_override: Optional[float] = None,
        heartbeat_callback: Optional[Callable[[Dict[str, Any]], None]] = None,
        heartbeat_interval_seconds: float = 15.0,
    ) -> TrialArtifact:
        return self.verifier.verify_text(
            source_text,
            label=label,
            expected_config_fingerprint=self.config_fingerprint,
            timeout_override=timeout_override,
            heartbeat_callback=heartbeat_callback,
            heartbeat_interval_seconds=heartbeat_interval_seconds,
        )

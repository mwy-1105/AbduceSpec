"""Fail-closed Frama-C/WP integration for SpecSyn and AbduceSpec.

Stage A.4.4 preserves the performance-oriented V4 acquisition pipeline and adds scoped certification, stable proof identities, structured diagnostics and bounded adaptive proof rescue.  It scans the
translation unit once, balances source functions across parallel ``-wp-fct``
shards, validates every shard against its own scheduled-goal count, and merges
unique authoritative WP JSON goals.  The expensive whole-program generation
inventory pass and repeated Report-plugin runs are intentionally removed.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import gc
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import tempfile
import threading
import time
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

import settings
from framac_report import enrich_json_goals_from_report, parse_report_text, parse_wp_json_report
from obligations import (
    GoalVerdict,
    ProofGoal,
    RunStatus,
    VerificationDiagnostic,
    VerificationReport,
    config_fingerprint,
    source_fingerprint,
)
from source_map import SourceMap
from stage_a_build import (
    IMPLEMENTATION_REVISION, PIPELINE_ID, SCHEMA_VERSION,
    PROOF_SERVICE_POLICY_VERSION, GOAL_IDENTITY_POLICY_VERSION,
    PROOF_BUDGET_POLICY_VERSION, DIAGNOSTIC_POLICY_VERSION,
    PROOF_DEMAND_COVERAGE_POLICY_VERSION,
)

STAGE_A_IMPLEMENTATION_REVISION = IMPLEMENTATION_REVISION

from stage_a_sharding import (
    ProofShard,
    discover_function_definitions,
    merge_elementary_goals,
    merge_report_properties,
    plan_balanced_source_shards,
    plan_inventory_shards,
    plan_heavy_property_shards,
    should_shard_source,
    split_property_shard,
    split_shard,
    split_source_shard,
)

try:
    from utils import my_logging_context, read_file_as_str
except ImportError:  # standalone parser/diff tests
    def read_file_as_str(filepath: str) -> str:
        return Path(filepath).read_text(encoding="utf-8")

    def my_logging_context(messages: List[Dict[str, str]], lastOnly: bool = True) -> None:
        selected = messages[-1:] if lastOnly else messages
        for message in selected:
            print(f"{message.get('role', 'log')}:\n{message.get('content', '')}")


_CAPABILITY_CACHE: Dict[str, Dict[str, Any]] = {}


def _setting(name: str, default: Any) -> Any:
    return getattr(settings, name, default)


def _sanitize_module_name(module_name: str) -> str:
    value = re.sub(r"[^A-Za-z0-9_.-]+", "_", module_name or "module")
    return value or "module"


def _as_int(value: Any) -> Optional[int]:
    try:
        return int(value)
    except (TypeError, ValueError):
        return None


def _split_provers(provers: Optional[Sequence[str] | str]) -> List[str]:
    if provers is None:
        configured = _setting("WP_PROVERS", [])
        if isinstance(configured, str):
            provers = configured
        else:
            return [str(item).strip() for item in configured if str(item).strip()]
    if isinstance(provers, str):
        return [item.strip() for item in provers.split(",") if item.strip()]
    return [str(item).strip() for item in provers if str(item).strip()]


def _get_capabilities(framac_bin: str) -> Dict[str, Any]:
    cached = _CAPABILITY_CACHE.get(framac_bin)
    if cached is not None:
        result = dict(cached)
        result["cache_hit"] = True
        result["cache_source"] = "MEMORY"
        return result

    resolved = shutil.which(framac_bin) or framac_bin
    try:
        stat = Path(resolved).stat()
        executable_stamp = {
            "path": str(Path(resolved).resolve()),
            "mtime_ns": stat.st_mtime_ns,
            "size": stat.st_size,
        }
    except OSError:
        executable_stamp = {"path": str(resolved), "mtime_ns": None, "size": None}
    cache_key = source_fingerprint(json.dumps(executable_stamp, sort_keys=True))
    cache_root = Path(str(_setting("STAGE_A_CACHE_DIR", ".abducespec_cache/stageA"))).expanduser().resolve()
    cache_file = cache_root / "capabilities" / f"{cache_key}.json"
    try:
        if cache_file.exists():
            disk = json.loads(cache_file.read_text(encoding="utf-8"))
            if isinstance(disk, dict):
                disk["cache_hit"] = True
                disk["cache_source"] = "DISK"
                _CAPABILITY_CACHE[framac_bin] = dict(disk)
                return disk
    except (OSError, ValueError, TypeError):
        pass

    result: Dict[str, Any] = {
        "available": False,
        "version": "",
        "wp_report_json": False,
        "wp_smoke_tests": False,
        "wp_gen": False,
        "wp_fct": False,
        "wp_prop": False,
        "wp_rte": False,
        "help": "",
    }
    try:
        version_proc = subprocess.run(
            [framac_bin, "-version"], capture_output=True, text=True, timeout=15, check=False
        )
        result["version"] = (version_proc.stdout or version_proc.stderr).strip()
        help_proc = subprocess.run(
            [framac_bin, "-wp-help"], capture_output=True, text=True, timeout=20, check=False
        )
        help_text = (help_proc.stdout or "") + "\n" + (help_proc.stderr or "")
        result["help"] = help_text
        result["available"] = version_proc.returncode == 0 or help_proc.returncode == 0
        result["wp_report_json"] = "-wp-report-json" in help_text
        result["wp_smoke_tests"] = "-wp-smoke-tests" in help_text
        result["wp_gen"] = "-wp-gen" in help_text
        result["wp_fct"] = "-wp-fct" in help_text
        result["wp_prop"] = "-wp-prop" in help_text
        # -wp-rte may be documented in the general help rather than -wp-help.
        result["wp_rte"] = "-wp-rte" in help_text
    except (OSError, subprocess.SubprocessError):
        pass
    result["cache_hit"] = False
    result["cache_source"] = "PROBE"
    _CAPABILITY_CACHE[framac_bin] = dict(result)
    try:
        cache_file.parent.mkdir(parents=True, exist_ok=True)
        cache_file.write_text(json.dumps(result, ensure_ascii=False, indent=2), encoding="utf-8")
    except OSError:
        pass
    return result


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


def _run_process(command: Sequence[str], timeout: int, cwd: Path) -> Dict[str, Any]:
    started = time.monotonic()
    process: Optional[subprocess.Popen[str]] = None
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
        stdout, stderr = process.communicate(timeout=max(1, int(timeout)))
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


def _annotation_subtype(line: str) -> str:
    """Best-effort operational subtype for Frama-C annotation diagnostics.

    The subtype is diagnostic metadata only; it never weakens the fail-closed
    ANNOTATION_ERROR run status.
    """
    lower = str(line or "").lower()
    if any(token in lower for token in (
        "unbound logic variable", "unbound variable", "unknown identifier",
        "unknown logic", "unbound identifier", "undeclared identifier",
    )):
        return "UNKNOWN_IDENTIFIER"
    if "\\old" in lower or " old " in f" {lower} ":
        if any(token in lower for token in ("invalid", "forbidden", "not allowed", "label")):
            return "INVALID_OLD_CONTEXT"
    if "label" in lower and any(token in lower for token in ("unknown", "invalid", "not found", "unbound")):
        return "INVALID_LABEL"
    if any(token in lower for token in ("pointer", "valid_read", "valid(")) and any(
        token in lower for token in ("type", "expected", "incompatible", "invalid")
    ):
        return "POINTER_TYPE_ERROR"
    if any(token in lower for token in (
        "type error", "incompatible type", "expected type", "has type",
        "invalid operands", "cannot coerce", "cannot cast", "logic type",
    )):
        return "LOGIC_TYPE_ERROR"
    if any(token in lower for token in ("parse error", "syntax error", "unexpected token")):
        return "ACSL_SYNTAX_ERROR"
    return "GENERIC_ANNOTATION_ERROR"


def _diagnostics_from_output(output: str, module_name: str) -> List[VerificationDiagnostic]:
    diagnostics: List[VerificationDiagnostic] = []
    for line in output.splitlines():
        lower = line.lower()
        file_name = ""
        line_number: Optional[int] = None
        column_number: Optional[int] = None
        location = re.search(
            r"(?P<file>[^:\s][^:]*):(?P<line>\d+)(?::(?P<column>\d+))?:",
            line,
        )
        if location:
            file_name = location.group("file").strip()
            line_number = _as_int(location.group("line"))
            column_number = _as_int(location.group("column"))
        if "syntax error" in lower or "before or at token:" in lower:
            diagnostics.append(VerificationDiagnostic(
                category="SYNTAX_ERROR", message=line.strip(), severity="fatal",
                file=file_name or f"{module_name}.c", line=line_number,
                column=column_number, subtype="C_OR_ACSL_PARSE_ERROR", raw=line,
            ))
        elif (
            "[kernel:annot-error]" in lower
            or "ignoring logic specification" in lower
            or "ignoring loop annotation" in lower
        ):
            diagnostics.append(VerificationDiagnostic(
                category="ANNOTATION_ERROR", message=line.strip(), severity="fatal",
                file=file_name, line=line_number, column=column_number,
                subtype=_annotation_subtype(line), raw=line,
            ))
        elif any(token in lower for token in (
            "user error:", "fatal error:", "plugin aborted", "[kernel] failure:",
            "uncaught exception", "assertion failed",
        )):
            diagnostics.append(VerificationDiagnostic(
                category="ABORT", message=line.strip(), severity="fatal",
                file=file_name, line=line_number, column=column_number,
                subtype="TOOL_ABORT", raw=line,
            ))
    # Preserve smoke failures that were already emitted before a process-level
    # timeout.  They are provisional diagnostics only: without complete WP JSON
    # they must not be promoted to authoritative goals.
    smoke_pattern = re.compile(
        r"\[wp\]\s+\[Failed\][^\n]*?\b(?P<goal>[A-Za-z0-9_.:-]*wp_smoke[A-Za-z0-9_.:-]*)[^\n]*"
        r"(?:\n\[wp\]\s+(?P<file>[^:\n]+):(?P<line>\d+):\s+Warning:\s+Failed smoke-test)?",
        re.IGNORECASE,
    )
    for match in smoke_pattern.finditer(output):
        goal_id = match.group("goal") or ""
        file_name = (match.group("file") or "").strip()
        line_number = _as_int(match.group("line"))
        diagnostics.append(VerificationDiagnostic(
            category="SMOKE_TEST_FAILURE_OBSERVED",
            severity="error",
            message=(
                "WP emitted a failed smoke-test before the run completed. "
                f"This is provisional until authoritative WP JSON is available: {goal_id}"
            ),
            file=file_name,
            line=line_number,
            subtype="PROVISIONAL_SMOKE_FAILURE",
            raw=match.group(0),
        ))

    unique: List[VerificationDiagnostic] = []
    seen = set()
    for diagnostic in diagnostics:
        key = (
            diagnostic.category, diagnostic.subtype, diagnostic.message,
            diagnostic.file, diagnostic.line, diagnostic.column,
        )
        if key not in seen:
            seen.add(key)
            unique.append(diagnostic)
    return unique

def _soundness_assessment(output: str, *, require_rte_guards: bool) -> Tuple[List[VerificationDiagnostic], Dict[str, Any]]:
    """Aggregate warnings that affect the interpretation of WP results."""
    hazards: List[Dict[str, Any]] = []
    diagnostics: List[VerificationDiagnostic] = []

    union_pattern = re.compile(
        r"\[wp:union\]\s+(?P<file>[^:\n]+):(?P<line>\d+):\s+Warning:\s*\n"
        r"\s*Accessing union fields with WP might be unsound",
        re.IGNORECASE,
    )
    union_locations = sorted({
        (match.group("file").strip(), int(match.group("line")))
        for match in union_pattern.finditer(output)
    })
    if union_locations:
        hazard = {
            "category": "WP_UNION_MODEL_UNSOUND",
            "blocking": True,
            "count": len(union_locations),
            "examples": [f"{file}:{line}" for file, line in union_locations[:20]],
            "message": "Frama-C/WP explicitly warns that accessed union fields may be modeled unsoundly.",
        }
        hazards.append(hazard)
        diagnostics.append(VerificationDiagnostic(
            category=hazard["category"], severity="soundness",
            message=f"{hazard['message']} Unique warned locations: {len(union_locations)}.",
            file=union_locations[0][0], line=union_locations[0][1],
            raw="\n".join(hazard["examples"]),
        ))

    builtin_pattern = re.compile(
        r"(?P<file>[^:\n]+):(?P<line>\d+):\s+Warning:\s+Builtin\s+(?P<builtin>\\[^\s]+)\s+not defined",
        re.IGNORECASE,
    )
    undefined_builtins = sorted({
        (
            re.sub(r"^\[[^]]+\]\s*", "", match.group("file").strip()),
            int(match.group("line")),
            match.group("builtin"),
        )
        for match in builtin_pattern.finditer(output)
    })
    if undefined_builtins:
        hazard = {
            "category": "WP_UNDEFINED_LOGIC_BUILTIN",
            "blocking": True,
            "count": len(undefined_builtins),
            "examples": [f"{file}:{line}:{builtin}" for file, line, builtin in undefined_builtins[:20]],
            "message": "A logic builtin used by the analyzed specifications is not defined by WP.",
        }
        hazards.append(hazard)
        file, line, _ = undefined_builtins[0]
        diagnostics.append(VerificationDiagnostic(
            category=hazard["category"], severity="soundness",
            message=f"{hazard['message']} Unique instances: {len(undefined_builtins)}.",
            file=file, line=line, raw="\n".join(hazard["examples"]),
        ))

    generic_unsound = sorted({line.strip() for line in output.splitlines() if "unsound" in line.lower()})
    known_union_lines = {"Accessing union fields with WP might be unsound.", "Please refer to WP manual."}
    generic_unsound = [line for line in generic_unsound if line not in known_union_lines and "[wp:union]" not in line]
    if generic_unsound:
        hazard = {
            "category": "WP_GENERIC_UNSOUNDNESS_WARNING",
            "blocking": True,
            "count": len(generic_unsound),
            "examples": generic_unsound[:20],
            "message": "Frama-C emitted an additional warning containing the term 'unsound'.",
        }
        hazards.append(hazard)
        diagnostics.append(VerificationDiagnostic(
            category=hazard["category"], severity="soundness",
            message=f"{hazard['message']} Unique messages: {len(generic_unsound)}.",
            raw="\n".join(hazard["examples"]),
        ))

    missing_rte = "Missing RTE guards" in output
    if missing_rte:
        hazard = {
            "category": "RTE_COVERAGE_MISSING",
            "blocking": bool(require_rte_guards),
            "count": 1,
            "examples": ["[wp] Warning: Missing RTE guards"],
            "message": "Runtime-error guards were not included in this WP run.",
        }
        hazards.append(hazard)
        diagnostics.append(VerificationDiagnostic(
            category=hazard["category"],
            severity="soundness" if require_rte_guards else "warning",
            message=(hazard["message"] + (
                " The configured certification profile requires them."
                if require_rte_guards else
                " Functional proof comparison remains available, but this is not an RTE-safety certificate."
            )),
            raw=hazard["examples"][0],
        ))

    blocking = [hazard for hazard in hazards if hazard.get("blocking")]
    return diagnostics, {
        "num_hazards": len(hazards),
        "hazards": hazards,
        "blocking_hazards": blocking,
        "rte_guards_required": bool(require_rte_guards),
        "rte_guards_present": not missing_rte,
        "certification_soundness_clear": not blocking,
    }


def _dedupe_diagnostics(items: Iterable[VerificationDiagnostic]) -> List[VerificationDiagnostic]:
    result: List[VerificationDiagnostic] = []
    seen = set()
    for item in items:
        key = (item.category, item.subtype, item.severity, item.message, item.file, item.line, item.column)
        if key not in seen:
            seen.add(key)
            result.append(item)
    return result


def _retryable_non_smoke_goals(
    goals: Sequence[ProofGoal], verdicts: Sequence[str], *, limit: int | None = None,
) -> List[ProofGoal]:
    wanted = {str(value).upper() for value in verdicts}
    result = [
        goal for goal in goals
        if not goal.smoke and str(goal.verdict).upper() in wanted
    ]
    if limit is not None and len(result) > int(limit):
        return []
    return result


def _goal_retry_key(goal: ProofGoal) -> str:
    return str(goal.goal_id or goal.stable_signature or goal.semantic_signature or goal.relaxed_signature)


def _retry_improves(original: Sequence[ProofGoal], retry: Sequence[ProofGoal], retry_verdicts: Sequence[str]) -> Tuple[bool, int]:
    """Accept a deterministic rerun only when it improves proof information.

    A retry may never replace a previously VALID goal with a non-VALID one.  It
    is considered useful when it proves at least one previously inconclusive
    goal or turns an inconclusive result into an explicit INVALID result.
    """
    before = {_goal_retry_key(goal): goal for goal in original if _goal_retry_key(goal)}
    after = {_goal_retry_key(goal): goal for goal in retry if _goal_retry_key(goal)}
    if not before or set(before) != set(after):
        return False, 0
    retryable = {str(value).upper() for value in retry_verdicts}
    rescued = 0
    for key, old in before.items():
        new = after[key]
        if old.is_valid and not new.is_valid:
            return False, 0
        if str(old.verdict).upper() in retryable and str(new.verdict).upper() not in retryable:
            rescued += 1
    return rescued > 0, rescued


def _merge_retry_improvements(
    original: Sequence[ProofGoal], retry: Sequence[ProofGoal], retry_verdicts: Sequence[str],
) -> Tuple[List[ProofGoal], int]:
    """Merge a narrower deterministic retry into a complete original shard."""
    merged = list(original)
    retryable = {str(value).upper() for value in retry_verdicts}
    indices: Dict[str, Dict[str, List[int]]] = {
        "goal_id": {}, "stable_signature": {}, "semantic_signature": {}, "relaxed_signature": {},
    }
    for index, goal in enumerate(merged):
        for field in indices:
            value = str(getattr(goal, field, "") or "")
            if value:
                indices[field].setdefault(value, []).append(index)
    rescued = 0
    for new in retry:
        matched: Optional[int] = None
        for field in ("goal_id", "stable_signature", "semantic_signature", "relaxed_signature"):
            value = str(getattr(new, field, "") or "")
            candidates = indices[field].get(value, []) if value else []
            if len(candidates) == 1:
                matched = candidates[0]
                break
        if matched is None:
            continue
        old = merged[matched]
        if old.is_valid and not new.is_valid:
            continue
        if str(old.verdict).upper() in retryable and str(new.verdict).upper() not in retryable:
            merged[matched] = new
            rescued += 1
    return merged, rescued


def _direct_certification_summary(
    goals: Sequence[ProofGoal],
    *,
    focused_scope: bool,
    scope_complete: bool,
    scope_mode: str,
) -> Dict[str, Any]:
    """Summarize the requested focused proof scope without redefining WP truth.

    This record is a convenience interface for Stage-E-like callers.  It never
    upgrades UNKNOWN/TIMEOUT/FAILED into success and it is deliberately absent
    from normal proof-demand semantics.  Composition/regression remains the job
    of before/after report comparison (``obligation_diff.py``).
    """
    if not focused_scope:
        return {
            "applicable": False,
            "scope_mode": scope_mode,
            "status": "NOT_APPLICABLE",
        }
    non_smoke = [goal for goal in goals if not goal.smoke]
    valid = [goal for goal in non_smoke if goal.is_valid]
    invalid = [goal for goal in non_smoke if goal.verdict == GoalVerdict.INVALID.value]
    inconclusive = [
        goal for goal in non_smoke
        if goal.proof_outcome.startswith("INCONCLUSIVE_") or goal.proof_outcome == "NO_RESULT"
    ]
    if not scope_complete:
        status = "INCOMPLETE_SCOPE"
    elif not non_smoke:
        status = "NO_GOALS"
    elif len(valid) == len(non_smoke):
        status = "CERTIFIED"
    elif invalid:
        status = "EXPLICIT_INVALID"
    else:
        status = "INCONCLUSIVE"
    return {
        "applicable": True,
        "scope_mode": scope_mode,
        "scope_complete": bool(scope_complete),
        "status": status,
        "num_target_goals": len(non_smoke),
        "num_valid": len(valid),
        "num_explicit_invalid": len(invalid),
        "num_inconclusive": len(inconclusive),
        "target_goal_ids": [goal.goal_id for goal in non_smoke],
        "target_stable_signatures": [goal.stable_signature for goal in non_smoke if goal.stable_signature],
    }


def _proof_demand_coverage(
    function_names: Sequence[str],
    goals: Sequence[ProofGoal],
    *,
    full_translation_unit_coverage: bool,
    scope_mode: str,
) -> Dict[str, Any]:
    ordered_functions = sorted({str(name) for name in function_names if str(name)})
    non_smoke = [goal for goal in goals if not goal.smoke]
    counts: Dict[str, int] = {name: 0 for name in ordered_functions}
    kinds: Dict[str, Dict[str, int]] = {name: {} for name in ordered_functions}
    unscoped = 0
    for goal in non_smoke:
        fn = str(goal.function or "")
        if fn in counts:
            counts[fn] += 1
            bucket = kinds[fn]
            bucket[goal.kind] = bucket.get(goal.kind, 0) + 1
        else:
            unscoped += 1
    with_goals = [name for name in ordered_functions if counts.get(name, 0) > 0]
    without_goals = [name for name in ordered_functions if counts.get(name, 0) == 0]
    denominator = len(ordered_functions)
    return {
        "policy_version": PROOF_DEMAND_COVERAGE_POLICY_VERSION,
        "scope_mode": scope_mode,
        "full_translation_unit_coverage": bool(full_translation_unit_coverage),
        "num_scope_functions": denominator,
        "num_functions_with_non_smoke_goals": len(with_goals),
        "num_functions_without_non_smoke_goals": len(without_goals),
        "function_coverage_ratio": (len(with_goals) / denominator) if denominator else None,
        "goal_channel_density": (len(non_smoke) / denominator) if denominator else None,
        "num_unscoped_non_smoke_goals": unscoped,
        "functions_with_non_smoke_goals": with_goals,
        "functions_without_non_smoke_goals": without_goals,
        "non_smoke_goal_counts_by_function": counts,
        "goal_kind_counts_by_function": kinds,
        "proof_demand_informative": bool(non_smoke),
    }


def _determine_run_status(
    process_result: Mapping[str, Any],
    diagnostics: Sequence[VerificationDiagnostic],
    has_any_properties: bool,
) -> str:
    if process_result.get("timed_out"):
        return RunStatus.TIMEOUT.value
    if process_result.get("tool_missing") or process_result.get("tool_error"):
        return RunStatus.TOOL_ERROR.value
    categories = {item.category for item in diagnostics}
    if "SYNTAX_ERROR" in categories:
        return RunStatus.PARSE_ERROR.value
    if "ANNOTATION_ERROR" in categories:
        return RunStatus.ANNOTATION_ERROR.value
    if "ABORT" in categories:
        return RunStatus.ABORTED.value
    return_code = process_result.get("return_code")
    if return_code not in (0, None):
        return RunStatus.TOOL_ERROR.value
    if not has_any_properties:
        return RunStatus.NO_GOALS.value
    return RunStatus.COMPLETED.value


def _build_accounting(
    *,
    json_info: Mapping[str, Any],
    report_info: Mapping[str, Any],
    goals: Sequence[ProofGoal],
    actual_smoke_tests: bool,
    json_report_used: bool,
    allow_text_fallback: bool,
) -> Dict[str, Any]:
    wp_stats = dict(report_info.get("wp_statistics") or {})
    scheduled_goals = _as_int(wp_stats.get("scheduled_wp_goals"))
    summary_total_goals = _as_int(wp_stats.get("total_wp_goals"))
    expected_goals = scheduled_goals if scheduled_goals is not None else summary_total_goals
    count_basis = "scheduled_wp_goals" if scheduled_goals is not None else (
        "total_wp_goals" if summary_total_goals is not None else None
    )
    parsed_goals = int(json_info.get("num_parsed_wp_goals") or 0)
    skipped_goals = int(json_info.get("num_skipped_wp_goals") or 0)
    json_success = json_info.get("parse_status") == "SUCCESS"
    count_matches = expected_goals is None or expected_goals == parsed_goals
    goal_accounting_complete = bool(json_success and skipped_goals == 0 and count_matches)

    expected_smoke = _as_int(wp_stats.get("total_smoke_tests"))
    json_smoke = [goal for goal in goals if goal.smoke] if json_report_used else []
    if not actual_smoke_tests:
        smoke_complete = True
    elif json_report_used:
        missing_passed = sum(1 for goal in json_smoke if not isinstance(goal.raw.get("passed"), bool))
        smoke_complete = missing_passed == 0 and (
            expected_smoke is None or expected_smoke == len(json_smoke)
        )
    else:
        parsed_report_smoke = sum(1 for goal in goals if goal.smoke) if allow_text_fallback else 0
        smoke_complete = bool(
            allow_text_fallback
            and report_info.get("property_accounting_complete")
            and (expected_smoke is None or expected_smoke == parsed_report_smoke)
        )

    property_complete = bool(report_info.get("property_accounting_complete", False))
    # Authoritative WP JSON goal accounting is sufficient for safe elementary
    # goal comparison.  Consolidated Report properties are an optional,
    # separately guarded channel used only to certify disappeared trivial goals.
    impact_complete = goal_accounting_complete or bool(allow_text_fallback and property_complete)
    return {
        "authoritative_goal_source": "WP_JSON" if json_report_used else (
            "REPORT_TEXT" if allow_text_fallback and goals else "NONE"
        ),
        "num_expected_wp_goals": expected_goals,
        "num_expected_wp_json_goals": expected_goals,
        "wp_json_goal_count_basis": count_basis,
        "num_scheduled_wp_goals": scheduled_goals,
        "num_summary_total_wp_goals": summary_total_goals,
        "num_raw_wp_goals": int(json_info.get("num_raw_wp_goals") or 0),
        "num_parsed_wp_goals": parsed_goals,
        "num_skipped_wp_goals": skipped_goals,
        "wp_goal_count_matches_stdout": count_matches if expected_goals is not None else None,
        "goal_accounting_complete": goal_accounting_complete,
        "num_expected_report_properties": (report_info.get("report_summary") or {}).get("total"),
        "num_parsed_report_properties": int(report_info.get("num_parsed_report_properties") or 0),
        "property_accounting_complete": property_complete,
        "num_expected_smoke_tests": expected_smoke,
        "num_parsed_smoke_goals": len(json_smoke) if json_report_used else sum(1 for goal in goals if goal.smoke),
        "smoke_assessment_complete": smoke_complete,
        "impact_accounting_complete": impact_complete,
    }


def _build_wp_command(
    *,
    framac_bin: str,
    source_name: str,
    json_name: str,
    timeout: int,
    wp_model: str,
    provers: Sequence[str],
    smoke_tests: bool,
    enable_rte: bool,
    extra_args: Sequence[str],
    generate_only: bool = False,
    functions: Sequence[str] = (),
    properties: Sequence[str] = (),
    exclude_lemmas: bool = False,
    include_report: bool = False,
) -> List[str]:
    command: List[str] = [framac_bin, source_name]
    if enable_rte:
        command.append("-wp-rte")
    command.extend(["-wp", "-wp-timeout", str(int(timeout)), "-wp-model", wp_model])
    if generate_only:
        command.append("-wp-gen")
    elif provers:
        command.extend(["-wp-prover", ",".join(provers)])
    if smoke_tests:
        command.append("-wp-smoke-tests")
    if functions:
        command.extend(["-wp-fct", ",".join(functions)])
    # Frama-C's command-line parser treats a following token that starts with
    # '-' as another option.  Negative property selectors therefore must be
    # encoded with the '=' form (for example, -wp-prop=-@lemma).  We use the
    # same single-token form for positive selectors as well, which is valid for
    # every supported WP property category/name and avoids shell/parser
    # ambiguity across Frama-C releases.
    if properties:
        selector = ",".join(item.strip() for item in properties if item.strip())
        if selector:
            command.append(f"-wp-prop={selector}")
    elif exclude_lemmas:
        command.append("-wp-prop=-@lemma")
    command.extend(["-wp-report-json", json_name])
    command.extend(extra_args)
    if include_report:
        command.extend(["-then", "-report"])
    return command


def _archive_json_file(json_info: Mapping[str, Any], requested_path: Optional[str]) -> Tuple[Dict[str, Any], List[VerificationDiagnostic]]:
    archive_info: Dict[str, Any] = {
        "requested": bool(requested_path), "path": None, "copied": False, "error": "",
    }
    diagnostics: List[VerificationDiagnostic] = []
    if not requested_path:
        return archive_info, diagnostics
    archive_path = Path(requested_path).expanduser().resolve()
    archive_info["path"] = str(archive_path)
    actual_json_path = Path(str(json_info.get("actual_path") or json_info.get("requested_path") or ""))
    try:
        if not actual_json_path.exists():
            raise FileNotFoundError(f"WP JSON source does not exist: {actual_json_path}")
        archive_path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(actual_json_path, archive_path)
        archive_info["copied"] = True
        archive_info["file_size"] = archive_path.stat().st_size
        archive_info["sha256"] = str(json_info.get("sha256") or "")
    except (OSError, UnicodeError) as error:
        archive_info["error"] = str(error)
        diagnostics.append(VerificationDiagnostic(
            category="WP_JSON_ARCHIVE", severity="warning",
            message=f"Could not archive raw WP JSON report: {error}",
        ))
    return archive_info, diagnostics


def _truncate(value: str, limit: int) -> str:
    if limit <= 0 or len(value) <= limit:
        return value
    omitted = len(value) - limit
    return f"<truncated {omitted} chars>\n" + value[-limit:]


def _finalize_report(
    *,
    module_name: str,
    module: str,
    code_with_spec: str,
    original_source_path: str,
    source_path: Path,
    command: List[str],
    process_result: Mapping[str, Any],
    goals: List[ProofGoal],
    report_properties: List[ProofGoal],
    diagnostics: List[VerificationDiagnostic],
    accounting: Dict[str, Any],
    timeout: int,
    process_timeout: int,
    wp_model: str,
    provers: List[str],
    smoke_tests: bool,
    tool_version: str,
    stdout: str,
    stderr: str,
    metadata: Dict[str, Any],
    include_raw_output: bool,
    silent: bool,
    keep_temps: bool,
    workdir: Path,
    config_extra_args: Sequence[str],
) -> Dict[str, Any]:
    run_status = _determine_run_status(process_result, diagnostics, bool(goals or report_properties))
    prover_policy = "EXPLICIT" if provers else "FRAMAC_DEFAULT"
    fingerprint_provers = list(provers) if provers else ["<FRAMAC_DEFAULT>"]
    fingerprint = config_fingerprint(
        wp_model=wp_model,
        provers=fingerprint_provers,
        wp_timeout=int(timeout),
        smoke_tests=smoke_tests,
        extra_args=list(config_extra_args),
        tool_version=tool_version,
    )
    observed_provers = sorted({
        str(prover.get("prover") or "").strip()
        for goal in goals for prover in goal.provers
        if isinstance(prover, Mapping) and str(prover.get("prover") or "").strip()
    })
    metadata["implementation"] = {
        "revision": IMPLEMENTATION_REVISION,
        "schema_version": SCHEMA_VERSION,
        "pipeline_id": PIPELINE_ID,
        "verifier_path": str(Path(__file__).resolve()),
        "proof_service_policy_version": PROOF_SERVICE_POLICY_VERSION,
        "goal_identity_policy_version": GOAL_IDENTITY_POLICY_VERSION,
        "proof_budget_policy_version": PROOF_BUDGET_POLICY_VERSION,
        "diagnostic_policy_version": DIAGNOSTIC_POLICY_VERSION,
        "proof_demand_coverage_policy_version": PROOF_DEMAND_COVERAGE_POLICY_VERSION,
    }
    metadata["observed_provers"] = observed_provers
    metadata["prover_policy"] = {
        "mode": prover_policy,
        "requested_provers": list(provers),
        "fingerprint_provers": fingerprint_provers,
    }
    report = VerificationReport(
        module_name=module_name,
        run_status=run_status,
        source_sha256=source_fingerprint(code_with_spec),
        config_fingerprint=fingerprint,
        goals=goals,
        report_properties=report_properties,
        diagnostics=_dedupe_diagnostics(diagnostics),
        accounting=accounting,
        source_path=str(source_path),
        original_source_path=original_source_path,
        command=command,
        return_code=process_result.get("return_code"),
        duration_seconds=float(process_result.get("duration_seconds") or 0.0),
        wp_timeout=int(timeout),
        process_timeout=int(process_timeout),
        wp_model=wp_model,
        provers=provers,
        smoke_tests=smoke_tests,
        tool_version=tool_version,
        json_report_used=bool(goals),
        goal_source=str(accounting.get("authoritative_goal_source") or ""),
        stdout=stdout if include_raw_output else "",
        stderr=stderr if include_raw_output else "",
        metadata=metadata,
    )
    if not silent:
        my_logging_context([{
            "role": "verifier",
            "content": stdout + ("\n" + stderr if stderr else "")
            + "\n\n[AbduceSpec Stage A]\n"
            + json.dumps(report.summary(), ensure_ascii=False, indent=2),
        }])
    result = report.to_dict(include_raw_output=include_raw_output)
    if not keep_temps:
        shutil.rmtree(workdir, ignore_errors=True)
        result["source_path"] = f"<temporary>/{module}.c"
        result.setdefault("metadata", {})["working_directory"] = None
    gc.collect()
    return result


def _verify_monolithic(
    *,
    code_with_spec: str,
    module_name: str,
    module: str,
    timeout: int,
    process_timeout: int,
    silent: bool,
    smoke_tests: bool,
    wp_model: str,
    provers: List[str],
    extra_args: List[str],
    source_map: SourceMap,
    original_source_path: str,
    keep_temps: bool,
    include_raw_output: bool,
    require_json: bool,
    allow_text: bool,
    wp_json_archive_path: Optional[str],
    capabilities: Mapping[str, Any],
    enable_rte: bool,
    require_rte_guards: bool,
    focus_functions: Sequence[str] = (),
    focus_properties: Sequence[str] = (),
) -> Dict[str, Any]:
    base_tmp = Path(__file__).resolve().parent / "tmp"
    base_tmp.mkdir(parents=True, exist_ok=True)
    workdir = Path(tempfile.mkdtemp(prefix=f"wp_{module}_", dir=str(base_tmp)))
    source_path = workdir / f"{module}.c"
    json_path = workdir / "wp_goals.json"
    source_path.write_text(code_with_spec, encoding="utf-8")
    command = _build_wp_command(
        framac_bin=str(_setting("FRAMA_C_BIN", "frama-c")), source_name=source_path.name,
        json_name=json_path.name, timeout=timeout, wp_model=wp_model, provers=provers,
        smoke_tests=smoke_tests, enable_rte=enable_rte, extra_args=extra_args,
    )
    process_result = _run_process(command, process_timeout, workdir)
    stdout = str(process_result.get("stdout") or "")
    stderr = str(process_result.get("stderr") or "")
    combined = stdout + ("\n" if stdout and stderr else "") + stderr
    diagnostics = _diagnostics_from_output(combined, module)
    sound_diagnostics, soundness = _soundness_assessment(combined, require_rte_guards=require_rte_guards)
    diagnostics.extend(sound_diagnostics)
    report_properties, report_info = parse_report_text(combined, source_map)
    json_goals, json_info, json_diagnostics = parse_wp_json_report(json_path, source_map)
    diagnostics.extend(json_diagnostics)
    archive_info, archive_diagnostics = _archive_json_file(json_info, wp_json_archive_path)
    diagnostics.extend(archive_diagnostics)

    json_report_used = bool(json_goals)
    if json_report_used:
        enrich_json_goals_from_report(json_goals, report_properties)
        goals = json_goals
    elif allow_text:
        goals = list(report_properties)
    else:
        goals = []
    if capabilities.get("wp_report_json") and not json_report_used:
        diagnostics.append(VerificationDiagnostic(
            category="WP_JSON_REPORT", severity="error" if require_json else "warning",
            message=("Frama-C advertised -wp-report-json, but no authoritative proof-goal "
                     f"report was parsed (status={json_info.get('parse_status')})."),
            raw="; ".join(str(item) for item in json_info.get("errors", [])),
        ))
    elif require_json and not capabilities.get("wp_report_json"):
        diagnostics.append(VerificationDiagnostic(
            category="WP_JSON_UNAVAILABLE", severity="error",
            message="This Frama-C installation does not advertise -wp-report-json.",
        ))

    accounting = _build_accounting(
        json_info=json_info, report_info=report_info, goals=goals,
        actual_smoke_tests=smoke_tests, json_report_used=json_report_used,
        allow_text_fallback=allow_text,
    )
    if require_json and not json_report_used:
        accounting["impact_accounting_complete"] = False
    metadata = {
        "requested_smoke_tests": bool(smoke_tests),
        "require_json_report": require_json,
        "allow_text_fallback": allow_text,
        "capabilities": {
            key: bool(capabilities.get(key)) for key in (
                "wp_report_json", "wp_smoke_tests", "wp_gen", "wp_fct", "wp_prop", "wp_rte"
            )
        },
        "working_directory": str(workdir) if keep_temps else None,
        "acquisition": {"mode": "MONOLITHIC"},
        "wp_json": json_info,
        "wp_json_archive": archive_info,
        "report": report_info,
        "soundness": soundness,
    }
    return _finalize_report(
        module_name=module_name, module=module, code_with_spec=code_with_spec,
        original_source_path=original_source_path, source_path=source_path,
        command=command, process_result=process_result, goals=goals,
        report_properties=report_properties, diagnostics=diagnostics,
        accounting=accounting, timeout=timeout, process_timeout=process_timeout,
        wp_model=wp_model, provers=provers, smoke_tests=smoke_tests,
        tool_version=str(capabilities.get("version") or ""), stdout=stdout, stderr=stderr,
        metadata=metadata, include_raw_output=include_raw_output, silent=silent,
        keep_temps=keep_temps, workdir=workdir,
        config_extra_args=[
            *extra_args,
            *(["-wp-rte"] if enable_rte else []),
            f"<pipeline={PIPELINE_ID}>",
            "<heavy-smoke-profile=no-dead-code>",
        ],
    )


def _filter_report_properties(properties: Sequence[ProofGoal], shard: ProofShard) -> List[ProofGoal]:
    function_set = set(shard.functions)
    property_set = set(shard.properties)
    selected: List[ProofGoal] = []
    for prop in properties:
        if function_set and prop.function in function_set:
            selected.append(prop)
        elif property_set and (
            prop.property_id in property_set
            or any(tag and tag in prop.property_id for tag in property_set)
            or any(tag and tag in prop.description for tag in property_set)
        ):
            selected.append(prop)
    return selected


def _verify_sharded(
    *,
    code_with_spec: str,
    module_name: str,
    module: str,
    timeout: int,
    process_timeout: int,
    shard_timeout: int,
    inventory_timeout: int,
    shard_size: int,
    shard_jobs: int,
    property_batch_size: int,
    adaptive_split: bool,
    max_shard_depth: int,
    silent: bool,
    smoke_tests: bool,
    wp_model: str,
    provers: List[str],
    extra_args: List[str],
    source_map: SourceMap,
    original_source_path: str,
    keep_temps: bool,
    include_raw_output: bool,
    require_json: bool,
    wp_json_archive_path: Optional[str],
    shard_json_archive_dir: Optional[str],
    capabilities: Mapping[str, Any],
    enable_rte: bool,
    require_rte_guards: bool,
    decision_info: Mapping[str, Any],
) -> Dict[str, Any]:
    started = time.monotonic()
    base_tmp = Path(__file__).resolve().parent / "tmp"
    base_tmp.mkdir(parents=True, exist_ok=True)
    workdir = Path(tempfile.mkdtemp(prefix=f"wp_{module}_sharded_", dir=str(base_tmp)))
    inventory_dir = workdir / "inventory"
    inventory_dir.mkdir(parents=True, exist_ok=True)
    inventory_source = inventory_dir / f"{module}.c"
    inventory_json_path = inventory_dir / "wp_inventory.json"
    inventory_source.write_text(code_with_spec, encoding="utf-8")

    inventory_command = _build_wp_command(
        framac_bin=str(_setting("FRAMA_C_BIN", "frama-c")),
        source_name=inventory_source.name, json_name=inventory_json_path.name,
        timeout=timeout, wp_model=wp_model, provers=[], smoke_tests=smoke_tests,
        enable_rte=enable_rte, extra_args=extra_args, generate_only=True,
    )
    inventory_result = _run_process(inventory_command, inventory_timeout, inventory_dir)
    inventory_stdout = str(inventory_result.get("stdout") or "")
    inventory_stderr = str(inventory_result.get("stderr") or "")
    inventory_output = inventory_stdout + ("\n" if inventory_stdout and inventory_stderr else "") + inventory_stderr
    inventory_diagnostics = _diagnostics_from_output(inventory_output, module)
    inventory_properties, inventory_report_info = parse_report_text(inventory_output, source_map)
    inventory_goals, inventory_json_info, inventory_json_diagnostics = parse_wp_json_report(
        inventory_json_path, source_map
    )
    inventory_diagnostics.extend(inventory_json_diagnostics)
    inventory_wp_stats = dict(inventory_report_info.get("wp_statistics") or {})
    inventory_scheduled = _as_int(inventory_wp_stats.get("scheduled_wp_goals"))
    inventory_ids = [goal.goal_id for goal in inventory_goals]
    inventory_id_set = set(inventory_ids)
    inventory_unique = len(inventory_ids) == len(inventory_id_set)
    inventory_complete = bool(
        not inventory_result.get("timed_out")
        and inventory_result.get("return_code") == 0
        and inventory_json_info.get("parse_status") == "SUCCESS"
        and int(inventory_json_info.get("num_skipped_wp_goals") or 0) == 0
        and inventory_unique
        and (inventory_scheduled is None or inventory_scheduled == len(inventory_goals))
    )

    attempts: List[Dict[str, Any]] = []
    goal_groups: List[List[ProofGoal]] = []
    property_groups: List[List[ProofGoal]] = []
    final_leaf_complete: List[bool] = []
    all_outputs: List[str] = [inventory_output]
    all_diagnostics: List[VerificationDiagnostic] = list(inventory_diagnostics)
    raw_json_paths: List[Tuple[str, Path]] = []
    if inventory_json_path.exists():
        raw_json_paths.append(("inventory", inventory_json_path))

    inventory_by_id = {goal.goal_id: goal for goal in inventory_goals}
    initial_shards = plan_inventory_shards(
        inventory_goals, function_batch_size=shard_size, property_batch_size=property_batch_size
    ) if inventory_complete else []

    def run_one(shard: ProofShard) -> Dict[str, Any]:
        shard_dir = workdir / "shards" / shard.shard_id.replace(":", "_")
        shard_dir.mkdir(parents=True, exist_ok=True)
        shard_source = shard_dir / f"{module}.c"
        shard_json = shard_dir / "wp_goals.json"
        shard_source.write_text(code_with_spec, encoding="utf-8")
        if not shard.functions and not shard.properties:
            return {
                "shard": shard, "complete": False, "goals": [], "properties": [],
                "process": {"return_code": None, "timed_out": False, "duration_seconds": 0.0,
                            "stdout": "", "stderr": "Unselectable global goals."},
                "json_info": {"parse_status": "UNSELECTABLE"},
                "report_info": {}, "diagnostics": [VerificationDiagnostic(
                    category="UNSELECTABLE_GLOBAL_GOALS", severity="fatal",
                    message="The inventory contains global goals without a selectable property identifier.",
                )],
                "missing": list(shard.expected_goal_ids), "extra": [], "json_path": shard_json,
            }
        command = _build_wp_command(
            framac_bin=str(_setting("FRAMA_C_BIN", "frama-c")), source_name=shard_source.name,
            json_name=shard_json.name, timeout=timeout, wp_model=wp_model, provers=provers,
            smoke_tests=smoke_tests, enable_rte=enable_rte, extra_args=extra_args,
            functions=shard.functions, properties=shard.properties,
            exclude_lemmas=bool(shard.functions and not shard.properties),
        )
        process = _run_process(command, shard_timeout, shard_dir)
        stdout = str(process.get("stdout") or "")
        stderr = str(process.get("stderr") or "")
        output = stdout + ("\n" if stdout and stderr else "") + stderr
        diagnostics = _diagnostics_from_output(output, module)
        report_props, report_info = parse_report_text(output, source_map)
        report_props = _filter_report_properties(report_props, shard)
        parsed_goals, json_info, json_diags = parse_wp_json_report(shard_json, source_map)
        diagnostics.extend(json_diags)
        expected = set(shard.expected_goal_ids)
        returned = {goal.goal_id for goal in parsed_goals}
        filtered_goals = [goal for goal in parsed_goals if goal.goal_id in expected]
        missing = sorted(expected - returned)
        extra = sorted(returned - expected)
        complete = bool(
            not process.get("timed_out")
            and process.get("return_code") == 0
            and json_info.get("parse_status") == "SUCCESS"
            and int(json_info.get("num_skipped_wp_goals") or 0) == 0
            and not missing
        )
        return {
            "shard": shard, "complete": complete, "goals": filtered_goals,
            "properties": report_props, "process": process, "json_info": json_info,
            "report_info": report_info, "diagnostics": diagnostics,
            "missing": missing, "extra": extra, "command": command,
            "output": output, "json_path": shard_json,
        }

    def run_adaptive(shard: ProofShard) -> List[Dict[str, Any]]:
        result = run_one(shard)
        attempt = {
            **shard.to_dict(),
            "complete": bool(result["complete"]),
            "return_code": result["process"].get("return_code"),
            "timed_out": bool(result["process"].get("timed_out")),
            "duration_seconds": float(result["process"].get("duration_seconds") or 0.0),
            "num_parsed_goals": len(result["goals"]),
            "num_missing_goals": len(result["missing"]),
            "missing_goal_ids": result["missing"][:100],
            "num_extra_goals": len(result["extra"]),
            "extra_goal_ids": result["extra"][:100],
            "json_parse_status": result["json_info"].get("parse_status"),
            "numeric_literals_repaired": int(result["json_info"].get("numeric_literals_repaired") or 0),
            "command": result.get("command", []),
            "stdout_tail": _truncate(str(result.get("process", {}).get("stdout") or ""), int(_setting("WP_CAPTURE_TAIL_CHARS", 12000))),
            "stderr_tail": _truncate(str(result.get("process", {}).get("stderr") or ""), int(_setting("WP_CAPTURE_TAIL_CHARS", 12000))),
        }
        attempts.append(attempt)
        all_outputs.append(str(result.get("output") or ""))
        all_diagnostics.extend(result["diagnostics"])
        if Path(result["json_path"]).exists():
            raw_json_paths.append((shard.shard_id, Path(result["json_path"])))
        if result["complete"]:
            return [result]
        if adaptive_split and shard.depth < max_shard_depth:
            children = split_shard(shard, inventory_by_id, property_batch_size=property_batch_size)
            if children:
                leaves: List[Dict[str, Any]] = []
                for child in children:
                    leaves.extend(run_adaptive(child))
                return leaves
        return [result]

    if inventory_complete and initial_shards:
        workers = max(1, int(shard_jobs))
        if workers == 1:
            leaf_results = [leaf for shard in initial_shards for leaf in run_adaptive(shard)]
        else:
            leaf_results = []
            with ThreadPoolExecutor(max_workers=workers) as executor:
                futures = {executor.submit(run_adaptive, shard): shard for shard in initial_shards}
                for future in as_completed(futures):
                    leaf_results.extend(future.result())
        for result in leaf_results:
            goal_groups.append(result["goals"])
            property_groups.append(result["properties"])
            final_leaf_complete.append(bool(result["complete"]))
    elif inventory_complete and not initial_shards and inventory_goals:
        final_leaf_complete.append(False)
        all_diagnostics.append(VerificationDiagnostic(
            category="SHARD_PLAN_EMPTY", severity="fatal",
            message="No selectable proof shards could be constructed from the WP inventory.",
        ))

    merged_goals, goal_merge_info = merge_elementary_goals(goal_groups)
    merged_ids = {goal.goal_id for goal in merged_goals}
    missing_inventory_ids = sorted(inventory_id_set - merged_ids)
    unexpected_ids = sorted(merged_ids - inventory_id_set)
    all_shards_complete = bool(final_leaf_complete) and all(final_leaf_complete)
    exact_coverage = bool(inventory_complete and all_shards_complete and not missing_inventory_ids and not unexpected_ids)

    merged_properties, report_merge_info = merge_report_properties(inventory_properties, property_groups)
    if merged_goals and merged_properties:
        enrich_json_goals_from_report(merged_goals, merged_properties)

    combined_output = "\n\n".join(output for output in all_outputs if output)
    sound_diagnostics, soundness = _soundness_assessment(
        combined_output, require_rte_guards=require_rte_guards
    )
    all_diagnostics.extend(sound_diagnostics)

    total_repairs = sum(int(attempt.get("numeric_literals_repaired") or 0) for attempt in attempts)
    compatibility = "OCAML_TRAILING_DECIMAL_POINT" if total_repairs else None
    merged_json_info: Dict[str, Any] = {
        "requested_path": "<sharded>/wp_goals.json",
        "actual_path": None,
        "file_created": bool(merged_goals),
        "file_size": 0,
        "sha256": "",
        "parse_status": "SUCCESS" if exact_coverage else ("PARTIAL" if merged_goals else "NOT_CREATED"),
        "encoding": "JSON_SHARDED",
        "top_level_type": "list",
        "strict_json_valid": compatibility is None,
        "compatibility_mode": compatibility,
        "numeric_literals_repaired": total_repairs,
        "repaired_sha256": "",
        "num_raw_wp_goals": len(merged_goals),
        "num_parsed_wp_goals": len(merged_goals),
        "num_skipped_wp_goals": 0,
        "errors": [] if exact_coverage else [
            f"Missing inventory goals: {len(missing_inventory_ids)}; unexpected goals: {len(unexpected_ids)}."
        ],
    }

    archive_info: Dict[str, Any] = {
        "requested": bool(wp_json_archive_path), "path": None, "copied": False,
        "error": "", "archive_kind": "MERGED_SHARDED_JSON",
    }
    if wp_json_archive_path:
        archive_path = Path(wp_json_archive_path).expanduser().resolve()
        archive_info["path"] = str(archive_path)
        try:
            archive_path.parent.mkdir(parents=True, exist_ok=True)
            raw_payload = [dict(goal.raw) for goal in merged_goals]
            archive_path.write_text(json.dumps(raw_payload, ensure_ascii=False, indent=2), encoding="utf-8")
            archive_info["copied"] = True
            archive_info["file_size"] = archive_path.stat().st_size
            archive_info["sha256"] = source_fingerprint(archive_path.read_text(encoding="utf-8"))
            merged_json_info["actual_path"] = str(archive_path)
            merged_json_info["file_size"] = archive_info["file_size"]
            merged_json_info["sha256"] = archive_info["sha256"]
        except OSError as error:
            archive_info["error"] = str(error)
            all_diagnostics.append(VerificationDiagnostic(
                category="WP_JSON_ARCHIVE", severity="warning",
                message=f"Could not archive merged sharded WP JSON report: {error}",
            ))

    shard_archive_info: Dict[str, Any] = {
        "requested": bool(shard_json_archive_dir), "path": None,
        "num_copied": 0, "errors": [],
    }
    if shard_json_archive_dir:
        archive_dir = Path(shard_json_archive_dir).expanduser().resolve()
        shard_archive_info["path"] = str(archive_dir)
        archive_dir.mkdir(parents=True, exist_ok=True)
        for shard_id, json_path in raw_json_paths:
            try:
                target = archive_dir / (re.sub(r"[^A-Za-z0-9_.-]+", "_", shard_id) + ".json")
                shutil.copyfile(json_path, target)
                shard_archive_info["num_copied"] += 1
            except OSError as error:
                shard_archive_info["errors"].append(f"{shard_id}: {error}")

    inventory_smoke_ids = {goal.goal_id for goal in inventory_goals if goal.smoke}
    merged_smoke = [goal for goal in merged_goals if goal.smoke]
    explicit_smoke = all(isinstance(goal.raw.get("passed"), bool) for goal in merged_smoke)
    smoke_complete = bool(
        not smoke_tests
        or (exact_coverage and explicit_smoke and {goal.goal_id for goal in merged_smoke} == inventory_smoke_ids)
    )
    property_complete = bool(
        exact_coverage
        and inventory_report_info.get("property_accounting_complete", False)
        and report_merge_info.get("num_merged_report_properties", 0) >= report_merge_info.get("num_inventory_report_properties", 0)
    )
    accounting = {
        "authoritative_goal_source": "WP_JSON" if merged_goals else "NONE",
        "num_expected_wp_goals": len(inventory_goals) if inventory_complete else inventory_scheduled,
        "num_expected_wp_json_goals": len(inventory_goals) if inventory_complete else inventory_scheduled,
        "wp_json_goal_count_basis": "generation_only_inventory",
        "num_scheduled_wp_goals": inventory_scheduled,
        "num_summary_total_wp_goals": _as_int(inventory_wp_stats.get("total_wp_goals")),
        "num_raw_wp_goals": len(merged_goals),
        "num_parsed_wp_goals": len(merged_goals),
        "num_skipped_wp_goals": 0,
        "wp_goal_count_matches_stdout": exact_coverage,
        "goal_accounting_complete": exact_coverage,
        "num_expected_report_properties": (inventory_report_info.get("report_summary") or {}).get("total"),
        "num_parsed_report_properties": len(merged_properties),
        "property_accounting_complete": property_complete,
        "num_expected_smoke_tests": len(inventory_smoke_ids) if smoke_tests else 0,
        "num_parsed_smoke_goals": len(merged_smoke),
        "smoke_assessment_complete": smoke_complete,
        "impact_accounting_complete": exact_coverage,
        "num_missing_inventory_goals": len(missing_inventory_ids),
        "num_unexpected_shard_goals": len(unexpected_ids),
    }

    if require_json and not exact_coverage:
        all_diagnostics.append(VerificationDiagnostic(
            category="SHARDED_WP_JSON_INCOMPLETE", severity="error",
            message=("Sharded WP results do not exactly cover the generation-only inventory: "
                     f"missing={len(missing_inventory_ids)}, unexpected={len(unexpected_ids)}."),
            raw="\n".join(missing_inventory_ids[:100]),
        ))

    process_result: Dict[str, Any] = {
        "return_code": 0 if exact_coverage else 1,
        "timed_out": bool(inventory_result.get("timed_out") or any(attempt.get("timed_out") for attempt in attempts if not attempt.get("complete"))),
        "duration_seconds": time.monotonic() - started,
    }
    if not inventory_complete:
        if inventory_result.get("tool_missing"):
            process_result["tool_missing"] = True
        elif inventory_result.get("tool_error"):
            process_result["tool_error"] = True
        all_diagnostics.append(VerificationDiagnostic(
            category="WP_INVENTORY_INCOMPLETE", severity="fatal",
            message=("The generation-only WP inventory did not complete; sharded proof coverage "
                     "cannot be certified."),
            raw="; ".join(str(item) for item in inventory_json_info.get("errors", [])),
        ))

    capture_tail = int(_setting("WP_CAPTURE_TAIL_CHARS", 12000))
    output_sections = [
        "=== INVENTORY ===\n" + _truncate(inventory_output, capture_tail)
    ]
    for attempt in attempts:
        output_sections.append(
            f"=== SHARD {attempt['shard_id']} complete={attempt['complete']} ===\n"
            + attempt.get("stdout_tail", "")
            + ("\n" + attempt.get("stderr_tail", "") if attempt.get("stderr_tail") else "")
        )
    stdout = _truncate("\n\n".join(output_sections), int(_setting("WP_CAPTURE_TOTAL_CHARS", 250000)))
    stderr = ""
    sharding_info = {
        "enabled": True,
        "mode": "INVENTORY_CERTIFIED_FUNCTION_SHARDS",
        "decision": dict(decision_info),
        "inventory": {
            "complete": inventory_complete,
            "command": inventory_command,
            "return_code": inventory_result.get("return_code"),
            "timed_out": bool(inventory_result.get("timed_out")),
            "duration_seconds": float(inventory_result.get("duration_seconds") or 0.0),
            "num_goals": len(inventory_goals),
            "num_unique_goal_ids": len(inventory_id_set),
            "scheduled_wp_goals": inventory_scheduled,
            "json": inventory_json_info,
            "report": inventory_report_info,
        },
        "initial_shards": [shard.to_dict() for shard in initial_shards],
        "attempts": sorted(attempts, key=lambda item: (item.get("depth", 0), item.get("shard_id", ""))),
        "num_initial_shards": len(initial_shards),
        "num_attempts": len(attempts),
        "num_complete_leaf_shards": sum(1 for value in final_leaf_complete if value),
        "all_leaf_shards_complete": all_shards_complete,
        "adaptive_split": adaptive_split,
        "max_shard_depth": max_shard_depth,
        "shard_size": shard_size,
        "shard_jobs": shard_jobs,
        "shard_timeout": shard_timeout,
        "inventory_timeout": inventory_timeout,
        "coverage": {
            "exact": exact_coverage,
            "num_inventory_goals": len(inventory_id_set),
            "num_merged_goals": len(merged_ids),
            "num_missing": len(missing_inventory_ids),
            "missing_goal_ids": missing_inventory_ids[:200],
            "num_unexpected": len(unexpected_ids),
            "unexpected_goal_ids": unexpected_ids[:200],
        },
        "goal_merge": goal_merge_info,
        "report_merge": report_merge_info,
        "raw_shard_archive": shard_archive_info,
    }
    metadata = {
        "requested_smoke_tests": bool(smoke_tests),
        "require_json_report": require_json,
        "allow_text_fallback": False,
        "capabilities": {
            key: bool(capabilities.get(key)) for key in (
                "wp_report_json", "wp_smoke_tests", "wp_gen", "wp_fct", "wp_prop", "wp_rte"
            )
        },
        "working_directory": str(workdir) if keep_temps else None,
        "acquisition": {"mode": "SHARDED", "sharding": sharding_info},
        "wp_json": merged_json_info,
        "wp_json_archive": archive_info,
        "report": {
            "wp_statistics": inventory_wp_stats,
            "report_summary": inventory_report_info.get("report_summary"),
            "num_parsed_report_properties": len(merged_properties),
            "property_accounting_complete": property_complete,
            "merge": report_merge_info,
        },
        "soundness": soundness,
    }
    return _finalize_report(
        module_name=module_name, module=module, code_with_spec=code_with_spec,
        original_source_path=original_source_path, source_path=inventory_source,
        command=inventory_command, process_result=process_result, goals=merged_goals,
        report_properties=merged_properties, diagnostics=all_diagnostics,
        accounting=accounting, timeout=timeout, process_timeout=process_timeout,
        wp_model=wp_model, provers=provers, smoke_tests=smoke_tests,
        tool_version=str(capabilities.get("version") or ""), stdout=stdout, stderr=stderr,
        metadata=metadata, include_raw_output=include_raw_output, silent=silent,
        keep_temps=keep_temps, workdir=workdir,
        config_extra_args=[
            *extra_args,
            *(["-wp-rte"] if enable_rte else []),
            f"<pipeline={PIPELINE_ID}>",
            "<heavy-smoke-profile=no-dead-code>",
        ],
    )



def _verify_fast_partitioned(
    *,
    code_with_spec: str,
    module_name: str,
    module: str,
    timeout: int,
    shard_timeout: int,
    shard_jobs: int,
    max_functions_per_shard: int,
    max_split_depth: int,
    silent: bool,
    smoke_tests: bool,
    wp_model: str,
    provers: List[str],
    extra_args: List[str],
    source_map: SourceMap,
    original_source_path: str,
    keep_temps: bool,
    include_raw_output: bool,
    require_json: bool,
    wp_json_archive_path: Optional[str],
    capabilities: Mapping[str, Any],
    enable_rte: bool,
    require_rte_guards: bool,
    focus_functions: Sequence[str] = (),
    focus_properties: Sequence[str] = (),
) -> Dict[str, Any]:
    """Run one performance-oriented acquisition pipeline.

    The pipeline performs a single lexical function scan, partitions every
    discovered function exactly once, proves the partitions in parallel and
    validates each shard against its own WP ``scheduled goals`` count.  It
    deliberately avoids the expensive whole-program generation-only inventory
    pass used by Stage A.3.
    """
    total_started = time.monotonic()
    requested_focus_functions = tuple(dict.fromkeys(
        str(value).strip() for value in focus_functions if str(value).strip()
    ))
    requested_focus_properties = tuple(dict.fromkeys(
        str(value).strip() for value in focus_properties if str(value).strip()
    ))
    focused_scope = bool(requested_focus_functions or requested_focus_properties)
    scope_mode = (
        "FOCUSED_FUNCTION_PROPERTIES" if requested_focus_functions and requested_focus_properties
        else "FOCUSED_FUNCTIONS" if requested_focus_functions
        else "FOCUSED_PROPERTIES" if requested_focus_properties
        else "FULL_TRANSLATION_UNIT"
    )
    scope_record = {
        "mode": scope_mode,
        "full_translation_unit_coverage": not focused_scope,
        "functions": list(requested_focus_functions),
        "properties": list(requested_focus_properties),
        "proof_demand_input_eligible": not focused_scope,
        "purpose": "DIRECT_CERTIFICATION" if focused_scope else "PIPELINE_PROOF_EVIDENCE",
    }
    base_tmp = Path(__file__).resolve().parent / "tmp"
    base_tmp.mkdir(parents=True, exist_ok=True)
    workdir = Path(tempfile.mkdtemp(prefix=f"wp_{module}_fast_", dir=str(base_tmp)))
    source_path = workdir / f"{module}.c"
    source_path.write_text(code_with_spec, encoding="utf-8")

    # A parse-only Frama-C normalization pass is much cheaper than a full WP
    # inventory and gives us the post-preprocessing function set.  This preserves
    # broad-C support for macros and GNU syntax while avoiding Stage A.3's
    # expensive generation-only proof pass.
    frontend_started = time.monotonic()
    normalized_path = workdir / "normalized.c"
    frontend_command = [
        str(_setting("FRAMA_C_BIN", "frama-c")),
        source_path.name,
        *extra_args,
        "-print",
        "-ocode",
        normalized_path.name,
    ]
    frontend_timeout = int(_setting("WP_FRONTEND_TIMEOUT", 120))
    frontend_cache_payload = {
        "source_sha256": source_fingerprint(code_with_spec),
        "tool_version": str(capabilities.get("version") or ""),
        "extra_args": list(extra_args),
    }
    frontend_cache_key = source_fingerprint(
        json.dumps(frontend_cache_payload, ensure_ascii=False, sort_keys=True)
    )
    cache_root = Path(str(_setting("STAGE_A_CACHE_DIR", ".abducespec_cache/stageA"))).expanduser().resolve()
    cached_normalized = cache_root / "normalized" / frontend_cache_key / "normalized.c"
    frontend_cache_hit = False
    if cached_normalized.exists() and cached_normalized.stat().st_size > 0:
        try:
            shutil.copyfile(cached_normalized, normalized_path)
            frontend_result = {
                "return_code": 0,
                "stdout": "",
                "stderr": "",
                "timed_out": False,
                "duration_seconds": 0.0,
            }
            frontend_cache_hit = True
        except OSError:
            frontend_result = _run_process(frontend_command, frontend_timeout, workdir)
    else:
        frontend_result = _run_process(frontend_command, frontend_timeout, workdir)
    if (
        not frontend_cache_hit
        and not frontend_result.get("timed_out")
        and frontend_result.get("return_code") == 0
        and normalized_path.exists()
        and normalized_path.stat().st_size > 0
    ):
        try:
            cached_normalized.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(normalized_path, cached_normalized)
        except OSError:
            pass
    frontend_seconds = time.monotonic() - frontend_started
    frontend_stdout = str(frontend_result.get("stdout") or "")
    frontend_stderr = str(frontend_result.get("stderr") or "")
    frontend_output = frontend_stdout + ("\n" if frontend_stdout and frontend_stderr else "") + frontend_stderr
    frontend_diagnostics = _diagnostics_from_output(frontend_output, module)
    frontend_complete = bool(
        not frontend_result.get("timed_out")
        and frontend_result.get("return_code") == 0
        and normalized_path.exists()
        and normalized_path.stat().st_size > 0
    )

    scan_started = time.monotonic()
    source_functions = discover_function_definitions(code_with_spec)
    # Partition policy must be stable between the original program and an
    # annotation-enriched candidate.  Use the supplied original source for the
    # heavy-function decision, while retaining candidate costs for balancing
    # ordinary shards.
    baseline_functions = discover_function_definitions(source_map.original_source)
    baseline_cost_by_name = {item.name: int(item.estimated_cost) for item in baseline_functions}
    normalized_code = normalized_path.read_text(encoding="utf-8") if frontend_complete else ""
    normalized_functions = discover_function_definitions(normalized_code) if normalized_code else []
    source_by_name = {item.name: item for item in source_functions}
    for function in normalized_functions:
        source_function = source_by_name.get(function.name)
        if source_function is not None:
            function.estimated_cost = max(function.estimated_cost, source_function.estimated_cost)
    source_names = {item.name for item in source_functions}
    normalized_names = {item.name for item in normalized_functions}
    missing_after_preprocessing = sorted(source_names - normalized_names) if frontend_complete else sorted(source_names)
    all_functions = normalized_functions if frontend_complete else source_functions
    available_function_names = {item.name for item in all_functions}
    missing_focus_functions = sorted(
        set(requested_focus_functions) - available_function_names
    )
    functions = (
        [item for item in all_functions if item.name in set(requested_focus_functions)]
        if requested_focus_functions else list(all_functions)
    )
    scope_record["resolved_functions"] = [item.name for item in functions]
    scope_record["resolved_function_count"] = len(functions)
    scan_seconds = time.monotonic() - scan_started
    function_costs = {item.name: int(item.estimated_cost) for item in functions}

    if not frontend_complete or missing_after_preprocessing or missing_focus_functions:
        diagnostics = list(frontend_diagnostics)
        if not frontend_complete:
            diagnostics.append(VerificationDiagnostic(
                category="FRONTEND_INVENTORY_INCOMPLETE",
                severity="fatal",
                message="Frama-C parse-only normalization did not complete; function partitioning was not started.",
                raw=frontend_output[-12000:],
            ))
        if missing_after_preprocessing:
            diagnostics.append(VerificationDiagnostic(
                category="FRONTEND_FUNCTION_MISMATCH",
                severity="fatal",
                message=("Source-discovered function definitions were absent from Frama-C's normalized output: "
                         + ", ".join(missing_after_preprocessing[:50])),
            ))
        if missing_focus_functions:
            diagnostics.append(VerificationDiagnostic(
                category="FOCUS_FUNCTION_NOT_FOUND",
                severity="fatal",
                subtype="INVALID_CERTIFICATION_SCOPE",
                message=(
                    "Requested focus functions are absent from the Frama-C-normalized translation unit: "
                    + ", ".join(missing_focus_functions[:50])
                ),
            ))
        total_seconds = time.monotonic() - total_started
        performance = {
            "total_seconds": total_seconds,
            "frontend_seconds": frontend_seconds,
            "source_scan_seconds": scan_seconds,
            "planning_seconds": 0.0,
            "proof_wall_seconds": 0.0,
            "subprocess_sum_seconds": float(frontend_result.get("duration_seconds") or 0.0),
            "merge_seconds": 0.0,
            "parallel_jobs": 0,
            "initial_shards": 0,
            "shard_attempts": 0,
            "slowest_shards": [],
        }
        accounting = {
            "authoritative_goal_source": "NONE",
            "num_expected_wp_goals": None,
            "num_expected_wp_json_goals": None,
            "wp_json_goal_count_basis": None,
            "num_scheduled_wp_goals": None,
            "num_summary_total_wp_goals": None,
            "num_raw_wp_goals": 0,
            "num_parsed_wp_goals": 0,
            "num_skipped_wp_goals": 0,
            "wp_goal_count_matches_stdout": False,
            "goal_accounting_complete": False,
            "num_expected_report_properties": None,
            "num_parsed_report_properties": 0,
            "property_accounting_complete": False,
            "num_expected_smoke_tests": None,
            "num_parsed_smoke_goals": 0,
            "smoke_assessment_complete": False,
            "impact_accounting_complete": False,
            "function_partition_complete": False,
            "global_lemma_partition_complete": False,
        }
        metadata = {
            "requested_smoke_tests": bool(smoke_tests),
            "require_json_report": require_json,
            "allow_text_fallback": False,
            "capabilities": {
                key: bool(capabilities.get(key)) for key in (
                    "wp_report_json", "wp_smoke_tests", "wp_fct", "wp_prop", "wp_rte"
                )
            },
            "working_directory": str(workdir) if keep_temps else None,
            "acquisition": {
                "mode": "FAST_FUNCTION_PARTITIONED",
                "scope": scope_record,
                "frontend": {
                    "complete": frontend_complete,
                    "command": frontend_command,
                    "return_code": frontend_result.get("return_code"),
                    "timed_out": bool(frontend_result.get("timed_out")),
                    "duration_seconds": frontend_seconds,
                    "cache_hit": frontend_cache_hit,
                    "cache_key": frontend_cache_key,
                    "source_function_count": len(source_functions),
                    "normalized_function_count": len(normalized_functions),
                    "missing_source_functions": missing_after_preprocessing,
                },
                "all_leaf_shards_complete": False,
                "function_coverage_exact": False,
                "global_lemma_shard_complete": False,
            },
            "wp_json": {"parse_status": "NOT_CREATED", "num_parsed_wp_goals": 0},
            "report": {"enabled": False},
            "soundness": {"hazards": [], "blocking_hazards": [], "certification_safe": True},
            "performance": performance,
        }
        return _finalize_report(
            module_name=module_name,
            module=module,
            code_with_spec=code_with_spec,
            original_source_path=original_source_path,
            source_path=source_path,
            command=frontend_command,
            process_result=frontend_result,
            goals=[],
            report_properties=[],
            diagnostics=diagnostics,
            accounting=accounting,
            timeout=timeout,
            process_timeout=frontend_timeout,
            wp_model=wp_model,
            provers=provers,
            smoke_tests=smoke_tests,
            tool_version=str(capabilities.get("version") or ""),
            stdout=frontend_stdout,
            stderr=frontend_stderr,
            metadata=metadata,
            include_raw_output=include_raw_output,
            silent=True,
            keep_temps=keep_temps,
            workdir=workdir,
            config_extra_args=[
                *extra_args,
                *(["-wp-rte"] if enable_rte else []),
                f"<pipeline={PIPELINE_ID}>",
                "<heavy-smoke-profile=no-dead-code>",
            ],
        )

    plan_started = time.monotonic()
    has_global_lemmas = bool(
        (not focused_scope)
        and (
            re.search(r"/\*@.*?\blemma\b", code_with_spec, flags=re.IGNORECASE | re.DOTALL)
            or re.search(r"//\@[^\n]*\blemma\b", code_with_spec, flags=re.IGNORECASE)
        )
    )
    heavy_cost_threshold = int(_setting("WP_PROPERTY_SHARD_COST_THRESHOLD", 700))
    property_batch_size = max(1, int(_setting("WP_PROPERTY_BATCH_SIZE", 24)))
    heavy_functions: List[Any] = []
    normal_functions: List[Any] = list(functions)
    initial_shards: List[ProofShard] = []
    plan_info: Dict[str, Any] = {}

    if requested_focus_properties:
        # Direct certification mode: preserve exact Frama-C selector semantics.
        # A function selector, when supplied, is intersected with -wp-prop.  We
        # intentionally do not run the heavy-function source manifest because
        # the requested properties already define the proof scope.
        required_tags = [
            item for item in requested_focus_properties
            if re.fullmatch(r"[A-Za-z_]\w*", item)
        ]
        required_categories = [
            item for item in requested_focus_properties
            if re.fullmatch(r"@[A-Za-z_]\w*", item)
        ]
        target_function_names = [item.name for item in functions] if requested_focus_functions else []
        if target_function_names:
            for index, function_name in enumerate(target_function_names, start=1):
                initial_shards.append(ProofShard(
                    shard_id=f"focus:{index:03d}:{function_name}",
                    functions=[function_name],
                    properties=list(requested_focus_properties),
                    coverage_role="FOCUSED_PROPERTIES",
                    required_tags=list(required_tags),
                    required_categories=list(required_categories),
                ))
        else:
            initial_shards.append(ProofShard(
                shard_id="focus:properties",
                functions=[],
                properties=list(requested_focus_properties),
                coverage_role="FOCUSED_PROPERTIES",
                required_tags=list(required_tags),
                required_categories=list(required_categories),
            ))
        plan_info = {
            "strategy": "DIRECT_FOCUSED_PROPERTY_CERTIFICATION",
            "num_functions": len(functions),
            "num_initial_shards": len(initial_shards),
            "global_lemma_shard_required": False,
            "heavy_function_cost_threshold": heavy_cost_threshold,
            "heavy_classification_basis": "BYPASSED_BY_EXPLICIT_PROPERTY_SCOPE",
            "heavy_smoke_profile": "NO_DEAD_CODE",
            "heavy_functions": [],
        }
    else:
        heavy_functions = [
            item for item in functions
            if int(baseline_cost_by_name.get(item.name, item.estimated_cost)) >= heavy_cost_threshold
        ]
        heavy_names = {item.name for item in heavy_functions}
        normal_functions = [item for item in functions if item.name not in heavy_names]
        initial_shards, plan_info = plan_balanced_source_shards(
            normal_functions,
            max_functions_per_shard=max_functions_per_shard,
            parallel_jobs=shard_jobs,
            include_global_lemma_shard=has_global_lemmas,
        )
        if heavy_functions and not normal_functions:
            # The generic planner's no-function whole-program fallback would overlap
            # every heavy property shard. Retain only an optional global-lemma shard.
            initial_shards = [shard for shard in initial_shards if shard.properties == ["@lemma"]]
            plan_info["whole_program_fallback_suppressed_for_heavy_functions"] = True
        plan_info["global_lemma_shard_required"] = has_global_lemmas
        plan_info["heavy_function_cost_threshold"] = heavy_cost_threshold
        plan_info["heavy_classification_basis"] = "ORIGINAL_SOURCE_STRUCTURAL_COST"
        plan_info["heavy_smoke_profile"] = "NO_DEAD_CODE"
        plan_info["heavy_functions"] = [
            {
                "name": item.name,
                "candidate_estimated_cost": int(item.estimated_cost),
                "baseline_estimated_cost": int(baseline_cost_by_name.get(item.name, item.estimated_cost)),
                "line": item.line,
                "end_line": item.end_line,
            }
            for item in heavy_functions
        ]

    all_diagnostics: List[VerificationDiagnostic] = []
    attempts: List[Dict[str, Any]] = []
    raw_json_paths: List[Tuple[str, Path]] = []
    outputs: List[str] = []
    heavy_manifest_records: List[Dict[str, Any]] = []
    heavy_manifest_by_function: Dict[str, Dict[str, Any]] = {}
    heavy_manifest_all_complete = True
    lock = threading.Lock()
    completed_attempts = 0

    if not capabilities.get("wp_report_json"):
        all_diagnostics.append(VerificationDiagnostic(
            category="WP_JSON_UNAVAILABLE",
            severity="fatal" if require_json else "error",
            message="This Frama-C installation does not advertise -wp-report-json.",
        ))

    # Large functions are partitioned directly from a deterministic source-level
    # property manifest.  Explicit focused-property runs bypass this because the
    # property selector itself is the requested certification scope.
    heavy_planning_started = time.monotonic()
    if not requested_focus_properties:
        for function in heavy_functions:
            source_function = source_by_name.get(function.name) or function
            heavy_shards, manifest = plan_heavy_property_shards(
                code_with_spec,
                source_function,
                property_batch_size=property_batch_size,
            )
            manifest["candidate_estimated_cost"] = int(function.estimated_cost)
            manifest["baseline_estimated_cost"] = int(
                baseline_cost_by_name.get(function.name, function.estimated_cost)
            )
            heavy_manifest_records.append(manifest)
            heavy_manifest_by_function[function.name] = manifest
            initial_shards.extend(heavy_shards)
            if not manifest.get("manifest_complete", False):
                heavy_manifest_all_complete = False
                unsupported = manifest.get("unsupported_clauses") or []
                all_diagnostics.append(VerificationDiagnostic(
                    category="HEAVY_PROPERTY_MANIFEST_INCOMPLETE",
                    severity="error",
                    message=(
                        f"Source-level property manifest for heavy function {function.name} "
                        f"contains {len(unsupported)} unsupported ACSL clauses."
                    ),
                    raw="\n".join(str(item.get("text") or "") for item in unsupported[:100]),
                ))

    heavy_planning_seconds = time.monotonic() - heavy_planning_started
    plan_info["num_heavy_functions"] = len(heavy_functions)
    plan_info["num_heavy_property_shards"] = sum(
        int(item.get("num_shards") or 0) for item in heavy_manifest_records
    )
    plan_info["num_final_initial_shards"] = len(initial_shards)
    planning_seconds = max(0.0, time.monotonic() - plan_started)
    proof_started = time.monotonic()

    def selector_tag_observed(tag: str, goals: Sequence[ProofGoal]) -> bool:
        pattern = re.compile(rf"(?:^|_){re.escape(tag)}(?:_|$)", re.IGNORECASE)
        return any(
            pattern.search(str(goal.property_id or ""))
            or pattern.search(str(goal.goal_id or ""))
            for goal in goals
        )

    def selector_category_observed(category: str, goals: Sequence[ProofGoal]) -> bool:
        token = str(category or "").lstrip("@").lower()
        aliases = {
            "requires": ("requires", "precondition"),
            "ensures": ("ensures", "postcondition"),
            "assigns": ("assigns",),
            "assert": ("assert",),
            "check": ("check",),
            "invariant": ("invariant",),
            "variant": ("variant",),
            "terminates": ("terminates", "termination"),
            "decreases": ("decreases",),
            "exits": ("exits",),
            "breaks": ("breaks",),
            "continues": ("continues",),
            "returns": ("returns",),
            "lemma": ("lemma",),
            "complete_behaviors": ("complete",),
            "disjoint_behaviors": ("disjoint",),
        }.get(token, (token,))
        for goal in goals:
            haystack = " ".join([
                str(goal.goal_id or ""),
                str(goal.property_id or ""),
                str(goal.kind or ""),
                str(goal.description or ""),
            ]).lower()
            if any(alias and alias in haystack for alias in aliases):
                return True
        return False

    def explicit_zero_goal_run(
        process: Mapping[str, Any],
        output: str,
        json_info: Mapping[str, Any],
        parsed_count: int,
    ) -> bool:
        return bool(
            not process.get("timed_out")
            and process.get("return_code") == 0
            and parsed_count == 0
            and re.search(r"\[wp\]\s+Warning:\s+No goal generated", output, re.IGNORECASE)
            and str(json_info.get("parse_status") or "") in {
                "NOT_CREATED", "EMPTY", "UNSUPPORTED_SHAPE", "SUCCESS"
            }
        )

    def run_one(
        shard: ProofShard,
        *,
        proof_timeout: Optional[int] = None,
        process_limit: Optional[int] = None,
        attempt_kind: str = "INITIAL",
        retry_of: str = "",
    ) -> Dict[str, Any]:
        effective_wp_timeout = int(proof_timeout if proof_timeout is not None else timeout)
        effective_process_timeout = int(process_limit if process_limit is not None else shard_timeout)
        suffix = "" if attempt_kind == "INITIAL" else f"__{attempt_kind.lower()}"
        shard_dir = workdir / "shards" / (shard.shard_id.replace(":", "_") + suffix)
        shard_dir.mkdir(parents=True, exist_ok=True)
        shard_source = shard_dir / source_path.name
        shard_json = shard_dir / "wp_goals.json"
        # Hard links avoid repeatedly copying a large translation unit while
        # retaining isolated relative JSON paths for concurrent Frama-C runs.
        try:
            os.link(source_path, shard_source)
        except OSError:
            shutil.copyfile(source_path, shard_source)
        command = _build_wp_command(
            framac_bin=str(_setting("FRAMA_C_BIN", "frama-c")),
            source_name=shard_source.name,
            json_name=shard_json.name,
            timeout=effective_wp_timeout,
            wp_model=wp_model,
            provers=provers,
            smoke_tests=(
                smoke_tests if shard.smoke_tests is None else bool(shard.smoke_tests)
            ),
            enable_rte=enable_rte,
            extra_args=[*extra_args, *shard.extra_wp_args],
            functions=shard.functions,
            properties=shard.properties,
            exclude_lemmas=False,
            include_report=False,
        )
        process = _run_process(command, effective_process_timeout, shard_dir)
        stdout = str(process.get("stdout") or "")
        stderr = str(process.get("stderr") or "")
        output = stdout + ("\n" if stdout and stderr else "") + stderr
        diagnostics = _diagnostics_from_output(output, module)
        parsed_goals, json_info, json_diags = parse_wp_json_report(shard_json, source_map)
        diagnostics.extend(json_diags)
        _, report_info = parse_report_text(output, source_map)
        wp_stats = dict(report_info.get("wp_statistics") or {})
        scheduled = _as_int(wp_stats.get("scheduled_wp_goals"))
        parsed_count = len(parsed_goals)
        zero_goal = explicit_zero_goal_run(process, output, json_info, parsed_count)
        if zero_goal:
            scheduled = 0
            count_matches = True
            json_info = dict(json_info)
            json_info["parse_status"] = "SUCCESS_ZERO_GOALS"
            json_info["errors"] = []
        else:
            count_matches = scheduled is not None and scheduled == parsed_count
        returned_ids = {goal.goal_id for goal in parsed_goals}
        expected_ids = set(shard.expected_goal_ids)
        missing_expected_ids = sorted(expected_ids - returned_ids) if expected_ids else []
        unexpected_goal_ids = sorted(returned_ids - expected_ids) if expected_ids else []
        exact_expected_coverage = bool(
            not expected_ids or (not missing_expected_ids and not unexpected_goal_ids)
        )
        unexpected_functions = sorted({
            goal.function
            for goal in parsed_goals
            if shard.functions and goal.function and goal.function not in set(shard.functions)
        })
        missing_required_tags = [
            tag for tag in shard.required_tags
            if not selector_tag_observed(tag, parsed_goals)
        ]
        missing_required_categories = [
            category for category in shard.required_categories
            if not selector_category_observed(category, parsed_goals)
        ]
        selector_coverage_complete = not (
            missing_required_tags or missing_required_categories
        )
        parse_complete = str(json_info.get("parse_status") or "") in {
            "SUCCESS", "SUCCESS_ZERO_GOALS"
        }
        complete = bool(
            not process.get("timed_out")
            and process.get("return_code") == 0
            and parse_complete
            and int(json_info.get("num_skipped_wp_goals") or 0) == 0
            and count_matches
            and exact_expected_coverage
            and selector_coverage_complete
            and not unexpected_functions
        )
        if scheduled is None and not zero_goal:
            diagnostics.append(VerificationDiagnostic(
                category="SHARD_SCHEDULE_COUNT_MISSING",
                severity="error",
                message=(f"Could not recover the scheduled WP goal count for shard {shard.shard_id}; "
                         "the shard cannot be certified complete."),
            ))
        if unexpected_functions:
            diagnostics.append(VerificationDiagnostic(
                category="SHARD_FUNCTION_LEAKAGE",
                severity="error",
                message=(f"Shard {shard.shard_id} returned goals for unselected functions: "
                         + ", ".join(unexpected_functions[:20])),
            ))
        if expected_ids and not exact_expected_coverage:
            diagnostics.append(VerificationDiagnostic(
                category="PROPERTY_SHARD_COVERAGE_MISMATCH",
                severity="error",
                message=(
                    f"Property shard {shard.shard_id} did not exactly cover its targeted inventory: "
                    f"missing={len(missing_expected_ids)}, unexpected={len(unexpected_goal_ids)}."
                ),
                raw="\n".join(missing_expected_ids[:100] + unexpected_goal_ids[:100]),
            ))
        if not selector_coverage_complete:
            diagnostics.append(VerificationDiagnostic(
                category="SOURCE_SELECTOR_COVERAGE_MISMATCH",
                severity="error",
                message=(
                    f"Shard {shard.shard_id} did not emit goals for all source selectors: "
                    f"missing_tags={missing_required_tags}, "
                    f"missing_categories={missing_required_categories}."
                ),
            ))
        return {
            "shard": shard,
            "complete": complete,
            "goals": parsed_goals,
            "process": process,
            "json_info": json_info,
            "report_info": report_info,
            "diagnostics": diagnostics,
            "command": command,
            "output": output,
            "json_path": shard_json,
            "scheduled_goals": scheduled,
            "parsed_goals": parsed_count,
            "count_matches": count_matches,
            "missing_expected_goal_ids": missing_expected_ids,
            "unexpected_goal_ids": unexpected_goal_ids,
            "exact_expected_coverage": exact_expected_coverage,
            "unexpected_functions": unexpected_functions,
            "zero_goal": zero_goal,
            "missing_required_tags": missing_required_tags,
            "missing_required_categories": missing_required_categories,
            "selector_coverage_complete": selector_coverage_complete,
            "attempt_kind": attempt_kind,
            "retry_of": retry_of,
            "effective_wp_timeout": effective_wp_timeout,
            "effective_process_timeout": effective_process_timeout,
        }

    def record_attempt(result: Mapping[str, Any]) -> None:
        nonlocal completed_attempts
        shard = result["shard"]
        process = result["process"]
        attempt = {
            **shard.to_dict(),
            "complete": bool(result.get("complete")),
            "attempt_kind": str(result.get("attempt_kind") or "INITIAL"),
            "retry_of": str(result.get("retry_of") or ""),
            "effective_wp_timeout": int(result.get("effective_wp_timeout") or timeout),
            "effective_process_timeout": int(result.get("effective_process_timeout") or shard_timeout),
            "return_code": process.get("return_code"),
            "timed_out": bool(process.get("timed_out")),
            "duration_seconds": float(process.get("duration_seconds") or 0.0),
            "scheduled_goals": result.get("scheduled_goals"),
            "num_parsed_goals": int(result.get("parsed_goals") or 0),
            "goal_count_matches": bool(result.get("count_matches")),
            "exact_expected_coverage": bool(result.get("exact_expected_coverage", True)),
            "num_missing_expected_goals": len(result.get("missing_expected_goal_ids") or []),
            "num_unexpected_goals": len(result.get("unexpected_goal_ids") or []),
            "json_parse_status": result.get("json_info", {}).get("parse_status"),
            "numeric_literals_repaired": int(result.get("json_info", {}).get("numeric_literals_repaired") or 0),
            "unexpected_functions": list(result.get("unexpected_functions") or []),
            "zero_goal": bool(result.get("zero_goal")),
            "selector_coverage_complete": bool(
                result.get("selector_coverage_complete", True)
            ),
            "missing_required_tags": list(
                result.get("missing_required_tags") or []
            ),
            "missing_required_categories": list(
                result.get("missing_required_categories") or []
            ),
            "command": list(result.get("command") or []),
            "stdout_tail": _truncate(str(process.get("stdout") or ""), int(_setting("WP_CAPTURE_TAIL_CHARS", 8000))),
            "stderr_tail": _truncate(str(process.get("stderr") or ""), int(_setting("WP_CAPTURE_TAIL_CHARS", 8000))),
        }
        with lock:
            attempts.append(attempt)
            outputs.append(str(result.get("output") or ""))
            all_diagnostics.extend(result.get("diagnostics") or [])
            json_path = Path(result["json_path"])
            if json_path.exists():
                raw_json_paths.append((shard.shard_id, json_path))
            completed_attempts += 1
            if not silent:
                elapsed = time.monotonic() - proof_started
                print(
                    f"[Stage A] shard_attempt={completed_attempts} kind={attempt['attempt_kind']} "
                    f"functions={len(shard.functions)} goals={attempt['num_parsed_goals']} "
                    f"complete={attempt['complete']} shard_time={attempt['duration_seconds']:.2f}s "
                    f"elapsed={elapsed:.2f}s",
                    flush=True,
                )

    def run_adaptive(shard: ProofShard) -> List[Dict[str, Any]]:
        result = run_one(shard)
        record_attempt(result)
        if result["complete"]:
            return [result]
        process = result["process"]
        should_split_functions = bool(
            process.get("timed_out")
            and len(shard.functions) > 1
            and not shard.properties
            and shard.depth < max_split_depth
        )
        should_split_properties = bool(
            process.get("timed_out")
            and shard.coverage_role == "HEAVY_NAMED_PROPERTIES"
            and len(shard.properties) > 1
            and shard.depth < max_split_depth
        )
        if should_split_functions:
            children = split_source_shard(shard, function_costs)
            leaves: List[Dict[str, Any]] = []
            for child in children:
                leaves.extend(run_adaptive(child))
            return leaves
        if should_split_properties:
            children = split_property_shard(shard)
            leaves = []
            for child in children:
                leaves.extend(run_adaptive(child))
            return leaves
        return [result]

    leaf_results: List[Dict[str, Any]] = []
    workers = max(1, min(int(shard_jobs), len(initial_shards) or 1))
    if not silent:
        print(
            f"[Stage A] functions={len(functions)} shards={len(initial_shards)} "
            f"jobs={workers} scan={scan_seconds:.3f}s",
            flush=True,
        )
    if workers == 1:
        for shard in initial_shards:
            leaf_results.extend(run_adaptive(shard))
    else:
        with ThreadPoolExecutor(max_workers=workers) as executor:
            future_map = {executor.submit(run_adaptive, shard): shard for shard in initial_shards}
            for future in as_completed(future_map):
                try:
                    leaf_results.extend(future.result())
                except Exception as error:  # fail closed without losing other shards
                    shard = future_map[future]
                    all_diagnostics.append(VerificationDiagnostic(
                        category="SHARD_DRIVER_ERROR",
                        severity="fatal",
                        message=f"Unhandled shard driver error for {shard.shard_id}: {error}",
                    ))
                    leaf_results.append({
                        "shard": shard,
                        "complete": False,
                        "goals": [],
                        "process": {"timed_out": False, "return_code": None, "duration_seconds": 0.0},
                        "scheduled_goals": None,
                        "parsed_goals": 0,
                        "count_matches": False,
                    })
    # StageA.4.4 bounded deterministic proof rescue.  This is deliberately
    # separate from candidate synthesis: the same source/specification is rerun
    # with a larger proof budget only for atomic outer timeouts or explicitly
    # inconclusive WP outcomes.
    retry_enabled = bool(_setting("WP_ADAPTIVE_RETRY_ENABLED", True))
    retry_max_shards = max(0, int(_setting("WP_ADAPTIVE_RETRY_MAX_SHARDS", 4)))
    retry_max_rounds = max(0, int(_setting("WP_ADAPTIVE_RETRY_MAX_ROUNDS", 1)))
    retry_multiplier = max(1.0, float(_setting("WP_ADAPTIVE_RETRY_TIMEOUT_MULTIPLIER", 2.0)))
    retry_process_multiplier = max(1.0, float(_setting("WP_ADAPTIVE_RETRY_PROCESS_MULTIPLIER", 1.5)))
    retry_max_wp_timeout = max(int(timeout), int(_setting("WP_ADAPTIVE_RETRY_MAX_WP_TIMEOUT", 45)))
    retry_max_shard_timeout = max(int(shard_timeout), int(_setting("WP_ADAPTIVE_RETRY_MAX_SHARD_TIMEOUT", 420)))
    retry_run_budget = max(0.0, float(_setting("WP_ADAPTIVE_RETRY_RUN_BUDGET_SECONDS", 120)))
    retry_max_inconclusive = max(1, int(_setting("WP_ADAPTIVE_RETRY_MAX_INCONCLUSIVE_GOALS", 6)))
    retry_verdicts = tuple(
        str(value).upper() for value in _setting(
            "WP_ADAPTIVE_RETRY_VERDICTS",
            ("TIMEOUT", "UNKNOWN", "STEPOUT", "NO_RESULT", "FAILED"),
        )
        if str(value).strip()
    )
    retry_statistics: Dict[str, Any] = {
        "policy_version": PROOF_BUDGET_POLICY_VERSION,
        "enabled": retry_enabled,
        "base_wp_timeout": int(timeout),
        "base_shard_timeout": int(shard_timeout),
        "max_wp_timeout": retry_max_wp_timeout,
        "max_shard_timeout": retry_max_shard_timeout,
        "run_budget_seconds": retry_run_budget,
        "retry_verdicts": list(retry_verdicts),
        "num_candidate_shards": 0,
        "num_retry_attempts": 0,
        "num_rescued_shards": 0,
        "num_rescued_goals": 0,
        "retry_seconds": 0.0,
        "budget_exhausted": False,
    }
    if retry_enabled and retry_max_shards > 0 and retry_max_rounds > 0 and retry_run_budget > 0:
        retry_candidates: List[Tuple[Tuple[int, int, int, str], int]] = []
        for index, result in enumerate(leaf_results):
            shard = result.get("shard")
            if not isinstance(shard, ProofShard):
                continue
            process = result.get("process") or {}
            if not result.get("complete"):
                if process.get("timed_out"):
                    retry_candidates.append(((0, len(shard.functions), len(shard.properties), shard.shard_id), index))
                continue
            inconclusive = _retryable_non_smoke_goals(
                result.get("goals") or [], retry_verdicts, limit=retry_max_inconclusive
            )
            if inconclusive:
                # Prefer narrow shards and those with fewer unresolved goals.
                retry_candidates.append(((1, len(shard.functions), len(inconclusive), shard.shard_id), index))
        retry_candidates.sort(key=lambda item: item[0])
        retry_statistics["num_candidate_shards"] = len(retry_candidates)
        retry_started = time.monotonic()
        for _, index in retry_candidates[:retry_max_shards]:
            current = leaf_results[index]
            shard = current["shard"]
            changed = False
            for retry_round in range(1, retry_max_rounds + 1):
                elapsed_retry = time.monotonic() - retry_started
                remaining = retry_run_budget - elapsed_retry
                if remaining < 1.0:
                    retry_statistics["budget_exhausted"] = True
                    break
                if current.get("complete"):
                    inconclusive = _retryable_non_smoke_goals(
                        current.get("goals") or [], retry_verdicts,
                        limit=retry_max_inconclusive,
                    )
                    if not inconclusive:
                        break
                elif not (current.get("process") or {}).get("timed_out"):
                    break
                effective_wp_timeout = min(
                    retry_max_wp_timeout,
                    max(int(timeout) + 1, int(round(int(timeout) * (retry_multiplier ** retry_round)))),
                )
                effective_process_timeout = min(
                    retry_max_shard_timeout,
                    max(int(shard_timeout) + 1, int(round(int(shard_timeout) * (retry_process_multiplier ** retry_round)))),
                    max(1, int(remaining)),
                )
                retry_shard = shard
                focused_retry = False
                if current.get("complete"):
                    unresolved = _retryable_non_smoke_goals(
                        current.get("goals") or [], retry_verdicts,
                        limit=retry_max_inconclusive,
                    )
                    unresolved_functions = sorted({
                        str(goal.function) for goal in unresolved if str(goal.function)
                    })
                    if unresolved_functions and (
                        not shard.functions or set(unresolved_functions) != set(shard.functions)
                    ):
                        retry_shard = ProofShard(
                            shard_id=f"{shard.shard_id}:proof_rescue",
                            functions=unresolved_functions,
                            properties=list(shard.properties),
                            expected_goal_ids=[],
                            depth=shard.depth,
                            parent_id=shard.shard_id,
                            smoke_tests=shard.smoke_tests,
                            coverage_role="PROOF_RESCUE_FOCUSED",
                            required_tags=list(shard.required_tags),
                            required_categories=list(shard.required_categories),
                            extra_wp_args=list(shard.extra_wp_args),
                        )
                        focused_retry = True
                retried = run_one(
                    retry_shard,
                    proof_timeout=effective_wp_timeout,
                    process_limit=effective_process_timeout,
                    attempt_kind=f"RETRY{retry_round}",
                    retry_of=shard.shard_id,
                )
                record_attempt(retried)
                retry_statistics["num_retry_attempts"] += 1
                accept = False
                rescued = 0
                replacement = retried
                if retried.get("complete") and not current.get("complete"):
                    accept = True
                    rescued = len(_retryable_non_smoke_goals(
                        current.get("goals") or [], retry_verdicts
                    ))
                    if rescued == 0:
                        rescued = sum(
                            1 for goal in retried.get("goals") or []
                            if not goal.smoke and str(goal.verdict).upper() not in set(retry_verdicts)
                        )
                elif retried.get("complete") and current.get("complete") and focused_retry:
                    merged_retry_goals, rescued = _merge_retry_improvements(
                        current.get("goals") or [], retried.get("goals") or [], retry_verdicts
                    )
                    accept = rescued > 0
                    if accept:
                        replacement = {**current, "goals": merged_retry_goals}
                elif retried.get("complete") and current.get("complete"):
                    accept, rescued = _retry_improves(
                        current.get("goals") or [], retried.get("goals") or [], retry_verdicts
                    )
                if accept:
                    current = replacement
                    changed = True
                    retry_statistics["num_rescued_goals"] += int(rescued)
                else:
                    break
            if changed:
                leaf_results[index] = current
                retry_statistics["num_rescued_shards"] += 1
        retry_statistics["retry_seconds"] = time.monotonic() - retry_started

    proof_wall_seconds = time.monotonic() - proof_started

    merge_started = time.monotonic()
    complete_leaf_results = [result for result in leaf_results if result.get("complete")]
    merged_goals, goal_merge_info = merge_elementary_goals(
        [result.get("goals") or [] for result in complete_leaf_results]
    )
    expected_functions = {item.name for item in functions}
    normal_expected_functions = {item.name for item in normal_functions}
    normal_complete_functions = {
        function
        for result in complete_leaf_results
        if result["shard"].coverage_role == "FUNCTION_SCOPE"
        for function in result["shard"].functions
    }
    normal_function_coverage_exact = normal_complete_functions == normal_expected_functions

    heavy_property_coverage: Dict[str, Dict[str, Any]] = {}
    heavy_property_coverage_complete = heavy_manifest_all_complete
    for function_name, manifest in heavy_manifest_by_function.items():
        relevant = [
            result for result in leaf_results
            if function_name in result["shard"].functions
            and str(result["shard"].coverage_role).startswith("HEAVY_")
        ]
        complete_relevant = [result for result in relevant if result.get("complete")]
        covered_tags = {
            tag
            for result in complete_relevant
            for tag in result["shard"].required_tags
        }
        covered_categories = {
            category
            for result in complete_relevant
            for category in result["shard"].required_categories
        }
        expected_tags = set(manifest.get("named_tags") or [])
        expected_categories = set(manifest.get("untagged_categories") or [])
        infrastructure_present = any(
            result["shard"].coverage_role == "HEAVY_INFRASTRUCTURE"
            and result.get("complete")
            for result in relevant
        )
        exact = bool(
            manifest.get("manifest_complete")
            and relevant
            and all(result.get("complete") for result in relevant)
            and covered_tags == expected_tags
            and covered_categories == expected_categories
            and infrastructure_present
        )
        heavy_property_coverage[function_name] = {
            "manifest_complete": bool(manifest.get("manifest_complete")),
            "expected_tags": len(expected_tags),
            "covered_tags": len(covered_tags),
            "missing_tags": sorted(expected_tags - covered_tags),
            "expected_untagged_categories": sorted(expected_categories),
            "covered_untagged_categories": sorted(covered_categories),
            "missing_categories": sorted(expected_categories - covered_categories),
            "infrastructure_present": infrastructure_present,
            "num_leaf_shards": len(relevant),
            "num_complete_leaf_shards": len(complete_relevant),
            "exact": exact,
        }
        heavy_property_coverage_complete = heavy_property_coverage_complete and exact

    function_coverage_exact = bool(
        normal_function_coverage_exact
        and heavy_property_coverage_complete
        and (normal_expected_functions | set(heavy_manifest_by_function)) == expected_functions
    )
    global_results = [
        result for result in leaf_results
        if result["shard"].coverage_role == "GLOBAL_LEMMA"
    ]
    global_complete = bool(
        (not has_global_lemmas)
        or (global_results and all(result.get("complete") for result in global_results))
    )
    all_leaf_complete = bool(
        heavy_manifest_all_complete
        and bool(leaf_results)
        and all(result.get("complete") for result in leaf_results)
    )
    if requested_focus_properties:
        function_coverage_exact = all_leaf_complete
    conflicting = list(goal_merge_info.get("conflicting_goal_ids") or [])
    scheduled_values = [result.get("scheduled_goals") for result in complete_leaf_results]
    scheduled_known = all(value is not None for value in scheduled_values)
    all_shard_counts_match = all(
        bool(result.get("count_matches")) for result in complete_leaf_results
    )
    raw_goal_record_count = sum(
        int(result.get("parsed_goals") or 0) for result in complete_leaf_results
    )
    parsed_goal_count = len(merged_goals)
    duplicate_goal_records = int(
        goal_merge_info.get("num_duplicate_goal_records") or 0
    )
    exact_goal_accounting = bool(
        all_leaf_complete
        and function_coverage_exact
        and global_complete
        and scheduled_known
        and all_shard_counts_match
        and not conflicting
        and raw_goal_record_count - duplicate_goal_records == parsed_goal_count
    )
    expected_goal_count = parsed_goal_count if exact_goal_accounting else None
    proof_demand_coverage = _proof_demand_coverage(
        [item.name for item in functions], merged_goals,
        full_translation_unit_coverage=not focused_scope,
        scope_mode=scope_mode,
    )
    direct_certification = _direct_certification_summary(
        merged_goals, focused_scope=focused_scope,
        scope_complete=exact_goal_accounting, scope_mode=scope_mode,
    )
    merge_seconds = time.monotonic() - merge_started

    combined_output = "\n\n".join(outputs)
    sound_diagnostics, soundness = _soundness_assessment(
        combined_output, require_rte_guards=require_rte_guards
    )
    all_diagnostics.extend(sound_diagnostics)
    if require_json and not exact_goal_accounting:
        all_diagnostics.append(VerificationDiagnostic(
            category="FAST_PARTITION_COVERAGE_INCOMPLETE",
            severity="error",
            message=(
                "Fast function/property-partitioned WP acquisition was incomplete: "
                f"all_leaf_complete={all_leaf_complete}, "
                f"function_coverage_exact={function_coverage_exact}, "
                f"global_lemma_shard_complete={global_complete}, "
                f"heavy_manifest_complete={heavy_manifest_all_complete}, "
                f"heavy_property_coverage_complete={heavy_property_coverage_complete}, "
                f"all_shard_counts_match={all_shard_counts_match}, "
                f"raw_records={raw_goal_record_count}, merged={parsed_goal_count}, "
                f"duplicates={duplicate_goal_records}, conflicts={len(conflicting)}."
            ),
        ))

    merged_smoke = [goal for goal in merged_goals if goal.smoke]
    smoke_pass_fields_complete = all(isinstance(goal.raw.get("passed"), bool) for goal in merged_smoke)
    smoke_enabled_results = [
        result for result in complete_leaf_results
        if (
            smoke_tests
            if result["shard"].smoke_tests is None
            else bool(result["shard"].smoke_tests)
        )
    ]
    expected_smoke_values = []
    for result in smoke_enabled_results:
        value = _as_int(
            (result.get("report_info", {}).get("wp_statistics") or {}).get(
                "total_smoke_tests"
            )
        )
        if value is None and result.get("zero_goal"):
            value = 0
        expected_smoke_values.append(value)
    expected_smoke_known = (not smoke_tests) or all(
        value is not None for value in expected_smoke_values
    )
    expected_smoke = (
        sum(int(value or 0) for value in expected_smoke_values)
        if expected_smoke_known else None
    )
    smoke_count_matches = expected_smoke is None or expected_smoke == len(merged_smoke)
    smoke_complete = bool(
        not smoke_tests
        or (
            exact_goal_accounting
            and smoke_pass_fields_complete
            and smoke_count_matches
        )
    )

    accounting = {
        "authoritative_goal_source": "WP_JSON" if merged_goals or exact_goal_accounting else "NONE",
        "num_expected_wp_goals": expected_goal_count,
        "num_expected_wp_json_goals": expected_goal_count,
        "wp_json_goal_count_basis": "union_of_complete_shard_goal_ids",
        "num_scheduled_wp_goals": expected_goal_count,
        "num_summary_total_wp_goals": None,
        "num_raw_wp_goals": raw_goal_record_count,
        "num_parsed_wp_goals": parsed_goal_count,
        "num_duplicate_wp_goal_records": duplicate_goal_records,
        "num_skipped_wp_goals": 0,
        "wp_goal_count_matches_stdout": exact_goal_accounting,
        "goal_accounting_complete": exact_goal_accounting,
        "num_expected_report_properties": None,
        "num_parsed_report_properties": 0,
        "property_accounting_complete": False,
        "num_expected_smoke_tests": expected_smoke,
        "num_parsed_smoke_goals": len(merged_smoke),
        "smoke_assessment_complete": smoke_complete,
        "impact_accounting_complete": exact_goal_accounting,
        "function_partition_complete": function_coverage_exact,
        "global_lemma_partition_complete": global_complete,
        "full_translation_unit_coverage": not focused_scope,
        "certification_scope_complete": exact_goal_accounting,
        "certification_scope_mode": scope_mode,
    }

    total_repairs = sum(int(item.get("numeric_literals_repaired") or 0) for item in attempts)
    merged_json_info: Dict[str, Any] = {
        "requested_path": "<parallel-shards>/wp_goals.json",
        "actual_path": None,
        "file_created": bool(merged_goals),
        "file_size": 0,
        "sha256": "",
        "parse_status": "SUCCESS" if exact_goal_accounting else ("PARTIAL" if merged_goals else "NOT_CREATED"),
        "encoding": "JSON_FAST_PARTITIONED",
        "top_level_type": "list",
        "strict_json_valid": total_repairs == 0,
        "compatibility_mode": "OCAML_TRAILING_DECIMAL_POINT" if total_repairs else None,
        "numeric_literals_repaired": total_repairs,
        "num_raw_wp_goals": raw_goal_record_count,
        "num_parsed_wp_goals": parsed_goal_count,
        "num_duplicate_wp_goal_records": duplicate_goal_records,
        "num_skipped_wp_goals": 0,
        "errors": [] if exact_goal_accounting else ["Partition coverage or shard accounting is incomplete."],
    }
    archive_info: Dict[str, Any] = {
        "requested": bool(wp_json_archive_path),
        "path": None,
        "copied": False,
        "error": "",
        "archive_kind": "MERGED_FAST_PARTITIONED_JSON",
    }
    if wp_json_archive_path:
        archive_path = Path(wp_json_archive_path).expanduser().resolve()
        archive_info["path"] = str(archive_path)
        try:
            archive_path.parent.mkdir(parents=True, exist_ok=True)
            archive_path.write_text(
                json.dumps([dict(goal.raw) for goal in merged_goals], ensure_ascii=False, indent=2),
                encoding="utf-8",
            )
            archive_info["copied"] = True
            archive_info["file_size"] = archive_path.stat().st_size
            archive_info["sha256"] = source_fingerprint(archive_path.read_text(encoding="utf-8"))
            merged_json_info["actual_path"] = str(archive_path)
            merged_json_info["file_size"] = archive_info["file_size"]
            merged_json_info["sha256"] = archive_info["sha256"]
        except OSError as error:
            archive_info["error"] = str(error)
            all_diagnostics.append(VerificationDiagnostic(
                category="WP_JSON_ARCHIVE",
                severity="warning",
                message=f"Could not archive merged WP JSON: {error}",
            ))

    proof_subprocess_sum = sum(
        float(item.get("duration_seconds") or 0.0) for item in attempts
    )
    subprocess_sum = (
        float(frontend_result.get("duration_seconds") or 0.0)
        + proof_subprocess_sum
    )
    slowest = sorted(attempts, key=lambda item: float(item.get("duration_seconds") or 0.0), reverse=True)[:10]
    total_seconds = time.monotonic() - total_started
    performance = {
        "total_seconds": total_seconds,
        "frontend_seconds": frontend_seconds,
        "source_scan_seconds": scan_seconds,
        "planning_seconds": planning_seconds,
        "heavy_manifest_planning_seconds": heavy_planning_seconds,
        "heavy_inventory_seconds": 0.0,
        "heavy_inventory_subprocess_sum_seconds": 0.0,
        "proof_wall_seconds": proof_wall_seconds,
        "proof_subprocess_sum_seconds": proof_subprocess_sum,
        "subprocess_sum_seconds": subprocess_sum,
        "merge_seconds": merge_seconds,
        "parallel_jobs": workers,
        "initial_shards": len(initial_shards),
        "heavy_function_inventories": 0,
        "heavy_property_manifests": len(heavy_manifest_records),
        "heavy_property_shards": sum(
            int(item.get("num_shards") or 0) for item in heavy_manifest_records
        ),
        "shard_attempts": len(attempts),
        "retry_attempts": int(retry_statistics.get("num_retry_attempts") or 0),
        "retry_rescued_shards": int(retry_statistics.get("num_rescued_shards") or 0),
        "retry_rescued_goals": int(retry_statistics.get("num_rescued_goals") or 0),
        "retry_seconds": float(retry_statistics.get("retry_seconds") or 0.0),
        "goals_per_proof_wall_second": (parsed_goal_count / proof_wall_seconds) if proof_wall_seconds > 0 else None,
        "parallel_utilization_ratio": (
            proof_subprocess_sum / (proof_wall_seconds * workers)
            if proof_wall_seconds > 0 and workers > 0 else None
        ),
        "slowest_shards": [
            {
                "shard_id": item.get("shard_id"),
                "functions": item.get("functions"),
                "duration_seconds": item.get("duration_seconds"),
                "num_parsed_goals": item.get("num_parsed_goals"),
                "complete": item.get("complete"),
            }
            for item in slowest
        ],
    }

    process_result: Dict[str, Any] = {
        "return_code": 0 if exact_goal_accounting else 1,
        "timed_out": bool(
            any(
                bool(result.get("process", {}).get("timed_out"))
                for result in leaf_results
                if not result.get("complete")
            )
        ),
        "duration_seconds": total_seconds,
    }
    if any(result.get("process", {}).get("tool_missing") for result in leaf_results):
        process_result["tool_missing"] = True
    if any(result.get("process", {}).get("tool_error") for result in leaf_results):
        process_result["tool_error"] = True

    capture_total = int(_setting("WP_CAPTURE_TOTAL_CHARS", 180000))
    capture_tail = int(_setting("WP_CAPTURE_TAIL_CHARS", 8000))
    output_sections = []
    for item in sorted(attempts, key=lambda value: (int(value.get("depth") or 0), str(value.get("shard_id") or ""))):
        output_sections.append(
            f"=== SHARD {item.get('shard_id')} complete={item.get('complete')} ===\n"
            + str(item.get("stdout_tail") or "")
            + ("\n" + str(item.get("stderr_tail") or "") if item.get("stderr_tail") else "")
        )
    captured_stdout = _truncate("\n\n".join(output_sections), capture_total)

    metadata = {
        "requested_smoke_tests": bool(smoke_tests),
        "require_json_report": require_json,
        "allow_text_fallback": False,
        "capabilities": {
            key: bool(capabilities.get(key)) for key in (
                "wp_report_json", "wp_smoke_tests", "wp_fct", "wp_prop", "wp_rte"
            )
        },
        "working_directory": str(workdir) if keep_temps else None,
        "acquisition": {
            "mode": "FAST_FUNCTION_PARTITIONED",
            "scope": scope_record,
            "coverage_basis": (
                "FRAMAC_NORMALIZED_FUNCTION_PARTITION_PLUS_SOURCE_PROPERTY_MANIFEST"
            ),
            "frontend": {
                "complete": frontend_complete,
                "command": frontend_command,
                "return_code": frontend_result.get("return_code"),
                "timed_out": bool(frontend_result.get("timed_out")),
                "duration_seconds": frontend_seconds,
                "cache_hit": frontend_cache_hit,
                "cache_key": frontend_cache_key,
                "source_function_count": len(source_functions),
                "normalized_function_count": len(normalized_functions),
                "missing_source_functions": missing_after_preprocessing,
                "normalized_source_size": normalized_path.stat().st_size if normalized_path.exists() else 0,
            },
            "plan": plan_info,
            "heavy_function_inventories": [],
            "heavy_property_manifests": heavy_manifest_records,
            "heavy_property_coverage": heavy_property_coverage,
            "heavy_manifest_all_complete": heavy_manifest_all_complete,
            "heavy_inventory_all_complete": True,
            "attempts": sorted(attempts, key=lambda item: (int(item.get("depth") or 0), str(item.get("shard_id") or ""))),
            "all_leaf_shards_complete": all_leaf_complete,
            "function_coverage_exact": function_coverage_exact,
            "global_lemma_shard_complete": global_complete,
            "max_split_depth": max_split_depth,
            "max_functions_per_shard": max_functions_per_shard,
        },
        "wp_json": merged_json_info,
        "wp_json_archive": archive_info,
        "report": {
            "enabled": False,
            "reason": "Report plugin omitted from proof shards to reduce runtime; WP JSON is authoritative.",
            "num_parsed_report_properties": 0,
            "property_accounting_complete": False,
        },
        "soundness": soundness,
        "smoke_profile": {
            "mode": (
                "SCALABLE_HEAVY_NO_DEAD_CODE"
                if smoke_tests and heavy_functions
                else ("FULL" if smoke_tests else "DISABLED")
            ),
            "heavy_functions": sorted(item.name for item in heavy_functions),
            "dead_code_enabled_for_heavy": False if smoke_tests and heavy_functions else bool(smoke_tests),
            "dead_call_enabled": bool(smoke_tests),
            "loop_smoke_enabled": bool(smoke_tests),
            # Full non-vacuity certification requires the complete standard
            # smoke profile.  Scalable heavy-function runs remain valid for
            # proof-impact comparison but are explicitly not full certificates.
            "certification_complete": not bool(smoke_tests and heavy_functions),
        },
        "proof_service": {
            "policy_version": PROOF_SERVICE_POLICY_VERSION,
            "goal_identity_policy_version": GOAL_IDENTITY_POLICY_VERSION,
            "diagnostic_policy_version": DIAGNOSTIC_POLICY_VERSION,
            "scope": scope_record,
            "retry_statistics": retry_statistics,
            "direct_certification": direct_certification,
            "composition_regression_interface": "obligation_diff.py",
        },
        "proof_demand_coverage": proof_demand_coverage,
        "performance": performance,
    }
    representative_command = [
        "<parallel-frama-c-wp>",
        f"functions={len(functions)}",
        f"initial_shards={len(initial_shards)}",
        f"jobs={workers}",
    ]
    return _finalize_report(
        module_name=module_name,
        module=module,
        code_with_spec=code_with_spec,
        original_source_path=original_source_path,
        source_path=source_path,
        command=representative_command,
        process_result=process_result,
        goals=merged_goals,
        report_properties=[],
        diagnostics=all_diagnostics,
        accounting=accounting,
        timeout=timeout,
        process_timeout=shard_timeout,
        wp_model=wp_model,
        provers=provers,
        smoke_tests=smoke_tests,
        tool_version=str(capabilities.get("version") or ""),
        stdout=captured_stdout,
        stderr="",
        metadata=metadata,
        include_raw_output=include_raw_output,
        silent=True,
        keep_temps=keep_temps,
        workdir=workdir,
        config_extra_args=[
            *extra_args,
            *(["-wp-rte"] if enable_rte else []),
            f"<pipeline={PIPELINE_ID}>",
            "<heavy-smoke-profile=no-dead-code>",
            f"<scope-mode={scope_mode}>",
            f"<focus-functions={','.join(requested_focus_functions)}>",
            f"<focus-properties={','.join(requested_focus_properties)}>",
            f"<adaptive-retry={int(retry_enabled)}>",
            f"<retry-max-shards={retry_max_shards}>",
            f"<retry-max-rounds={retry_max_rounds}>",
            f"<retry-timeout-multiplier={retry_multiplier}>",
            f"<retry-max-wp-timeout={retry_max_wp_timeout}>",
        ],
    )

def verify_file_by_framac_wp_with_obligations(
    code_with_spec: str,
    module_name: str,
    timeout: int = 15,
    process_timeout: Optional[int] = None,
    silent: bool = False,
    smoke_tests: bool = True,
    wp_model: Optional[str] = None,
    provers: Optional[Sequence[str] | str] = None,
    extra_args: Optional[Sequence[str]] = None,
    original_source: Optional[str] = None,
    original_source_path: str = "",
    source_map: Optional[SourceMap] = None,
    keep_temps: bool = False,
    include_raw_output: bool = True,
    require_json_report: Optional[bool] = None,
    allow_text_fallback: Optional[bool] = None,
    wp_json_archive_path: Optional[str] = None,
    *,
    shard_mode: Optional[str] = None,
    shard_size: Optional[int] = None,
    shard_jobs: Optional[int] = None,
    shard_timeout: Optional[int] = None,
    inventory_timeout: Optional[int] = None,
    property_batch_size: Optional[int] = None,
    adaptive_shard_split: Optional[bool] = None,
    max_shard_depth: Optional[int] = None,
    shard_json_archive_dir: Optional[str] = None,
    enable_rte: Optional[bool] = None,
    require_rte_guards: Optional[bool] = None,
    focus_functions: Optional[Sequence[str]] = None,
    focus_properties: Optional[Sequence[str]] = None,
) -> Dict[str, Any]:
    """Run the Stage A.4.4 proof-service over the stable V4 acquisition pipeline.

    Legacy sharding parameters remain accepted so existing callers do not
    break, but they no longer select multiple acquisition modes.  Performance
    controls come from ``settings.py`` or environment variables.
    """
    del shard_mode, inventory_timeout, property_batch_size, adaptive_shard_split, shard_json_archive_dir
    framac_bin = str(_setting("FRAMA_C_BIN", os.environ.get("FRAMA_C_BIN", "frama-c")))
    actual_model = wp_model or str(_setting("WP_MODEL", "Typed+var+int+real"))
    actual_provers = _split_provers(provers)
    configured_extra = extra_args if extra_args is not None else _setting("WP_EXTRA_ARGS", [])
    actual_extra_args = (
        shlex.split(configured_extra)
        if isinstance(configured_extra, str)
        else [str(item) for item in configured_extra]
    )
    actual_shard_timeout = int(
        shard_timeout
        if shard_timeout is not None
        else process_timeout
        if process_timeout is not None
        else _setting("WP_SHARD_TIMEOUT", 240)
    )
    actual_jobs = int(shard_jobs if shard_jobs is not None else _setting("WP_SHARD_JOBS", 2))
    actual_max_functions = int(
        shard_size if shard_size is not None else _setting("WP_MAX_FUNCTIONS_PER_SHARD", 6)
    )
    actual_max_depth = int(
        max_shard_depth if max_shard_depth is not None else _setting("WP_MAX_SHARD_DEPTH", 6)
    )
    require_json = bool(
        _setting("WP_REQUIRE_JSON_REPORT", True)
        if require_json_report is None else require_json_report
    )
    # Text fallback is intentionally disabled in the optimized mode because it
    # cannot provide authoritative elementary-goal accounting.
    _ = allow_text_fallback
    actual_enable_rte = bool(
        _setting("WP_ENABLE_RTE", False) if enable_rte is None else enable_rte
    )
    actual_require_rte = bool(
        _setting("WP_REQUIRE_RTE_GUARDS", False)
        if require_rte_guards is None else require_rte_guards
    )
    if actual_require_rte:
        actual_enable_rte = True

    capability_started = time.monotonic()
    capabilities = _get_capabilities(framac_bin)
    capability_seconds = time.monotonic() - capability_started
    actual_smoke_tests = bool(smoke_tests and capabilities.get("wp_smoke_tests"))
    module = _sanitize_module_name(module_name)
    if source_map is None:
        source_map = (
            SourceMap.from_sources(original_source, code_with_spec)
            if original_source is not None
            else SourceMap.identity(code_with_spec)
        )
    report = _verify_fast_partitioned(
        code_with_spec=code_with_spec,
        module_name=module_name,
        module=module,
        timeout=int(timeout),
        shard_timeout=actual_shard_timeout,
        shard_jobs=actual_jobs,
        max_functions_per_shard=actual_max_functions,
        max_split_depth=actual_max_depth,
        silent=silent,
        smoke_tests=actual_smoke_tests,
        wp_model=actual_model,
        provers=actual_provers,
        extra_args=actual_extra_args,
        source_map=source_map,
        original_source_path=original_source_path,
        keep_temps=keep_temps,
        include_raw_output=include_raw_output,
        require_json=require_json,
        wp_json_archive_path=wp_json_archive_path,
        capabilities=capabilities,
        enable_rte=actual_enable_rte,
        require_rte_guards=actual_require_rte,
        focus_functions=list(focus_functions or []),
        focus_properties=list(focus_properties or []),
    )
    performance = report.setdefault("metadata", {}).setdefault("performance", {})
    performance["capability_probe_seconds"] = capability_seconds
    performance["capability_cache_hit"] = bool(capabilities.get("cache_hit"))
    performance["capability_cache_source"] = capabilities.get("cache_source")
    return report


# ---------------------------------------------------------------------------
# Backward-compatible SpecSyn API
# ---------------------------------------------------------------------------

def _legacy_fatal_entry(report: Mapping[str, Any]) -> Dict[str, Any]:
    status = str(report.get("run_status") or RunStatus.TOOL_ERROR.value)
    diagnostics = report.get("diagnostics") or []
    info = "; ".join(str(item.get("message") or "") for item in diagnostics if isinstance(item, Mapping)) or f"Frama-C/WP did not complete safely: {status}."
    legacy_status = {
        RunStatus.TIMEOUT.value: "Verifier-timeout",
        RunStatus.ABORTED.value: "Verifier-abort",
        RunStatus.PARSE_ERROR.value: "Syntax-error",
        RunStatus.ANNOTATION_ERROR.value: "Annot-error",
        RunStatus.NO_GOALS.value: "No-goals",
        RunStatus.TOOL_ERROR.value: "Tool-error",
    }.get(status, "Tool-error")
    return {
        "file": "", "func": "", "lineno": -1, "content": "", "type": "Verifier",
        "status": legacy_status, "info": info, "fatal": True, "run_status": status,
    }


def legacy_entries_from_report(report: Mapping[str, Any], filter_valid: bool = True) -> List[Dict[str, Any]]:
    if report.get("run_status") != RunStatus.COMPLETED.value:
        return [_legacy_fatal_entry(report)]
    entries: List[Dict[str, Any]] = []
    for item in report.get("goals", []):
        goal = ProofGoal.from_dict(item)
        if goal.smoke:
            if goal.smoke_failed:
                entries.append({
                    "file": goal.file, "func": goal.function,
                    "lineno": goal.original_line or goal.line or -1,
                    "content": goal.property_text or goal.original_anchor or goal.source_anchor,
                    "type": "Smoke test", "status": "Smoke-failed",
                    "info": "WP smoke test detected an inconsistent or unreachable proof context.",
                    "fatal": True, "goal_id": goal.goal_id,
                })
            continue
        if filter_valid and goal.is_valid:
            continue
        entries.append({
            "file": goal.file, "func": goal.function,
            "lineno": goal.original_line or goal.line or -1,
            "content": goal.property_text or goal.original_anchor or goal.source_anchor,
            "type": goal.kind, "status": "Valid" if goal.is_valid else goal.verdict.title().replace("_", "-"),
            "info": "Unable to prove." if goal.is_open else "Proved.",
            "goal_id": goal.goal_id, "semantic_signature": goal.semantic_signature, "fatal": False,
        })
    return entries


def verify_file_by_framac_wp(
    code_with_spec: str,
    module_name: str,
    timeout: int = 60,
    silent: bool = False,
    filter_valid: bool = True,
) -> List[Dict[str, Any]]:
    report = verify_file_by_framac_wp_with_obligations(
        code_with_spec=code_with_spec, module_name=module_name, timeout=timeout,
        process_timeout=max(120, int(timeout) * 8), silent=silent, smoke_tests=False,
        include_raw_output=True, require_json_report=False, allow_text_fallback=True,
    )
    return legacy_entries_from_report(report, filter_valid=filter_valid)


def handle_syntax_error(verifier_info_list: List[str], module_name: str) -> Dict[str, Any]:
    syntax_error_file = module_name + ".c"
    syntax_error_lineno: Any = -1
    syntax_error_info = ""
    for line in verifier_info_list:
        matcher = re.match(r"\[kernel\]\s(.*):([0-9]+):", line)
        if matcher:
            syntax_error_file = matcher.group(1)
            syntax_error_lineno = matcher.group(2)
        elif "before or at token:" in line or "syntax error" in line.lower():
            syntax_error_info = line.strip()
    return {
        "file": syntax_error_file, "func": "", "lineno": syntax_error_lineno,
        "content": "", "type": "", "status": "Syntax-error",
        "info": syntax_error_info, "fatal": True,
    }


def handle_annot_error(
    line: str, annot_error_file: str, annot_error_lineno: int,
    annot_error_info: str, code_with_spec: str,
) -> Dict[str, Any]:
    try:
        content = code_with_spec.splitlines()[annot_error_lineno - 1].strip()
    except (IndexError, TypeError):
        content = ""
    function = "unknown"
    function_match = re.search(r"function\s+([A-Za-z0-9_]+)", line)
    if function_match:
        function = function_match.group(1)
    return {
        "file": annot_error_file, "func": function, "lineno": annot_error_lineno,
        "content": content, "type": "", "status": "Annot-error",
        "info": f"{annot_error_info}. {line.strip()}".strip(), "fatal": True,
    }


def filter_err_list(err_list: List[Dict[str, Any]], spec_entry: Dict[str, Any]) -> List[Dict[str, Any]]:
    spec_content = [line.strip() for line in str(spec_entry.get("content", "")).splitlines()]
    result: List[Dict[str, Any]] = []
    for error in err_list:
        if error.get("fatal") or error.get("status") in {
            "Annot-error", "Syntax-error", "Verifier-timeout", "Verifier-abort",
            "Tool-error", "No-goals", "Smoke-failed",
        }:
            result.append(error)
            continue
        content = str(error.get("content", "")).strip()
        if content in spec_content and error.get("status") not in {"Extern", "Valid"}:
            result.append(error)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Run the single optimized AbduceSpec Stage A verifier."
    )
    parser.add_argument("--file", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--original-file")
    parser.add_argument("--module")
    args = parser.parse_args()

    source_path = Path(args.file).resolve()
    code = read_file_as_str(str(source_path))
    if args.original_file:
        original_path = Path(args.original_file).resolve()
        original = read_file_as_str(str(original_path))
    else:
        original_path = source_path
        original = code
    result = verify_file_by_framac_wp_with_obligations(
        code,
        args.module or source_path.stem,
        timeout=int(_setting("WP_TIMEOUT", 10)),
        process_timeout=int(_setting("WP_SHARD_TIMEOUT", 240)),
        silent=False,
        smoke_tests=bool(_setting("WP_SMOKE_TESTS", True)),
        original_source=original,
        original_source_path=str(original_path),
        include_raw_output=False,
        require_json_report=True,
    )
    output = Path(args.out)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"Report: {output}")


if __name__ == "__main__":
    main()

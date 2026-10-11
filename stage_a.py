"""AbduceSpec Stage A.4.4: scoped, adaptive, provenance-checked WP proof service."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys
import tempfile
import time
from typing import Any, Dict, Sequence

import framac_report
import obligations
import settings
import verifier
from stage_a_build import (
    IMPLEMENTATION_REVISION, PIPELINE_ID, SCHEMA_VERSION,
    PROOF_SERVICE_POLICY_VERSION, GOAL_IDENTITY_POLICY_VERSION,
    PROOF_BUDGET_POLICY_VERSION, DIAGNOSTIC_POLICY_VERSION,
    PROOF_DEMAND_COVERAGE_POLICY_VERSION,
)

STAGE_A_IMPLEMENTATION_REVISION = IMPLEMENTATION_REVISION


class StageARuntimeError(RuntimeError):
    """Raised when mixed/stale Stage A files would make a run untrustworthy."""


def _module_path(module: Any) -> str:
    value = getattr(module, "__file__", "")
    return str(Path(value).resolve()) if value else "<unknown>"


def runtime_identity() -> Dict[str, Any]:
    return {
        "revision": IMPLEMENTATION_REVISION,
        "schema_version": SCHEMA_VERSION,
        "pipeline_id": PIPELINE_ID,
        "proof_service_policy_version": PROOF_SERVICE_POLICY_VERSION,
        "goal_identity_policy_version": GOAL_IDENTITY_POLICY_VERSION,
        "proof_budget_policy_version": PROOF_BUDGET_POLICY_VERSION,
        "diagnostic_policy_version": DIAGNOSTIC_POLICY_VERSION,
        "proof_demand_coverage_policy_version": PROOF_DEMAND_COVERAGE_POLICY_VERSION,
        "python_executable": str(Path(sys.executable).resolve()),
        "python_version": sys.version.split()[0],
        "entrypoint_path": str(Path(__file__).resolve()),
        "settings_path": _module_path(settings),
        "verifier_path": _module_path(verifier),
        "framac_report_path": _module_path(framac_report),
        "obligations_path": _module_path(obligations),
    }


def assert_runtime_integrity() -> Dict[str, Any]:
    """Reject mixed releases before launching any Frama-C subprocess."""
    modules = {
        "stage_a": sys.modules[__name__],
        "verifier": verifier,
        "framac_report": framac_report,
        "obligations": obligations,
    }
    problems = []
    for name, module in modules.items():
        revision = getattr(module, "STAGE_A_IMPLEMENTATION_REVISION", None)
        if revision != IMPLEMENTATION_REVISION:
            problems.append(
                f"{name}: revision={revision!r}, expected={IMPLEMENTATION_REVISION!r}, "
                f"path={_module_path(module)}"
            )
    actual_schema = getattr(obligations, "SCHEMA_VERSION", None)
    if actual_schema != SCHEMA_VERSION:
        problems.append(
            f"obligations: schema={actual_schema!r}, expected={SCHEMA_VERSION!r}, "
            f"path={_module_path(obligations)}"
        )
    if problems:
        raise StageARuntimeError(
            "Mixed or stale Stage A files detected. Copy the complete overwrite "
            "package into the directory from which stage_a.py is executed.\n  - "
            + "\n  - ".join(problems)
        )
    return runtime_identity()


def run_stage_a(
    file_path: str,
    *,
    original_file: str | None = None,
    module_name: str | None = None,
    focus_functions: Sequence[str] | None = None,
    focus_properties: Sequence[str] | None = None,
) -> Dict[str, Any]:
    identity = assert_runtime_integrity()
    source_path = Path(file_path).resolve()
    code = source_path.read_text(encoding="utf-8")
    if original_file:
        original_path = Path(original_file).resolve()
        original_code = original_path.read_text(encoding="utf-8")
    else:
        original_path = source_path
        original_code = code

    module = module_name or (Path(original_file).stem if original_file else source_path.stem)
    settings.module_name = module
    settings.input_file_path = str(source_path)
    report = verifier.verify_file_by_framac_wp_with_obligations(
        code_with_spec=code,
        module_name=module,
        timeout=settings.WP_TIMEOUT,
        process_timeout=settings.WP_SHARD_TIMEOUT,
        silent=False,
        smoke_tests=settings.WP_SMOKE_TESTS,
        wp_model=settings.WP_MODEL,
        provers=settings.WP_PROVERS,
        original_source=original_code,
        original_source_path=str(original_path),
        keep_temps=False,
        include_raw_output=False,
        require_json_report=settings.WP_REQUIRE_JSON_REPORT,
        allow_text_fallback=False,
        shard_jobs=settings.WP_SHARD_JOBS,
        shard_size=settings.WP_MAX_FUNCTIONS_PER_SHARD,
        shard_timeout=settings.WP_SHARD_TIMEOUT,
        max_shard_depth=settings.WP_MAX_SHARD_DEPTH,
        enable_rte=settings.WP_ENABLE_RTE,
        require_rte_guards=settings.WP_REQUIRE_RTE_GUARDS,
        focus_functions=focus_functions,
        focus_properties=focus_properties,
    )
    metadata = report.setdefault("metadata", {})
    implementation = metadata.setdefault("implementation", {})
    implementation.update(identity)
    _assert_report_identity(report)
    return report


def _assert_report_identity(report: Dict[str, Any]) -> None:
    """Prevent a stale verifier from silently producing a legacy report."""
    problems = []
    if report.get("schema_version") != SCHEMA_VERSION:
        problems.append(
            f"report schema={report.get('schema_version')!r}, expected={SCHEMA_VERSION!r}"
        )
    implementation = (report.get("metadata") or {}).get("implementation") or {}
    if implementation.get("revision") != IMPLEMENTATION_REVISION:
        problems.append(
            "report implementation revision="
            f"{implementation.get('revision')!r}, expected={IMPLEMENTATION_REVISION!r}"
        )
    acquisition = (report.get("metadata") or {}).get("acquisition") or {}
    if report.get("run_status") == "COMPLETED" and acquisition.get("mode") != "FAST_FUNCTION_PARTITIONED":
        problems.append(
            f"acquisition mode={acquisition.get('mode')!r}, expected='FAST_FUNCTION_PARTITIONED'"
        )
    performance = (report.get("metadata") or {}).get("performance") or {}
    required_performance = {
        "total_seconds",
        "proof_wall_seconds",
        "subprocess_sum_seconds",
        "source_scan_seconds",
        "merge_seconds",
        "shard_attempts",
    }
    if report.get("run_status") == "COMPLETED":
        missing = sorted(required_performance - set(performance))
        if missing:
            problems.append(f"missing performance fields: {missing}")
    if problems:
        raise StageARuntimeError(
            "Stage A produced a report that does not match the running release. "
            "This normally means another verifier/obligations module shadowed the "
            "overwritten files.\n  - " + "\n  - ".join(problems)
        )


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Run the single optimized AbduceSpec Stage A pipeline."
    )
    parser.add_argument("--file", help="Input C/ACSL file.")
    parser.add_argument(
        "--out",
        help="Output report; default: output/<input-stem>.stageA.json.",
    )
    parser.add_argument(
        "--original-file",
        help="Original C file for stable mapping of an annotated candidate.",
    )
    parser.add_argument("--module", help="Optional logical module name.")
    parser.add_argument(
        "--focus-function",
        action="append",
        default=[],
        help=(
            "Optional direct-certification scope. May be repeated or comma-separated. "
            "Ordinary Stage-A/B/C/D runs should omit it."
        ),
    )
    parser.add_argument(
        "--focus-property",
        action="append",
        default=[],
        help=(
            "Optional Frama-C -wp-prop selector for direct certification. May be "
            "repeated or comma-separated. Ordinary pipeline commands need no change."
        ),
    )
    parser.add_argument("--print", dest="print_report", action="store_true")
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Return exit code 2 when the report is not comparison-eligible.",
    )
    parser.add_argument(
        "--version",
        action="store_true",
        help="Print the implementation, schema and imported module paths.",
    )
    return parser


def _atomic_write(path: Path, text: str) -> float:
    path.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    fd, temp_name = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=str(path.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(text)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(temp_name, path)
    except Exception:
        try:
            os.unlink(temp_name)
        except OSError:
            pass
        raise
    return time.monotonic() - started


def _split_cli_values(values: Sequence[str]) -> list[str]:
    result: list[str] = []
    seen = set()
    for raw in values:
        for item in str(raw or "").split(","):
            value = item.strip()
            if value and value not in seen:
                seen.add(value)
                result.append(value)
    return result


def main() -> None:
    args = build_parser().parse_args()
    try:
        identity = assert_runtime_integrity()
    except StageARuntimeError as error:
        print(f"Stage A runtime error:\n{error}", file=sys.stderr)
        raise SystemExit(4) from error

    if args.version:
        print(json.dumps(identity, ensure_ascii=False, indent=2))
        return
    if not args.file:
        raise SystemExit("--file is required unless --version is used")

    print(
        f"Stage A {IMPLEMENTATION_REVISION} | schema={SCHEMA_VERSION} | "
        f"pipeline={PIPELINE_ID} | entry={identity['entrypoint_path']}",
        flush=True,
    )
    driver_started = time.monotonic()
    try:
        report = run_stage_a(
            args.file,
            original_file=args.original_file,
            module_name=args.module,
            focus_functions=_split_cli_values(args.focus_function),
            focus_properties=_split_cli_values(args.focus_property),
        )
    except StageARuntimeError as error:
        print(f"Stage A runtime error:\n{error}", file=sys.stderr)
        raise SystemExit(4) from error

    verification_seconds = time.monotonic() - driver_started
    source_path = Path(args.file)
    output_path = Path(args.out) if args.out else Path("output") / f"{source_path.stem}.stageA.json"
    performance = report.setdefault("metadata", {}).setdefault("performance", {})
    performance["driver_verification_seconds"] = verification_seconds
    performance["driver_total_before_output_seconds"] = time.monotonic() - driver_started

    serialization_started = time.monotonic()
    text = json.dumps(report, ensure_ascii=False, indent=2)
    serialization_seconds = time.monotonic() - serialization_started
    write_seconds = _atomic_write(output_path, text)
    total_seconds = time.monotonic() - driver_started
    settings.output_file_path = str(output_path.resolve())

    summary = report.get("summary", {})
    acquisition = (report.get("metadata") or {}).get("acquisition") or {}
    print(
        "Stage A complete: "
        f"status={report.get('run_status')} "
        f"mode={acquisition.get('mode')} "
        f"goals={summary.get('num_elementary_goals_total', 0)} "
        f"valid={summary.get('num_valid', 0)} "
        f"open={summary.get('num_open_obligations', 0)} "
        f"smoke_failures={summary.get('num_smoke_failures', 0)} "
        f"comparison_eligible={report.get('comparison_eligible')} "
        f"certification_eligible={report.get('certification_eligible')}",
        flush=True,
    )
    proof_service = (report.get("metadata") or {}).get("proof_service") or {}
    retry_stats = proof_service.get("retry_statistics") or {}
    scope = acquisition.get("scope") or {}
    print(
        "Runtime: "
        f"total={total_seconds:.2f}s, "
        f"proof={performance.get('proof_wall_seconds', 0.0):.2f}s, "
        f"frontend={performance.get('frontend_seconds', 0.0):.2f}s, "
        f"jobs={performance.get('parallel_jobs', 1)}, "
        f"retries={retry_stats.get('num_retry_attempts', 0)}, "
        f"rescued_goals={retry_stats.get('num_rescued_goals', 0)}, "
        f"scope={scope.get('mode', 'FULL_TRANSLATION_UNIT')}",
        flush=True,
    )
    if report.get("run_status") == "ANNOTATION_ERROR":
        annotation_diags = [
            item for item in report.get("diagnostics", [])
            if isinstance(item, dict) and item.get("category") == "ANNOTATION_ERROR"
        ]
        subtypes = sorted({str(item.get("subtype") or "GENERIC_ANNOTATION_ERROR") for item in annotation_diags})
        print(
            "Annotation diagnostics: "
            f"count={len(annotation_diags)} subtypes={','.join(subtypes) if subtypes else 'none'}",
            flush=True,
        )
    direct_certification = proof_service.get("direct_certification") or {}
    if direct_certification.get("applicable"):
        print(
            "Direct certification: "
            f"status={direct_certification.get('status')} "
            f"targets={direct_certification.get('num_target_goals', 0)} "
            f"valid={direct_certification.get('num_valid', 0)} "
            f"inconclusive={direct_certification.get('num_inconclusive', 0)}",
            flush=True,
        )
    demand_coverage = (report.get("metadata") or {}).get("proof_demand_coverage") or {}
    if demand_coverage:
        print(
            "Proof-demand coverage: "
            f"functions_with_goals={demand_coverage.get('num_functions_with_non_smoke_goals', 0)}/"
            f"{demand_coverage.get('num_scope_functions', 0)} "
            f"ratio={demand_coverage.get('function_coverage_ratio')}",
            flush=True,
        )
    print(f"Report: {output_path}")
    if args.print_report:
        print(text)
    if args.strict and not report.get("comparison_eligible", report.get("impact_eligible")):
        raise SystemExit(2)


if __name__ == "__main__":
    main()

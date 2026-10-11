"""Manifest-driven parallel runner for broad Stage B benchmark suites."""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import json
import os
from pathlib import Path
import time
from typing import Any, Dict, List, Mapping, Optional

import settings
from stage_b import compact_json_value, run_stage_b


def _run_entry(entry: Mapping[str, Any], shared: Mapping[str, Any]) -> Dict[str, Any]:
    started = time.monotonic()
    file_path = str(entry["file"])
    module = str(entry.get("module") or Path(file_path).stem)
    output = Path(str(entry["out"]))
    try:
        report = run_stage_b(
            file_path,
            module,
            original_file=entry.get("original_file"),
            stage_a_report_path=entry.get("stage_a_report"),
            project_root=entry.get("project_root") or shared.get("project_root"),
            framac_bin=entry.get("frama_c_bin") or shared.get("frama_c_bin"),
            process_timeout=int(entry.get("process_timeout") or shared.get("process_timeout")),
            extra_framac_args=list(shared.get("frama_c_args", [])) + list(entry.get("frama_c_args", [])),
            cache_dir=entry.get("cache_dir") or shared.get("cache_dir"),
            use_cache=bool(shared.get("use_cache", True)),
            require_normalization=bool(shared.get("require_normalization", True)),
            normalize=bool(shared.get("normalize", True)),
            allow_source_fallback=bool(shared.get("allow_source_fallback", False)),
            keep_temps=False,
            include_normalized_index=bool(shared.get("include_normalized_index", False)),
        )
        output.parent.mkdir(parents=True, exist_ok=True)
        payload = compact_json_value(report) if shared.get("compact", False) else report
        output.write_text(
            json.dumps(
                payload,
                ensure_ascii=False,
                indent=None if shared.get("compact", False) else 2,
                separators=(",", ":") if shared.get("compact", False) else None,
            ),
            encoding="utf-8",
        )
        return {
            "module": module,
            "file": file_path,
            "out": str(output),
            "status": report.get("run_status"),
            "eligible": report.get("summary", {}).get("stage_b_eligible", False),
            "functions": report.get("summary", {}).get("functions", 0),
            "open_goal_link_coverage": report.get("summary", {}).get("open_goal_link_coverage"),
            "duration_seconds": time.monotonic() - started,
            "error": "",
        }
    except Exception as error:
        return {
            "module": module,
            "file": file_path,
            "out": str(output),
            "status": "EXCEPTION",
            "eligible": False,
            "functions": 0,
            "open_goal_link_coverage": None,
            "duration_seconds": time.monotonic() - started,
            "error": f"{type(error).__name__}: {error}",
        }


def run_batch(
    manifest_path: str,
    *,
    jobs: int,
    summary_out: str,
    project_root: Optional[str] = None,
    framac_bin: str = settings.FRAMA_C_BIN,
    process_timeout: int = settings.STAGE_B_PROCESS_TIMEOUT,
    cache_dir: str = settings.STAGE_B_CACHE_DIR,
    framac_args: Optional[List[str]] = None,
    use_cache: bool = True,
    require_normalization: bool = True,
    normalize: bool = True,
    allow_source_fallback: bool = False,
    include_normalized_index: bool = False,
    compact: bool = False,
) -> Dict[str, Any]:
    manifest = json.loads(Path(manifest_path).read_text(encoding="utf-8"))
    if not isinstance(manifest, list):
        raise ValueError("Stage B manifest must be a JSON list.")
    for index, entry in enumerate(manifest):
        if not isinstance(entry, dict) or not entry.get("file") or not entry.get("out"):
            raise ValueError(f"Manifest entry {index} requires 'file' and 'out'.")
    shared = {
        "project_root": project_root,
        "frama_c_bin": framac_bin,
        "process_timeout": process_timeout,
        "cache_dir": cache_dir,
        "frama_c_args": list(framac_args or []),
        "use_cache": use_cache,
        "require_normalization": require_normalization,
        "normalize": normalize,
        "allow_source_fallback": allow_source_fallback,
        "include_normalized_index": include_normalized_index,
        "compact": compact,
    }
    started = time.monotonic()
    results: List[Dict[str, Any]] = []
    if jobs <= 1:
        results = [_run_entry(entry, shared) for entry in manifest]
    else:
        with ProcessPoolExecutor(max_workers=jobs) as executor:
            futures = {executor.submit(_run_entry, entry, shared): index for index, entry in enumerate(manifest)}
            indexed: Dict[int, Dict[str, Any]] = {}
            for future in as_completed(futures):
                indexed[futures[future]] = future.result()
            results = [indexed[index] for index in range(len(manifest))]
    summary = {
        "schema_version": "abducespec.stageB.batch.v1",
        "manifest": str(Path(manifest_path).resolve()),
        "jobs": jobs,
        "total": len(results),
        "completed": sum(1 for item in results if item["status"] == "COMPLETED"),
        "eligible": sum(1 for item in results if item["eligible"]),
        "failed": sum(1 for item in results if item["status"] in {"EXCEPTION", "FRONTEND_ERROR", "INDEX_ERROR"}),
        "duration_seconds": time.monotonic() - started,
        "results": results,
    }
    output = Path(summary_out)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
    return summary


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Run Stage B for a JSON benchmark manifest.")
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--summary-out", required=True)
    parser.add_argument("--jobs", type=int, default=max(1, min(4, os.cpu_count() or 1)))
    parser.add_argument("--project-root")
    parser.add_argument("--frama-c-bin", default=settings.FRAMA_C_BIN)
    parser.add_argument("--process-timeout", type=int, default=settings.STAGE_B_PROCESS_TIMEOUT)
    parser.add_argument("--cache-dir", default=settings.STAGE_B_CACHE_DIR)
    parser.add_argument("--frama-c-arg", action="append", default=[])
    parser.add_argument("--no-cache", action="store_true")
    parser.add_argument("--no-normalize", action="store_true")
    parser.add_argument("--allow-source-fallback", action="store_true")
    parser.add_argument("--include-normalized-index", action="store_true")
    parser.add_argument("--compact", action="store_true")
    return parser


def main() -> None:
    args = build_parser().parse_args()
    summary = run_batch(
        args.manifest,
        jobs=max(1, args.jobs),
        summary_out=args.summary_out,
        project_root=args.project_root,
        framac_bin=args.frama_c_bin,
        process_timeout=args.process_timeout,
        cache_dir=args.cache_dir,
        framac_args=list(settings.STAGE_B_FRAMAC_ARGS) + list(args.frama_c_arg),
        use_cache=not args.no_cache,
        require_normalization=(settings.STAGE_B_REQUIRE_FRAMAC_NORMALIZATION and not args.no_normalize),
        normalize=not args.no_normalize,
        allow_source_fallback=args.allow_source_fallback,
        include_normalized_index=args.include_normalized_index,
        compact=args.compact,
    )
    print(
        "Stage B batch: "
        f"total={summary['total']} completed={summary['completed']} "
        f"eligible={summary['eligible']} failed={summary['failed']} "
        f"duration={summary['duration_seconds']:.2f}s"
    )
    print(f"Summary: {args.summary_out}")


if __name__ == "__main__":
    main()

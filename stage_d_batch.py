#!/usr/bin/env python3
"""Run Stage D over a manifest with bounded process-level parallelism."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import time
from pathlib import Path
from typing import Any, Dict, Mapping, Sequence

from stage_d import run_stage_d
from stage_d_settings import DEFAULT_BATCH_JOBS
from stage_d_utils import dump_json, load_json


def _run(item: Mapping[str, Any], out_dir: Path, compact: bool) -> Dict[str, Any]:
    module = str(item.get("module", ""))
    report = run_stage_d(
        source_file=str(item["file"]),
        stage_b_report_path=str(item["stage_b_report"]),
        stage_c_report_path=str(item["stage_c_report"]),
        module_name=module,
        generation_mode=str(item.get("generation_mode", "hybrid")),
        semantic_completion=str(item.get("semantic_completion", "full")),
        llm_backend=str(item.get("llm_backend", "none")),
        llm_api_function=str(item.get("llm_api_function", "api:gpt_request_wrapper")),
        llm_command=str(item.get("llm_command", "")),
        llm_model_label=str(item.get("llm_model_label", "")),
        llm_timeout_seconds=int(item.get("llm_timeout_seconds", 120)),
        llm_max_requests=int(item.get("llm_max_requests", 16)),
        llm_cache_dir=str(item.get("llm_cache_dir", ".abducespec_cache/stageD_llm")),
        runtime_progress=bool(item.get("runtime_progress", False)),
        llm_show_dialogue=bool(item.get("llm_show_dialogue", False)),
        llm_progress_interval_seconds=float(item.get("llm_progress_interval_seconds", 5.0)),
    )
    out = out_dir / f"{module}.stageD.json"
    dump_json(out, report, compact=compact)
    return {
        "module": module,
        "out": str(out),
        "run_status": report.get("run_status"),
        "stage_d_eligible": bool(report.get("summary", {}).get("stage_d_eligible", False)),
        "num_candidates": int(report.get("summary", {}).get("num_candidates", 0)),
        "demand_candidate_coverage": float(report.get("summary", {}).get("demand_candidate_coverage", 0.0)),
        "semantic_completion_coverage": float(report.get("summary", {}).get("semantic_completion_coverage", 0.0)),
        "num_llm_executed_requests": int(report.get("summary", {}).get("num_llm_executed_requests", 0)),
        "duration_seconds": float(report.get("duration_seconds", 0.0) or 0.0),
        "llm_total_duration_seconds": float(report.get("summary", {}).get("llm_total_duration_seconds", 0.0) or 0.0),
        "llm_runtime_fraction": float(report.get("summary", {}).get("llm_runtime_fraction", 0.0) or 0.0),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--out-dir", required=True)
    parser.add_argument("--jobs", type=int, default=DEFAULT_BATCH_JOBS)
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--strict-exit", action="store_true")
    args = parser.parse_args(argv)
    batch_started = time.perf_counter()
    manifest = load_json(args.manifest)
    items = list(manifest.get("items", []))
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    results = []
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futures = [pool.submit(_run, item, out_dir, args.compact) for item in items]
        for future in as_completed(futures):
            results.append(future.result())
    results.sort(key=lambda x: x["module"])
    summary = {
        "num_items": len(results),
        "num_eligible": sum(1 for x in results if x["stage_d_eligible"]),
        "num_failed": sum(1 for x in results if x["run_status"] != "COMPLETED"),
        "batch_wall_seconds": time.perf_counter() - batch_started,
        "aggregate_module_runtime_seconds": sum(float(x.get("duration_seconds", 0.0)) for x in results),
        "aggregate_llm_runtime_seconds": sum(float(x.get("llm_total_duration_seconds", 0.0)) for x in results),
        "max_module_runtime_seconds": max((float(x.get("duration_seconds", 0.0)) for x in results), default=0.0),
        "items": results,
    }
    dump_json(out_dir / "stageD.batch.summary.json", summary, compact=args.compact)
    print(json.dumps(summary, indent=2, ensure_ascii=False))
    if args.strict_exit and summary["num_eligible"] != summary["num_items"]:
        return 2
    return 0 if summary["num_failed"] == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())

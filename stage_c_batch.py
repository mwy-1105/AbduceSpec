"""Manifest-driven batch runner for Stage C."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence

from stage_c import run_stage_c
import stage_c_settings


def _run(item: Mapping[str, Any], base: Path, output_dir: Path) -> Dict[str, Any]:
    def resolve(key: str) -> str:
        value = str(item.get(key, ""))
        if not value:
            return ""
        path = Path(value)
        return str(path if path.is_absolute() else (base / path).resolve())
    module = str(item.get("module", ""))
    report = run_stage_c(
        baseline_stage_a_path=resolve("stage_a_report"),
        baseline_stage_b_path=resolve("stage_b_report"),
        module_name=module,
        candidate_stage_a_path=resolve("candidate_stage_a_report"),
        candidate_stage_b_path=resolve("candidate_stage_b_report"),
        diff_report_path=resolve("diff_report"),
        mode=str(item.get("mode", "AUTO")),
    )
    output = output_dir / f"{module}.stageC.json"
    output.write_text(json.dumps(report, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8")
    return {"module": module, "output": str(output), "run_status": report.get("run_status"), "stage_c_eligible": report.get("summary", {}).get("stage_c_eligible", False)}


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Batch AbduceSpec Stage C")
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--out-dir", required=True)
    parser.add_argument("--jobs", type=int, default=stage_c_settings.BATCH_JOBS)
    parser.add_argument("--strict-exit", action="store_true")
    args = parser.parse_args(argv)
    manifest_path = Path(args.manifest).resolve()
    payload = json.loads(manifest_path.read_text(encoding="utf-8"))
    items = payload.get("modules", payload if isinstance(payload, list) else [])
    if not isinstance(items, list):
        raise SystemExit("manifest must be a list or an object with a modules list")
    output_dir = Path(args.out_dir).resolve()
    output_dir.mkdir(parents=True, exist_ok=True)
    results: List[Dict[str, Any]] = []
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as executor:
        futures = [executor.submit(_run, item, manifest_path.parent, output_dir) for item in items]
        for future in as_completed(futures):
            result = future.result()
            results.append(result)
            print(json.dumps(result, ensure_ascii=False))
    results.sort(key=lambda x: x.get("module", ""))
    summary = {"num_modules": len(results), "num_eligible": sum(bool(x.get("stage_c_eligible")) for x in results), "results": results}
    (output_dir / "stageC.batch.summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    if args.strict_exit and summary["num_eligible"] != summary["num_modules"]:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

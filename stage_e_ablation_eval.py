"""Post-hoc D -> guarded-D -> final-E ablation evaluator for StageE.12.14.

This utility is deliberately outside synthesis.  It is the only Stage-E utility
that may consume an oracle, and its result must never feed candidate generation,
precision guarding, proof certification, or scheduling.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any, Dict, Mapping, Sequence

from stage_e_build import ABLATION_POLICY_VERSION, ABLATION_SCHEMA_VERSION, IMPLEMENTATION_REVISION
from stage_e_utils import as_mapping, load_json, sha256_file

COMPONENT_REVISION = "StageE.12.14"


def _number(v: Any) -> float | None:
    return float(v) if isinstance(v, (int, float)) else None


def _f1(p: float | None, r: float | None) -> float | None:
    if p is None or r is None:
        return None
    return 0.0 if p + r == 0.0 else 2.0 * p * r / (p + r)


def _delta(a: float | None, b: float | None) -> float | None:
    return None if a is None or b is None else b - a


def _metric_point(report: Mapping[str, Any]) -> Dict[str, Any]:
    legacy = as_mapping(report.get("legacy"))
    lp = _number(as_mapping(legacy.get("precision")).get("value"))
    lr = _number(as_mapping(legacy.get("recall")).get("value"))
    strict = as_mapping(report.get("strict_semantic"))
    sp = _number(as_mapping(strict.get("precision")).get("value"))
    sr = _number(as_mapping(strict.get("recall")).get("value"))
    exact = as_mapping(report.get("normalized_exact"))
    ep = _number(as_mapping(exact.get("precision")).get("value"))
    er = _number(as_mapping(exact.get("recall")).get("value"))
    return {
        "legacy": {"precision": lp, "recall": lr, "f1": _f1(lp, lr)},
        "strict_semantic": {"precision": sp, "recall": sr, "f1": _f1(sp, sr)},
        "normalized_exact": {"precision": ep, "recall": er, "f1": _f1(ep, er)},
        "structure": dict(as_mapping(report.get("structure"))),
    }


def _point_delta(before: Mapping[str, Any], after: Mapping[str, Any]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for family in ("legacy", "strict_semantic", "normalized_exact"):
        b = as_mapping(before.get(family)); a = as_mapping(after.get(family))
        out[family] = {k: _delta(_number(b.get(k)), _number(a.get(k))) for k in ("precision", "recall", "f1")}
    bs = as_mapping(before.get("structure")); a_s = as_mapping(after.get("structure"))
    out["structure"] = {
        "total_parsed_clauses": int(a_s.get("total_parsed_clauses", 0) or 0) - int(bs.get("total_parsed_clauses", 0) or 0),
        "duplicate_clauses": int(a_s.get("duplicate_clauses", 0) or 0) - int(bs.get("duplicate_clauses", 0) or 0),
        "frame_coverage_over_specified_functions": _delta(_number(bs.get("frame_coverage_over_specified_functions")), _number(a_s.get("frame_coverage_over_specified_functions"))),
        "postcondition_coverage_over_specified_functions": _delta(_number(bs.get("postcondition_coverage_over_specified_functions")), _number(a_s.get("postcondition_coverage_over_specified_functions"))),
    }
    return out


def compare_metric_reports(d_report: Mapping[str, Any], guarded_report: Mapping[str, Any], final_report: Mapping[str, Any]) -> Dict[str, Any]:
    d = _metric_point(d_report)
    g = _metric_point(guarded_report)
    f = _metric_point(final_report)
    return {
        "stage_d": d,
        "stage_d_plus_precision_guard": g,
        "stage_e_final": f,
        "delta_d_to_guarded": _point_delta(d, g),
        "delta_guarded_to_final": _point_delta(g, f),
        "delta_d_to_final": _point_delta(d, f),
    }


def _run_metric(metric_script: str, python_executable: str, target: str, oracle: str, json_out: str, timeout: int) -> Dict[str, Any]:
    cmd = [python_executable, metric_script, target, oracle, "--enhanced", "--json-out", json_out]
    proc = subprocess.run(cmd, text=True, capture_output=True, check=False, timeout=timeout)
    if proc.returncode != 0 or not Path(json_out).is_file():
        raise RuntimeError(
            f"metric command failed rc={proc.returncode}: {' '.join(cmd)}\n"
            f"stdout_tail={proc.stdout[-4000:]}\nstderr_tail={proc.stderr[-4000:]}"
        )
    payload = load_json(json_out)
    payload["execution"] = {"command": cmd, "return_code": proc.returncode, "stdout_tail": proc.stdout[-4000:], "stderr_tail": proc.stderr[-4000:]}
    return payload


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--stage-e-report", required=True)
    ap.add_argument("--oracle", required=True)
    ap.add_argument("--metric-script", default=str(Path(__file__).resolve().with_name("metric_legacy.py")))
    ap.add_argument("--python", default=sys.executable)
    ap.add_argument("--stage-d-c", default="", help="Optional override for exact reconstructed D baseline")
    ap.add_argument("--guarded-d-c", default="", help="Optional override for D + Stage-E0 Precision Guard")
    ap.add_argument("--stage-e-refined-c", default="", help="Optional override for final Stage-E refined C")
    ap.add_argument("--out", required=True)
    ap.add_argument("--timeout", type=int, default=1800)
    args = ap.parse_args(argv)

    stage_e = load_json(args.stage_e_report)
    outputs = as_mapping(stage_e.get("outputs"))
    d_path = args.stage_d_c or str(as_mapping(outputs.get("stage_d_reconstructed_baseline_c")).get("path", ""))
    g_path = args.guarded_d_c or str(as_mapping(outputs.get("stage_e_precision_guarded_d_c")).get("path", ""))
    f_path = args.stage_e_refined_c or str(as_mapping(outputs.get("stage_e_refined_final_c")).get("path", ""))
    if not d_path or not g_path or not f_path:
        raise SystemExit("Stage-E report must record exact D, guarded D, and final E artifacts; provide explicit overrides if needed")
    for path in (d_path, g_path, f_path, args.oracle, args.metric_script):
        if not Path(path).is_file():
            raise SystemExit(f"required file not found: {path}")

    with tempfile.TemporaryDirectory(prefix="abducespec-e121-ablation-") as td:
        d_metric = _run_metric(args.metric_script, args.python, d_path, args.oracle, str(Path(td)/"d.json"), args.timeout)
        g_metric = _run_metric(args.metric_script, args.python, g_path, args.oracle, str(Path(td)/"guarded.json"), args.timeout)
        f_metric = _run_metric(args.metric_script, args.python, f_path, args.oracle, str(Path(td)/"final.json"), args.timeout)

    comparison = compare_metric_reports(d_metric, g_metric, f_metric)
    payload = {
        "schema_version": ABLATION_SCHEMA_VERSION,
        "implementation_revision": IMPLEMENTATION_REVISION,
        "policy_version": ABLATION_POLICY_VERSION,
        "role": "POST_HOC_EVALUATION_ONLY",
        "feeds_back_into_synthesis": False,
        "oracle_based_external_metrics": True,
        "inputs": {
            "stage_e_report": {"path": str(Path(args.stage_e_report).resolve()), "sha256": sha256_file(args.stage_e_report)},
            "stage_d_c": {"path": str(Path(d_path).resolve()), "sha256": sha256_file(d_path)},
            "guarded_d_c": {"path": str(Path(g_path).resolve()), "sha256": sha256_file(g_path)},
            "stage_e_refined_c": {"path": str(Path(f_path).resolve()), "sha256": sha256_file(f_path)},
            "oracle": {"path": str(Path(args.oracle).resolve()), "sha256": sha256_file(args.oracle)},
            "metric_script": {"path": str(Path(args.metric_script).resolve()), "sha256": sha256_file(args.metric_script)},
        },
        "external_ablation": comparison,
        "stage_e_intrinsic_metrics": dict(as_mapping(stage_e.get("intrinsic_metrics"))),
        "interpretation": {
            "d_to_guarded": "isolates Stage-E0 precision-guard contribution",
            "guarded_to_final": "isolates residual RPCA contribution after precision guarding",
            "d_to_final": "end-to-end Stage-E contribution",
            "oracle_feedback_into_synthesis": False,
        },
    }
    out = Path(args.out); out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(payload, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({
        "schema_version": ABLATION_SCHEMA_VERSION,
        "out": str(out.resolve()),
        "delta_d_to_guarded": comparison["delta_d_to_guarded"],
        "delta_guarded_to_final": comparison["delta_guarded_to_final"],
        "delta_d_to_final": comparison["delta_d_to_final"],
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

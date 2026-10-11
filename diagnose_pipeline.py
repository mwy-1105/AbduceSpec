"""Generic AbduceSpec A->D continuation triage.

This utility never edits reports and never treats a quality gap as proof of
correctness.  It classifies whether a pipeline interruption is caused by
cross-stage integrity/provenance, unavailable proof-demand information, or
strict-readiness quality.  It is benchmark-agnostic.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any, Dict, Mapping, Optional

from stage_a_goal_channel import classify_stage_a_goal_channel


def _load(path: str) -> Dict[str, Any]:
    if not path:
        return {}
    value = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(value, dict):
        raise ValueError(f"{path}: expected JSON object")
    return value


def diagnose(
    stage_a: Mapping[str, Any],
    stage_b: Mapping[str, Any],
    stage_c: Optional[Mapping[str, Any]] = None,
    stage_d: Optional[Mapping[str, Any]] = None,
) -> Dict[str, Any]:
    stage_c = stage_c or {}
    stage_d = stage_d or {}
    a_channel = classify_stage_a_goal_channel(stage_a)
    b_summary = stage_b.get("summary", {}) if isinstance(stage_b, Mapping) else {}
    c_summary = stage_c.get("summary", {}) if isinstance(stage_c, Mapping) else {}
    d_summary = stage_d.get("summary", {}) if isinstance(stage_d, Mapping) else {}

    source_hash_a = str(stage_a.get("source_sha256", ""))
    source_hash_b = str(stage_b.get("source_sha256", ""))
    source_identity_ok = bool(source_hash_a and source_hash_b and source_hash_a == source_hash_b)
    b_bound = bool(stage_b.get("stage_a_input", {}).get("source_hash_matches", False))
    b_cont = bool(b_summary.get("stage_b_continuation_eligible", False))
    c_present = bool(stage_c)
    c_cont = bool(c_summary.get("stage_c_continuation_eligible", False)) if c_present else None
    d_present = bool(stage_d)
    d_cont = bool(d_summary.get("stage_d_continuation_eligible", False)) if d_present else None

    proof_channel = bool(
        a_channel.get("available", False)
        and b_summary.get("goal_link_eligible", False)
        and b_summary.get("bundle_structurally_complete", False)
    )

    if not source_identity_ok or not b_bound:
        classification = "HARD_SOURCE_IDENTITY_FAILURE"
        action = "RERUN_UPSTREAM_DO_NOT_FORCE"
    elif not b_cont:
        classification = "STAGE_B_SOURCE_ANALYSIS_BLOCKED"
        action = "INSPECT_STAGE_B_DIAGNOSTICS_AND_FIX_ROOT_CAUSE"
    elif c_present and c_cont is False:
        classification = "STAGE_C_CONTINUATION_BLOCKED"
        action = "INSPECT_STAGE_C_INPUT_HARD_GATES"
    elif d_present and d_cont is False:
        classification = "STAGE_D_CONTINUATION_BLOCKED"
        action = "INSPECT_STAGE_D_SOURCE_AND_REPORT_BINDING"
    elif not proof_channel:
        classification = "SOURCE_SEMANTIC_ONLY_CONTINUATION"
        action = "CONTINUE_TO_D_WITH_PROOF_DEMAND_CHANNEL_DISABLED"
    else:
        classification = "FULL_CONTINUATION_AVAILABLE"
        action = "CONTINUE_NORMALLY"

    return {
        "classification": classification,
        "recommended_action": action,
        "stage_a": {
            "run_status": stage_a.get("run_status"),
            "goal_channel": a_channel,
            "impact_eligible": bool(stage_a.get("impact_eligible", False)),
        },
        "stage_b": {
            "run_status": stage_b.get("run_status"),
            "source_identity_ok": source_identity_ok,
            "bound_to_stage_a_source": b_bound,
            "continuation_eligible": b_cont,
            "proof_demand_channel_available": proof_channel,
            "generation_eligible": bool(b_summary.get("stage_b_generation_eligible", False)),
            "strict_eligible": bool(b_summary.get("stage_b_eligible", False)),
            "goal_link_eligible": bool(b_summary.get("goal_link_eligible", False)),
            "bundle_structurally_complete": bool(b_summary.get("bundle_structurally_complete", False)),
        },
        "stage_c": {
            "present": c_present,
            "run_status": stage_c.get("run_status") if c_present else None,
            "continuation_eligible": c_cont,
            "proof_demand_channel_mode": c_summary.get("proof_demand_channel_mode") if c_present else None,
            "strict_eligible": bool(c_summary.get("stage_c_eligible", False)) if c_present else None,
        },
        "stage_d": {
            "present": d_present,
            "run_status": stage_d.get("run_status") if d_present else None,
            "continuation_eligible": d_cont,
            "strict_eligible": bool(d_summary.get("stage_d_eligible", False)) if d_present else None,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Diagnose AbduceSpec A->D continuation without editing reports")
    parser.add_argument("--stage-a", required=True)
    parser.add_argument("--stage-b", required=True)
    parser.add_argument("--stage-c", default="")
    parser.add_argument("--stage-d", default="")
    parser.add_argument("--out", default="")
    args = parser.parse_args()
    result = diagnose(_load(args.stage_a), _load(args.stage_b), _load(args.stage_c), _load(args.stage_d))
    text = json.dumps(result, ensure_ascii=False, indent=2)
    if args.out:
        Path(args.out).write_text(text + "\n", encoding="utf-8")
    print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

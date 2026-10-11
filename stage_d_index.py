"""Validated Stage B/C/source indexes used by Stage D.

The Stage B.3 line deliberately maintains two source views: the original
baseline byte stream and the concrete analysis source passed through the
frontend.  They may differ only by comments/ACSL while Stage B proves their C
semantic token streams equivalent.  Stage D therefore validates source
identity transitively instead of requiring the current file to equal only the
baseline raw-byte hash.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Mapping

from stage_d_build import (
    SOURCE_IDENTITY_POLICY_VERSION,
    SUPPORTED_STAGE_B_PIPELINES,
    SUPPORTED_STAGE_B_SCHEMAS,
    SUPPORTED_STAGE_C_PIPELINES,
    SUPPORTED_STAGE_C_SCHEMAS,
)
from stage_d_types import TypeEnvironment
from stage_d_utils import index_by, sha256_file


def _text(value: Any) -> str:
    return str(value or "").strip()


def _stage_b_dual_view_safe(stage_b: Mapping[str, Any]) -> bool:
    preservation = stage_b.get("source_preservation", {})
    summary = stage_b.get("summary", {})
    if not isinstance(preservation, Mapping):
        return False
    return (
        bool(preservation.get("checked", False))
        and bool(preservation.get("preserved", False))
        and bool(summary.get("source_semantics_preserved", preservation.get("preserved", False)))
        and bool(summary.get("dual_view_safe", preservation.get("preserved", False)))
        and bool(_text(preservation.get("analysis_token_sha256")))
        and _text(preservation.get("analysis_token_sha256"))
        == _text(preservation.get("original_token_sha256"))
    )


def _source_identity(stage_b: Mapping[str, Any], stage_c: Mapping[str, Any], source_hash: str, *, stage_b_report_sha256: str = "") -> Dict[str, Any]:
    baseline_raw = _text(stage_b.get("source_sha256"))
    original_raw = _text(stage_b.get("original_source_sha256")) or baseline_raw
    frontend_raw = _text(stage_b.get("frontend", {}).get("source_sha256"))
    dual_view_safe = _stage_b_dual_view_safe(stage_b)

    if source_hash and source_hash in {x for x in (baseline_raw, original_raw) if x}:
        source_view = "BASELINE_ORIGINAL_RAW"
        source_matches = True
    elif source_hash and frontend_raw and source_hash == frontend_raw and dual_view_safe:
        source_view = "ANALYSIS_FRONTEND_RAW_DUAL_VIEW_PROVEN"
        source_matches = True
    else:
        source_view = "UNTRUSTED_OR_MISMATCHED"
        source_matches = False

    c_baseline = stage_c.get("inputs", {}).get("baseline_stage_b", {})
    if not isinstance(c_baseline, Mapping):
        c_baseline = {}
    expected_b_report_hash = _text(c_baseline.get("sha256"))
    c_baseline_source_hash = _text(c_baseline.get("source_sha256"))

    # Older synthetic/unit-test reports may omit the report hash.  Real Stage C
    # reports carry it, in which case exact report binding is mandatory.
    if expected_b_report_hash:
        stage_c_bound_to_stage_b = bool(stage_b_report_sha256) and stage_b_report_sha256 == expected_b_report_hash
    else:
        stage_c_bound_to_stage_b = True

    stage_c_baseline_source_matches_stage_b = (
        not c_baseline_source_hash
        or c_baseline_source_hash in {x for x in (baseline_raw, original_raw) if x}
    )
    stage_c_source_trust = (
        source_matches
        and stage_c_bound_to_stage_b
        and stage_c_baseline_source_matches_stage_b
    )

    return {
        "policy_version": SOURCE_IDENTITY_POLICY_VERSION,
        "current_source_sha256": source_hash,
        "stage_b_baseline_source_sha256": baseline_raw,
        "stage_b_original_source_sha256": original_raw,
        "stage_b_frontend_source_sha256": frontend_raw,
        "stage_b_dual_view_safe": dual_view_safe,
        "matched_source_view": source_view,
        "source_matches_trusted_stage_b_view": source_matches,
        "stage_c_expected_stage_b_report_sha256": expected_b_report_hash,
        "actual_stage_b_report_sha256": stage_b_report_sha256,
        "stage_c_bound_to_stage_b_report": stage_c_bound_to_stage_b,
        "stage_c_baseline_source_sha256": c_baseline_source_hash,
        "stage_c_baseline_source_matches_stage_b": stage_c_baseline_source_matches_stage_b,
        "transitive_source_identity_passed": stage_c_source_trust,
    }


@dataclass
class StageDInputs:
    stage_b: Mapping[str, Any]
    stage_c: Mapping[str, Any]
    source_path: str
    source_text: str
    source_sha256: str
    module_name: str
    validation: Dict[str, Any]
    types: TypeEnvironment
    functions: Dict[str, Mapping[str, Any]]
    function_summaries: Dict[str, Mapping[str, Any]]
    loops: Dict[str, Mapping[str, Any]]
    facts: Dict[str, Mapping[str, Any]]
    facts_by_function: Dict[str, List[Mapping[str, Any]]]
    annotations: Dict[str, Mapping[str, Any]]
    demands: Dict[str, Mapping[str, Any]]
    families: Dict[str, Mapping[str, Any]]

    @classmethod
    def build(
        cls,
        stage_b: Mapping[str, Any],
        stage_c: Mapping[str, Any],
        source_path: str,
        *,
        requested_module: str = "",
        stage_b_report_sha256: str = "",
    ) -> "StageDInputs":
        source = Path(source_path)
        if not source.is_file():
            raise ValueError(f"source file not found: {source_path}")
        source_text = source.read_text(encoding="utf-8", errors="replace")
        source_hash = sha256_file(source)
        module_b = str(stage_b.get("module_name", ""))
        module_c = str(stage_c.get("module_name", ""))
        module = requested_module or module_c or module_b
        source_identity = _source_identity(
            stage_b,
            stage_c,
            source_hash,
            stage_b_report_sha256=stage_b_report_sha256,
        )
        bsummary = stage_b.get("summary", {})
        csummary = stage_c.get("summary", {})
        strict_b_eligible = bool(bsummary.get("stage_b_eligible", False))
        generation_b_eligible = bool(bsummary.get("stage_b_generation_eligible", strict_b_eligible))
        continuation_b_eligible = bool(bsummary.get("stage_b_continuation_eligible", generation_b_eligible))
        strict_c_eligible = bool(csummary.get("stage_c_eligible", False))
        continuation_c_eligible = bool(csummary.get("stage_c_continuation_eligible", strict_c_eligible))

        # Hard gates protect provenance/identity.  Quality/readiness gates are
        # recorded separately so a safe partial analysis can continue without
        # pretending to be certification grade.
        checks = {
            "stage_b_schema_supported": stage_b.get("schema_version") in SUPPORTED_STAGE_B_SCHEMAS,
            "stage_b_pipeline_supported": stage_b.get("implementation", {}).get("pipeline_id") in SUPPORTED_STAGE_B_PIPELINES,
            "stage_c_schema_supported": stage_c.get("schema_version") in SUPPORTED_STAGE_C_SCHEMAS,
            "stage_c_pipeline_supported": stage_c.get("implementation", {}).get("pipeline_id") in SUPPORTED_STAGE_C_PIPELINES,
            "stage_b_materialized": stage_b.get("run_status") in {"COMPLETED", "PARTIAL"},
            "stage_c_completed": stage_c.get("run_status") == "COMPLETED",
            "module_matches": bool(module) and module == module_b == module_c,
            "source_hash_matches_stage_b": bool(source_identity["source_matches_trusted_stage_b_view"]),
            "source_hash_matches_stage_c_baseline": bool(source_identity["transitive_source_identity_passed"]),
            "stage_c_bound_to_stage_b_report": bool(source_identity["stage_c_bound_to_stage_b_report"]),
            "stage_c_baseline_source_matches_stage_b": bool(source_identity["stage_c_baseline_source_matches_stage_b"]),
            "stage_b_continuation_eligible": continuation_b_eligible,
            "stage_c_continuation_eligible": continuation_c_eligible,
        }
        quality_checks = {
            "stage_b_source_semantics_preserved": bool(bsummary.get("source_semantics_preserved", False)),
            "stage_b_generation_eligible": generation_b_eligible,
            "stage_b_certification_eligible": strict_b_eligible,
            "stage_c_input_quality_passed": bool(csummary.get("input_quality_passed", strict_c_eligible)),
            "stage_c_eligible": strict_c_eligible,
            "stage_c_accounting_complete": bool(csummary.get("accounting_complete", False)),
            "stage_c_projection_complete": float(csummary.get("interface_predicate_projection_coverage", 0.0)) == 1.0,
            "stage_c_observation_context_complete": int(csummary.get("num_observation_context_failures", 1)) == 0,
        }
        validation = {
            "checks": checks,
            "quality_checks": quality_checks,
            "passed": all(checks.values()),
            "quality_passed": all(quality_checks.values()),
            "analysis_grade": csummary.get("analysis_grade", "UNKNOWN"),
            "certification_route_available": bool(
                csummary.get("certification_route_available", False)
                and strict_b_eligible
                and strict_c_eligible
            ),
            "stage_b_certification_eligible": strict_b_eligible,
            "stage_b_generation_eligible": generation_b_eligible,
            "stage_b_continuation_eligible": continuation_b_eligible,
            "stage_c_certification_eligible": strict_c_eligible,
            "stage_c_continuation_eligible": continuation_c_eligible,
            "source_identity": source_identity,
        }
        program_index = stage_b.get("program_index", {})
        forward = stage_b.get("forward_evidence", {})
        functions = index_by(program_index.get("functions", []), "function_id")
        summaries = index_by(forward.get("function_summaries", []), "function_id")
        loops = index_by(program_index.get("loops", []), "entity_id")
        facts = index_by(forward.get("facts", []), "entity_id")
        facts_by_function: Dict[str, List[Mapping[str, Any]]] = {}
        for fact in forward.get("facts", []):
            function_id = str(fact.get("function_id", ""))
            if function_id:
                facts_by_function.setdefault(function_id, []).append(fact)
        for function_id in list(facts_by_function):
            facts_by_function[function_id] = sorted(
                facts_by_function[function_id],
                key=lambda x: (
                    int(x.get("raw", {}).get("function_local_token_index", x.get("raw", {}).get("token_index", 0)) or 0),
                    int(x.get("original_line", 0) or 0),
                    str(x.get("entity_id", "")),
                ),
            )
        annotations: Dict[str, Mapping[str, Any]] = {}
        for ordinal, annotation in enumerate(forward.get("annotations", []) or []):
            annotation_id = str(
                annotation.get("annotation_id")
                or annotation.get("entity_id")
                or f"annotation:{ordinal}"
            )
            annotations[annotation_id] = annotation
        demands = index_by(stage_c.get("demands", []), "demand_id")
        families = index_by(stage_c.get("demand_families", []), "family_id")
        return cls(
            stage_b=stage_b,
            stage_c=stage_c,
            source_path=str(source.resolve()),
            source_text=source_text,
            source_sha256=source_hash,
            module_name=module,
            validation=validation,
            types=TypeEnvironment.build(stage_b, source_text),
            functions=functions,
            function_summaries=summaries,
            loops=loops,
            facts=facts,
            facts_by_function=facts_by_function,
            annotations=annotations,
            demands=demands,
            families=families,
        )

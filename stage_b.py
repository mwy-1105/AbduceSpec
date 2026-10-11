"""AbduceSpec Stage B: dual-view program index and forward evidence.

Stage B performs no LLM calls, no mutation and no WP rerun.  It consumes an
optional authoritative Stage A report and builds deterministic program entities,
forward syntactic evidence, interprocedural summaries and goal-to-entity links.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

import settings
from c_lexer import CLexer
from expression_utils import malformed_expression_reason
from evidence_bundler import EvidenceBundler
from framac_frontend import normalize_with_framac
from goal_linker import GoalLinker
from identity_gate import definition_id_inventory
from program_index import ProgramIndexer
from semantic_evidence import SemanticEvidenceExtractor
from stage_b_schema import SCHEMA_VERSION, StageBStatus
from stage_b_build import IMPLEMENTATION_REVISION, PIPELINE_ID, CHAIN_ASSIGNMENT_EVIDENCE_VERSION
from stage_a_goal_channel import classify_stage_a_goal_channel


def _sha256_text(value: str) -> str:
    return hashlib.sha256(value.encode("utf-8", errors="replace")).hexdigest()


def _semantic_c_token_stream(source: str) -> List[Tuple[str, str]]:
    """Return a comment/ACSL-insensitive but preprocessor-sensitive C token stream.

    This is deliberately source-level and independent of Frama-C normalization.
    It checks whether --file differs from --original-file only by comments/ACSL,
    while keeping preprocessor text semantically visible.
    """
    excluded = {
        "WS", "NEWLINE", "COMMENT_LINE", "COMMENT_BLOCK", "ACSL_LINE", "ACSL_BLOCK",
    }
    result: List[Tuple[str, str]] = []
    for token in CLexer(source).tokenize(include_comments=True):
        if token.kind in excluded:
            continue
        value = token.value
        if token.kind == "PREPROC":
            value = " ".join(value.strip().split())
        result.append((token.kind, value))
    return result


def build_source_preservation(source: str, original_source: str) -> Dict[str, Any]:
    """Record semantic-token preservation without using it as an execution abort.

    A false result removes certification grade, but downstream analysis may still
    continue when Stage A is bound to the concrete analysis source.
    """
    analysis = _semantic_c_token_stream(source)
    original = _semantic_c_token_stream(original_source)
    analysis_blob = json.dumps(analysis, ensure_ascii=False, separators=(",", ":"))
    original_blob = json.dumps(original, ensure_ascii=False, separators=(",", ":"))
    mismatch: Optional[Dict[str, Any]] = None
    for index, (left, right) in enumerate(zip(analysis, original)):
        if left != right:
            mismatch = {"token_index": index, "analysis": list(left), "original": list(right)}
            break
    if mismatch is None and len(analysis) != len(original):
        index = min(len(analysis), len(original))
        mismatch = {
            "token_index": index,
            "analysis": list(analysis[index]) if index < len(analysis) else None,
            "original": list(original[index]) if index < len(original) else None,
        }
    return {
        "checked": True,
        "policy": "COMMENTS_AND_ACSL_IGNORED_PREPROCESSOR_PRESERVED",
        "preserved": analysis == original,
        "analysis_token_count": len(analysis),
        "original_token_count": len(original),
        "analysis_token_sha256": _sha256_text(analysis_blob),
        "original_token_sha256": _sha256_text(original_blob),
        "first_mismatch": mismatch,
    }



def canonicalize_loop_schema(program_index: Mapping[str, Any]) -> None:
    """Materialize additive loop fields without inventing semantic progress.

    The indexer may conservatively recover no direct scalar progress dimension
    for relational/multi-variable loops.  That state is represented by an empty
    list, never by a missing schema field.  This keeps Stage B reports portable
    across broad C benchmarks and prevents module-version skew from masquerading
    as a semantic failure.
    """
    loops = program_index.get("loops", [])
    if not isinstance(loops, list):
        return
    for loop in loops:
        if not isinstance(loop, dict):
            continue
        loop.setdefault("initializer", "")
        loop.setdefault("step", "")
        loop.setdefault("parent_loop_id", "")
        loop.setdefault("induction_variable", "")
        loop.setdefault("bound_expression", "")
        loop.setdefault("relation", "")
        loop.setdefault("step_expression", "")
        loop.setdefault("condition_ast", {})
        loop.setdefault("condition_ast_complete", bool(loop.get("condition_ast")))
        loop.setdefault("condition_relations", [])
        loop.setdefault("progress_dimensions", [])
        if not isinstance(loop.get("progress_dimensions"), list):
            loop["progress_dimensions"] = []
        loop.setdefault(
            "progress_analysis",
            {
                "status": (
                    "DIRECT_SCALAR_DIMENSIONS_RECOVERED"
                    if loop["progress_dimensions"] else "NO_DIRECT_SCALAR_DIMENSION"
                ),
                "num_dimensions": len(loop["progress_dimensions"]),
                "policy": "CONSERVATIVE_DIRECT_GUARD_UPDATE_MATCH_V2",
                "soundness": "NO_RELATIONAL_PROGRESS_INVENTED",
            },
        )


def run_stage_b(
    file_path: str,
    module_name: str,
    *,
    original_file: Optional[str] = None,
    stage_a_report_path: Optional[str] = None,
    project_root: Optional[str] = None,
    framac_bin: Optional[str] = None,
    process_timeout: Optional[int] = None,
    extra_framac_args: Optional[Sequence[str]] = None,
    cache_dir: Optional[str] = None,
    use_cache: bool = True,
    require_normalization: bool = True,
    normalize: bool = True,
    allow_source_fallback: bool = False,
    keep_temps: bool = False,
    include_normalized_index: bool = False,
) -> Dict[str, Any]:
    started = time.monotonic()
    source_path = Path(file_path).resolve()
    source = source_path.read_text(encoding="utf-8")
    original_path = Path(original_file).resolve() if original_file else source_path
    original_source = original_path.read_text(encoding="utf-8")
    source_hash = _sha256_text(source)
    original_hash = _sha256_text(original_source)
    source_preservation = build_source_preservation(source, original_source)
    diagnostics: List[Dict[str, Any]] = []
    if not source_preservation["preserved"]:
        diagnostics.append({
            "category": "C_TOKEN_STREAM_CHANGED",
            "severity": "warning",
            "message": (
                "The analysis source and --original-file differ in executable C tokens. "
                "Certification grade is disabled, but analysis may continue when Stage A "
                "is bound to the concrete --file source."
            ),
            "first_mismatch": source_preservation.get("first_mismatch"),
        })

    frontend: Dict[str, Any]
    normalized_source = ""
    if normalize:
        frontend = normalize_with_framac(
            str(source_path),
            project_root=project_root,
            framac_bin=framac_bin,
            process_timeout=process_timeout,
            extra_args=extra_framac_args,
            cache_dir=cache_dir,
            use_cache=use_cache,
            keep_temps=keep_temps,
        )
        normalized_source = str(frontend.pop("_normalized_source", ""))
    else:
        frontend = {
            "status": "SKIPPED",
            "source_path": str(source_path),
            "source_sha256": source_hash,
            "frama_c_bin": framac_bin or settings.FRAMA_C_BIN,
            "frama_c_version": "",
            "fingerprint": "",
            "command": [],
            "return_code": None,
            "timed_out": False,
            "cache_hit": False,
            "normalized_source_sha256": "",
            "normalized_source_size": 0,
            "diagnostics": [],
            "duration_seconds": 0.0,
        }

    frontend_ok = frontend.get("status") == "COMPLETED"
    if require_normalization and not frontend_ok:
        # Frama-C normalization is a valuable secondary view, but a failure in
        # that view must not erase a source-level analysis that can still be
        # indexed with stable provenance.  Continue in source-only mode and
        # remove certification grade later.
        diagnostics.extend(frontend.get("diagnostics", []))
        diagnostics.append({
            "category": "FRAMAC_NORMALIZATION_DEFERRED",
            "severity": "warning",
            "message": (
                "Frama-C normalization did not complete; Stage B continues with "
                "the source view. Certification-grade eligibility is disabled, "
                "but downstream continuation remains possible if the source "
                "index, Stage-A binding and definition identities are safe."
            ),
        })

    source_indexer = ProgramIndexer(
        source,
        original_source=original_source,
        source_path=str(source_path),
        original_source_path=str(original_path),
        origin="SOURCE",
        context_radius=settings.STAGE_B_CONTEXT_RADIUS,
    )
    try:
        program_index = source_indexer.build()
        canonicalize_loop_schema(program_index)
        forward_evidence = SemanticEvidenceExtractor(
            source_indexer,
            max_evidence_per_function=settings.STAGE_B_MAX_EVIDENCE_PER_FUNCTION,
            max_interprocedural_iterations=settings.STAGE_B_MAX_INTERPROCEDURAL_ITERATIONS,
        ).build()
    except Exception as error:
        diagnostics.append(
            {
                "category": "INDEX_EXCEPTION",
                "severity": "error",
                "message": f"{type(error).__name__}: {error}",
            }
        )
        return {
            "schema_version": SCHEMA_VERSION,
            "implementation": {
                "revision": IMPLEMENTATION_REVISION,
                "pipeline_id": PIPELINE_ID,
                "stage_b_path": str(Path(__file__).resolve()),
                "chain_assignment_evidence_version": CHAIN_ASSIGNMENT_EVIDENCE_VERSION,
            },
            "module_name": module_name,
            "run_status": StageBStatus.INDEX_ERROR.value,
            "analysis_source_path": str(source_path),
            "original_source_path": str(original_path),
            "source_sha256": source_hash,
            "original_source_sha256": original_hash,
            "source_preservation": source_preservation,
            "frontend": frontend,
            "program_index": {},
            "forward_evidence": {},
            "goal_links": {},
            "goal_evidence_bundles": {},
            "dual_view": {},
            "diagnostics": diagnostics,
            "summary": {
                "stage_b_eligible": False,
                "reason": "PROGRAM_INDEX_FAILED",
            },
            "duration_seconds": time.monotonic() - started,
        }

    normalized_index: Dict[str, Any] = {}
    normalized_evidence: Dict[str, Any] = {}
    if frontend_ok and normalized_source:
        normalized_indexer = ProgramIndexer(
            normalized_source,
            original_source=normalized_source,
            source_path=frontend.get("normalized_source_path", "<normalized>"),
            original_source_path=frontend.get("normalized_source_path", "<normalized>"),
            origin="FRAMAC_NORMALIZED",
            context_radius=0,
        )
        normalized_index = normalized_indexer.build()
        canonicalize_loop_schema(normalized_index)
        normalized_evidence = SemanticEvidenceExtractor(
            normalized_indexer,
            max_evidence_per_function=settings.STAGE_B_MAX_EVIDENCE_PER_FUNCTION,
            max_interprocedural_iterations=settings.STAGE_B_MAX_INTERPROCEDURAL_ITERATIONS,
        ).build()
    dual_view = build_dual_view(
        program_index,
        forward_evidence,
        normalized_index,
        normalized_evidence,
    )

    stage_a_report: Dict[str, Any] = {}
    stage_a_input: Dict[str, Any] = {
        "provided": False,
        "path": "",
        "source_hash_matches": None,
        "impact_eligible": None,
        "goal_channel_mode": "NOT_PROVIDED",
        "goal_channel_available": False,
        "goal_set_empty": True,
    }
    goal_links: Dict[str, Any] = {
        "links": [],
        "summary": {
            "stage_a_report_eligible": None,
            "stage_a_goal_channel_mode": "NOT_PROVIDED",
            "stage_a_goal_channel_available": False,
            "stage_a_goal_set_empty": True,
            "stage_a_impact_eligible": None,
            "num_goals": 0,
            "num_non_smoke_goals": 0,
            "num_open_goals": 0,
            "num_open_high_confidence_links": 0,
            "num_open_unmapped": 0,
            "num_open_low_confidence": 0,
            "open_goal_link_coverage": 1.0,
            "link_eligible": True,
        },
        "unmapped_open_goal_ids": [],
        "low_confidence_open_goal_ids": [],
    }
    if stage_a_report_path:
        report_path = Path(stage_a_report_path).resolve()
        stage_a_report = json.loads(report_path.read_text(encoding="utf-8"))
        stage_a_hash = str(stage_a_report.get("source_sha256", ""))
        hash_matches = stage_a_hash == source_hash
        goal_channel = classify_stage_a_goal_channel(stage_a_report)
        stage_a_input = {
            "provided": True,
            "path": str(report_path),
            "schema_version": stage_a_report.get("schema_version", ""),
            "run_status": stage_a_report.get("run_status", ""),
            "source_sha256": stage_a_hash,
            "source_hash_matches": hash_matches,
            "impact_eligible": bool(stage_a_report.get("impact_eligible")),
            "certification_eligible": bool(stage_a_report.get("certification_eligible")),
            "comparison_eligible": bool(stage_a_report.get("comparison_eligible")),
            "goal_channel_mode": goal_channel.get("mode", ""),
            "goal_channel_available": bool(goal_channel.get("available", False)),
            "goal_set_empty": bool(goal_channel.get("empty", False)),
            "goal_channel_reason": goal_channel.get("reason", ""),
            "known_goal_counts": goal_channel.get("known_goal_counts", {}),
        }
        if not hash_matches:
            diagnostics.append(
                {
                    "category": "STAGE_A_SOURCE_MISMATCH",
                    "severity": "error",
                    "message": (
                        "The Stage A report source_sha256 does not match --file. "
                        "Goal links are generated for inspection but are not eligible."
                    ),
                }
            )
        goal_links = GoalLinker(program_index, forward_evidence, stage_a_report).build()
        if not goal_channel.get("available", False):
            diagnostics.append({
                "category": "STAGE_A_PROOF_DEMAND_CHANNEL_UNAVAILABLE",
                "severity": "warning",
                "message": (
                    "Stage A does not provide an authoritative proof-goal inventory. "
                    "Stage B keeps source-derived semantics and downstream continuation, "
                    "but proof-demand linkage/generation is disabled until the goal "
                    "channel is authoritative."
                ),
                "goal_channel_mode": goal_channel.get("mode", ""),
                "reason": goal_channel.get("reason", ""),
            })
        if not hash_matches:
            goal_links["summary"]["link_eligible"] = False

    goal_evidence_bundles = EvidenceBundler(
        goal_links,
        program_index,
        forward_evidence,
        max_facts_per_goal=settings.STAGE_B_MAX_FACTS_PER_GOAL,
    ).build()

    identity_gate = definition_id_inventory({
        "program_index": program_index,
        "forward_evidence": forward_evidence,
    })
    if not identity_gate.get("gate_passed", False):
        diagnostics.append({
            "category": "DEFINITION_IDENTITY_GATE_FAILED",
            "severity": "error",
            "message": (
                "Stage B definition IDs are missing or not globally unique; "
                "cross-stage provenance is unsafe and continuation is disabled."
            ),
            "duplicate_definition_ids": identity_gate.get("duplicate_definition_ids", []),
            "missing_definition_ids": identity_gate.get("missing_definition_ids", []),
        })
    index_errors = [
        diagnostic for diagnostic in program_index.get("diagnostics", [])
        if diagnostic.get("severity") in {"error", "fatal"}
    ]
    functions = int(program_index.get("counts", {}).get("functions", 0))
    identity_gate_passed = bool(identity_gate.get("gate_passed", False))
    index_eligible = functions > 0 and not index_errors and identity_gate_passed
    normalization_certification_ok = frontend_ok or not require_normalization
    goal_link_eligible = bool(goal_links.get("summary", {}).get("link_eligible", True))
    bundle_summary = goal_evidence_bundles.get("summary", {})
    bundle_structurally_complete = bool(bundle_summary.get("bundle_structurally_complete", True))
    bundle_semantically_eligible = bool(bundle_summary.get("bundle_semantically_eligible", False))
    bundle_generation_eligible = bool(bundle_summary.get("bundle_generation_eligible", bundle_semantically_eligible))
    evidence_quality = forward_evidence.get("quality", {})
    contract_binding_complete = bool(evidence_quality.get("contract_binding_complete", False))
    call_effect_instantiation_complete = bool(evidence_quality.get("call_effect_instantiation_complete", False))
    interprocedural_effect_fixpoint_complete = bool(
        evidence_quality.get("interprocedural_effect_fixpoint_complete", False)
    )
    semantic_evidence_eligible = bool(evidence_quality.get("semantic_evidence_eligible", False))
    dual_view_quality = dual_view.get("quality", {})
    dual_view_safe = bool(dual_view_quality.get("no_high_confidence_malformed_augmentations", True))
    stage_a_binding_ok = (
        not bool(stage_a_input.get("provided", False))
        or bool(stage_a_input.get("source_hash_matches", False))
    )
    # Continuation grade answers a different question from certification: is the
    # report structurally safe enough for Stage C to account for every usable or
    # blocked proof demand?  Low-confidence/unmodeled goals may continue as
    # explicit blocked/deferred demands; broken IDs/source bindings may not.
    stage_b_continuation_eligible = (
        index_eligible
        and stage_a_binding_ok
        and semantic_evidence_eligible
        and dual_view_safe
    )
    # Proof-goal linkage/bundle structure controls proof-demand generation, not
    # whether trustworthy source semantics can continue to Stage C/D.
    structural_stage_b_eligible = (
        stage_b_continuation_eligible
        and goal_link_eligible
        and bundle_structurally_complete
    )
    source_semantics_preserved = bool(source_preservation.get("preserved", False))
    stage_b_eligible = (
        structural_stage_b_eligible
        and normalization_certification_ok
        and source_semantics_preserved
        and bundle_semantically_eligible
    )
    # Generation eligibility is intentionally weaker than certification-grade
    # semantic closure: unresolved declared-external semantics may be explicitly
    # deferred, but all proof bundles must otherwise be generation-safe.
    stage_b_generation_eligible = (
        structural_stage_b_eligible
        and bundle_generation_eligible
    )
    bundle_eligible = bundle_semantically_eligible
    run_status = (
        StageBStatus.COMPLETED.value
        if frontend_ok and index_eligible
        else StageBStatus.PARTIAL.value if index_eligible
        else StageBStatus.INDEX_ERROR.value
    )

    diagnostics.extend(frontend.get("diagnostics", []))
    diagnostics.extend(program_index.get("diagnostics", []))
    diagnostics.extend(forward_evidence.get("diagnostics", []))

    report: Dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "implementation": {
            "revision": IMPLEMENTATION_REVISION,
            "pipeline_id": PIPELINE_ID,
            "stage_b_path": str(Path(__file__).resolve()),
            "chain_assignment_evidence_version": CHAIN_ASSIGNMENT_EVIDENCE_VERSION,
        },
        "module_name": module_name,
        "run_status": run_status,
        "analysis_source_path": str(source_path),
        "original_source_path": str(original_path),
        "source_sha256": source_hash,
        "original_source_sha256": original_hash,
        "source_preservation": source_preservation,
        "frontend": frontend,
        "stage_a_input": stage_a_input,
        "program_index": program_index,
        "forward_evidence": forward_evidence,
        "definition_identity": identity_gate,
        "goal_links": goal_links,
        "goal_evidence_bundles": goal_evidence_bundles,
        "dual_view": dual_view,
        "diagnostics": diagnostics,
        "summary": {
            "frontend_completed": frontend_ok,
            "source_only_fallback": bool(index_eligible and not frontend_ok),
            "normalization_certification_ok": normalization_certification_ok,
            "frontend_cache_hit": bool(frontend.get("cache_hit")),
            "source_semantics_preserved": source_semantics_preserved,
            "source_token_stream_hash": source_preservation.get("analysis_token_sha256", ""),
            "original_token_stream_hash": source_preservation.get("original_token_sha256", ""),
            "functions": functions,
            "loops": program_index.get("counts", {}).get("loops", 0),
            "calls": program_index.get("counts", {}).get("calls", 0),
            "indirect_calls": program_index.get("counts", {}).get("indirect_calls", 0),
            "evidence_facts": len(forward_evidence.get("facts", [])),
            "observable_exit_summaries": len(forward_evidence.get("observable_exit_summaries", [])),
            "complete_observable_exit_summaries": sum(
                1 for item in forward_evidence.get("observable_exit_summaries", [])
                if isinstance(item, Mapping) and bool(item.get("complete"))
            ),
            "open_goals": goal_links.get("summary", {}).get("num_open_goals", 0),
            "open_goal_link_coverage": goal_links.get("summary", {}).get("open_goal_link_coverage", 1.0),
            "index_eligible": index_eligible,
            "definition_identity_gate_passed": identity_gate_passed,
            "stable_ids_nonempty": identity_gate.get("stable_ids_nonempty", False),
            "stable_ids_unique": identity_gate.get("stable_ids_unique", False),
            "definition_ids_total": identity_gate.get("definition_ids_total", 0),
            "definition_ids_unique": identity_gate.get("definition_ids_unique", 0),
            "duplicate_definition_id_count": identity_gate.get("duplicate_definition_id_count", 0),
            "stage_a_goal_channel_mode": stage_a_input.get("goal_channel_mode", "NOT_PROVIDED"),
            "stage_a_goal_channel_available": bool(stage_a_input.get("goal_channel_available", False)),
            "stage_a_goal_set_empty": bool(stage_a_input.get("goal_set_empty", True)),
            "goal_link_eligible": goal_link_eligible,
            "proof_demand_channel_available": bool(
                stage_a_input.get("goal_channel_available", False)
                and goal_link_eligible
                and bundle_structurally_complete
            ),
            "evidence_bundle_coverage": bundle_summary.get("bundle_coverage", 1.0),
            "structural_bundle_coverage": bundle_summary.get("structural_bundle_coverage", 1.0),
            "semantic_bundle_coverage": bundle_summary.get("semantic_bundle_coverage", 1.0),
            "generation_bundle_coverage": bundle_summary.get("generation_bundle_coverage", bundle_summary.get("semantic_bundle_coverage", 1.0)),
            "bundle_structurally_complete": bundle_structurally_complete,
            "bundle_semantically_eligible": bundle_semantically_eligible,
            "bundle_generation_eligible": bundle_generation_eligible,
            "num_deferred_external_semantic_bundles": bundle_summary.get("num_deferred_external_semantic_bundles", 0),
            "bundle_eligible": bundle_eligible,
            "bundle_selection_strategy": bundle_summary.get("selection_strategy", ""),
            "num_budget_exhausted_bundles": bundle_summary.get("num_budget_exhausted_bundles", 0),
            "num_bundles_with_unresolved_local_dependencies": bundle_summary.get(
                "num_bundles_with_unresolved_local_dependencies", 0
            ),
            "contract_binding_complete": contract_binding_complete,
            "call_effect_instantiation_complete": call_effect_instantiation_complete,
            "interprocedural_effect_fixpoint_complete": interprocedural_effect_fixpoint_complete,
            "semantic_evidence_eligible": semantic_evidence_eligible,
            "dual_view_safe": dual_view_safe,
            "stage_b_continuation_eligible": stage_b_continuation_eligible,
            "structural_stage_b_eligible": structural_stage_b_eligible,
            "stage_b_generation_eligible": stage_b_generation_eligible,
            "stage_b_eligible": stage_b_eligible,
            "certification_route_available": stage_b_eligible,
        },
        "duration_seconds": time.monotonic() - started,
    }
    if include_normalized_index:
        report["normalized_program_index"] = normalized_index
        report["normalized_forward_evidence"] = normalized_evidence
    return report


def build_dual_view(
    source_index: Mapping[str, Any],
    source_evidence: Mapping[str, Any],
    normalized_index: Mapping[str, Any],
    normalized_evidence: Mapping[str, Any],
) -> Dict[str, Any]:
    if not normalized_index:
        return {
            "available": False,
            "function_consistency": None,
            "function_deltas": [],
            "augmentations": [],
            "quality": {
                "no_high_confidence_malformed_augmentations": True,
                "num_filtered_normalized_temporaries": 0,
                "num_malformed_normalized_expressions": 0,
            },
        }
    source_functions = {function["name"]: function for function in source_index.get("functions", [])}
    normalized_functions = {function["name"]: function for function in normalized_index.get("functions", [])}
    source_calls = _group(source_index.get("calls", []), "function")
    normalized_calls = _group(normalized_index.get("calls", []), "function")
    source_loops = _group(source_index.get("loops", []), "function")
    normalized_loops = _group(normalized_index.get("loops", []), "function")
    source_summaries = {item["function"]: item for item in source_evidence.get("function_summaries", [])}
    normalized_summaries = {item["function"]: item for item in normalized_evidence.get("function_summaries", [])}
    deltas: List[Dict[str, Any]] = []
    augmentations: List[Dict[str, Any]] = []
    filtered_temporaries = 0
    malformed_count = 0
    high_confidence_malformed: List[str] = []
    for name in sorted(set(source_functions) | set(normalized_functions)):
        source_callees = [call.get("callee_expression", "") for call in source_calls.get(name, [])]
        normalized_callees = [call.get("callee_expression", "") for call in normalized_calls.get(name, [])]
        source_writes = set(source_summaries.get(name, {}).get("write_expressions", []))
        normalized_writes = set(normalized_summaries.get(name, {}).get("write_expressions", []))
        normalized_locals = set(normalized_summaries.get(name, {}).get("local_write_expressions", []))
        normalized_only_callees = _multiset_difference(normalized_callees, source_callees)
        normalized_only_writes = sorted(normalized_writes - source_writes)
        classified_writes: List[Dict[str, Any]] = []
        for expression in normalized_only_writes:
            augmentation = _classify_normalized_write(name, expression, normalized_locals)
            classified_writes.append(augmentation)
            augmentations.append(augmentation)
            if augmentation["augmentation_type"] in {"NORMALIZED_LOCAL_TEMP", "NORMALIZED_RETURN_TEMP"}:
                filtered_temporaries += 1
            if augmentation["augmentation_type"] == "MALFORMED_NORMALIZED_EXPRESSION":
                malformed_count += 1
                if augmentation.get("confidence") in {"HIGH", "EXACT"}:
                    high_confidence_malformed.append(expression)
        delta = {
            "function": name,
            "present_in_source": name in source_functions,
            "present_in_normalized": name in normalized_functions,
            "source_call_count": len(source_calls.get(name, [])),
            "normalized_call_count": len(normalized_calls.get(name, [])),
            "source_loop_count": len(source_loops.get(name, [])),
            "normalized_loop_count": len(normalized_loops.get(name, [])),
            "normalized_only_callee_expressions": normalized_only_callees,
            "normalized_only_write_expressions": normalized_only_writes,
            "classified_normalized_only_writes": classified_writes,
        }
        deltas.append(delta)
        for callee in normalized_only_callees:
            augmentations.append({
                "augmentation_type": "NORMALIZED_ONLY_CALL",
                "function": name,
                "expression": callee,
                "confidence": "MEDIUM",
                "provenance": "FRAMAC_NORMALIZED_VIEW",
                "eligible_for_certification": False,
                "reason": "Normalized-view call is uncorroborated by the source view.",
            })
    missing_in_normalized = sorted(set(source_functions) - set(normalized_functions))
    missing_in_source = sorted(set(normalized_functions) - set(source_functions))
    return {
        "available": True,
        "function_consistency": not missing_in_normalized,
        "source_function_names": sorted(source_functions),
        "normalized_function_names": sorted(normalized_functions),
        "missing_in_normalized": missing_in_normalized,
        "normalized_only_functions": missing_in_source,
        "function_deltas": deltas,
        "augmentations": augmentations,
        "quality": {
            "no_high_confidence_malformed_augmentations": not high_confidence_malformed,
            "high_confidence_malformed_expressions": high_confidence_malformed,
            "num_filtered_normalized_temporaries": filtered_temporaries,
            "num_malformed_normalized_expressions": malformed_count,
            "normalized_augmentations_certification_policy": "SOURCE_CORROBORATION_REQUIRED",
        },
        "counts": {
            "function_deltas": len(deltas),
            "augmentations": len(augmentations),
        },
    }


def _classify_normalized_write(function: str, expression: str, local_writes: set[str]) -> Dict[str, Any]:
    import re
    reason = malformed_expression_reason(expression)
    if reason:
        return {
            "augmentation_type": "MALFORMED_NORMALIZED_EXPRESSION",
            "function": function,
            "expression": expression,
            "confidence": "LOW",
            "provenance": "FRAMAC_NORMALIZED_VIEW",
            "eligible_for_certification": False,
            "reason": reason,
        }
    base_match = re.match(r"\s*\(?\s*([A-Za-z_][A-Za-z0-9_]*)", expression)
    base = base_match.group(1) if base_match else ""
    if base == "__retres" or base.startswith("__retres"):
        return {
            "augmentation_type": "NORMALIZED_RETURN_TEMP",
            "function": function,
            "expression": expression,
            "confidence": "HIGH",
            "provenance": "FRAMAC_NORMALIZED_VIEW",
            "eligible_for_certification": False,
            "reason": "Frama-C/CIL generated return temporary.",
        }
    temp_pattern = bool(re.match(r"^(?:tmp(?:_\d+)?|__cil_tmp\w*|__fc\w*|__tmp\w*)$", base))
    if expression in local_writes or temp_pattern:
        return {
            "augmentation_type": "NORMALIZED_LOCAL_TEMP",
            "function": function,
            "expression": expression,
            "confidence": "HIGH",
            "provenance": "FRAMAC_NORMALIZED_VIEW",
            "eligible_for_certification": False,
            "reason": "Normalized-view local or compiler-generated temporary.",
        }
    return {
        "augmentation_type": "NORMALIZED_ONLY_WRITE",
        "function": function,
        "expression": expression,
        "confidence": "LOW",
        "provenance": "FRAMAC_NORMALIZED_VIEW",
        "eligible_for_certification": False,
        "alias_resolved": False,
        "reason": "Uncorroborated normalized-view effect; retained for diagnostics only.",
    }

def _group(items: Sequence[Mapping[str, Any]], key: str) -> Dict[str, List[Mapping[str, Any]]]:
    result: Dict[str, List[Mapping[str, Any]]] = {}
    for item in items:
        result.setdefault(str(item.get(key, "")), []).append(item)
    return result


def _multiset_difference(left: Sequence[str], right: Sequence[str]) -> List[str]:
    remaining = list(right)
    result: List[str] = []
    for item in left:
        try:
            remaining.remove(item)
        except ValueError:
            result.append(item)
    return result


def compact_json_value(value: Any) -> Any:
    if isinstance(value, dict):
        result = {
            key: compact_json_value(item)
            for key, item in value.items()
            if item is not None and item != "" and item != [] and item != {}
        }
        return result
    if isinstance(value, list):
        return [compact_json_value(item) for item in value]
    return value


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Build the AbduceSpec Stage B dual-view program index, forward "
            "semantic evidence and optional Stage A goal links."
        )
    )
    parser.add_argument("--version", action="store_true", help="Print Stage B build identity and exit.")
    parser.add_argument("--file", help="C/ACSL translation unit to index.")
    parser.add_argument(
        "--original-file",
        help="Stable original C source when --file contains generated annotations.",
    )
    parser.add_argument(
        "--stage-a-report",
        help="Optional authoritative Stage A JSON report generated for --file.",
    )
    parser.add_argument("--module", help="Logical module name; defaults to file stem.")
    parser.add_argument("--out", help="Output Stage B JSON report.")
    parser.add_argument(
        "--project-root",
        help="Working directory used by Frama-C; defaults to the source directory.",
    )
    parser.add_argument("--frama-c-bin", default=settings.FRAMA_C_BIN)
    parser.add_argument(
        "--frama-c-arg",
        action="append",
        default=[],
        help="Additional Frama-C/front-end argument; repeat for multiple arguments.",
    )
    parser.add_argument("--process-timeout", type=int, default=settings.STAGE_B_PROCESS_TIMEOUT)
    parser.add_argument("--cache-dir", default=settings.STAGE_B_CACHE_DIR)
    parser.add_argument("--no-cache", action="store_true")
    parser.add_argument("--no-normalize", action="store_true")
    parser.add_argument("--allow-source-fallback", action="store_true")
    parser.add_argument("--keep-temps", action="store_true")
    parser.add_argument("--include-normalized-index", action="store_true")
    parser.add_argument(
        "--compact",
        action="store_true",
        help="Remove empty fields and write compact JSON for large benchmark suites.",
    )
    parser.add_argument("--print", dest="print_report", action="store_true")
    parser.add_argument(
        "--strict-exit",
        action="store_true",
        help="Return exit code 2 when strict certification-grade summary.stage_b_eligible is false.",
    )
    parser.add_argument(
        "--strict-generation-exit",
        action="store_true",
        help="Return exit code 2 when summary.stage_b_generation_eligible is false.",
    )
    parser.add_argument(
        "--strict-continuation-exit",
        action="store_true",
        help="Return exit code 2 only for hard provenance/structural failures; recommended for broad B->C->D benchmark sweeps.",
    )
    return parser


def main() -> None:
    args = build_parser().parse_args()
    if args.version:
        print(f"revision={IMPLEMENTATION_REVISION}")
        print(f"schema_version={SCHEMA_VERSION}")
        print(f"pipeline_id={PIPELINE_ID}")
        print(f"stage_b_path={Path(__file__).resolve()}")
        print(f"evidence_bundler_path={Path(__file__).with_name('evidence_bundler.py').resolve()}")
        return
    if not args.file or not args.out:
        raise SystemExit("--file and --out are required unless --version is used")
    source_path = Path(args.file)
    module = args.module or source_path.stem
    extra_args = list(settings.STAGE_B_FRAMAC_ARGS) + list(args.frama_c_arg)
    report = run_stage_b(
        str(source_path),
        module,
        original_file=args.original_file,
        stage_a_report_path=args.stage_a_report,
        project_root=args.project_root,
        framac_bin=args.frama_c_bin,
        process_timeout=args.process_timeout,
        extra_framac_args=extra_args,
        cache_dir=args.cache_dir,
        use_cache=not args.no_cache,
        require_normalization=(
            settings.STAGE_B_REQUIRE_FRAMAC_NORMALIZATION and not args.no_normalize
        ),
        normalize=not args.no_normalize,
        allow_source_fallback=args.allow_source_fallback,
        keep_temps=args.keep_temps,
        include_normalized_index=args.include_normalized_index,
    )
    output = Path(args.out)
    output.parent.mkdir(parents=True, exist_ok=True)
    output_payload = compact_json_value(report) if args.compact else report
    output.write_text(
        json.dumps(
            output_payload,
            ensure_ascii=False,
            indent=None if args.compact else 2,
            separators=(",", ":") if args.compact else None,
        ),
        encoding="utf-8",
    )
    summary = report.get("summary", {})
    print(
        "Stage B complete: "
        f"status={report.get('run_status')} "
        f"frontend={summary.get('frontend_completed')} "
        f"functions={summary.get('functions', 0)} "
        f"loops={summary.get('loops', 0)} "
        f"calls={summary.get('calls', 0)} "
        f"facts={summary.get('evidence_facts', 0)} "
        f"exit_summaries={summary.get('observable_exit_summaries', 0)} "
        f"open_goal_coverage={summary.get('open_goal_link_coverage')} "
        f"eligible={summary.get('stage_b_eligible')} "
        f"generation_eligible={summary.get('stage_b_generation_eligible', summary.get('stage_b_eligible'))}"
    )
    duration_seconds = float(report.get("duration_seconds", 0.0) or 0.0)
    print(f"Runtime: total={duration_seconds:.2f}s")
    print(f"Report: {output}")
    if args.print_report:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    if args.strict_continuation_exit and not summary.get("stage_b_continuation_eligible", False):
        raise SystemExit(2)
    if args.strict_exit and not summary.get("stage_b_eligible"):
        raise SystemExit(2)
    if args.strict_generation_exit and not summary.get(
        "stage_b_generation_eligible", summary.get("stage_b_eligible", False)
    ):
        raise SystemExit(2)


if __name__ == "__main__":
    main()

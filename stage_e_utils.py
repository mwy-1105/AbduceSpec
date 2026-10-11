"""Dependency-free Stage-E helpers."""
from __future__ import annotations

COMPONENT_REVISION = "StageE.12.14"

import hashlib
import json
import os
from pathlib import Path
import tempfile
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Tuple


def load_json(path: str) -> Dict[str, Any]:
    with open(path, "r", encoding="utf-8") as handle:
        data = json.load(handle)
    if not isinstance(data, dict):
        raise ValueError(f"JSON root must be an object: {path}")
    return data


def canonical_json(value: Any) -> str:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def sha256_file(path: str) -> str:
    with open(path, "rb") as handle:
        digest = hashlib.sha256()
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def stable_id(prefix: str, *parts: Any, length: int = 20) -> str:
    payload = canonical_json(list(parts)).encode("utf-8")
    return f"{prefix}:{hashlib.sha256(payload).hexdigest()[:length]}"


def atomic_write_text(path: str, text: str) -> None:
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    fd, temp_name = tempfile.mkstemp(prefix=f".{target.name}.", suffix=".tmp", dir=str(target.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(text)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(temp_name, target)
    except Exception:
        try:
            os.unlink(temp_name)
        except OSError:
            pass
        raise


def atomic_write_json(path: str, value: Mapping[str, Any], *, compact: bool = False) -> None:
    if compact:
        text = json.dumps(value, ensure_ascii=False, sort_keys=False, separators=(",", ":")) + "\n"
    else:
        text = json.dumps(value, ensure_ascii=False, indent=2, sort_keys=False) + "\n"
    atomic_write_text(path, text)


def as_list(value: Any) -> List[Any]:
    return list(value) if isinstance(value, list) else []


def as_mapping(value: Any) -> Mapping[str, Any]:
    return value if isinstance(value, Mapping) else {}


def bool_field(mapping: Mapping[str, Any], key: str, default: bool = False) -> bool:
    value = mapping.get(key, default)
    return bool(value)


def int_field(mapping: Mapping[str, Any], key: str, default: int = 0) -> int:
    try:
        return int(mapping.get(key, default) or 0)
    except (TypeError, ValueError):
        return default


def float_field(mapping: Mapping[str, Any], key: str, default: float = 0.0) -> float:
    try:
        return float(mapping.get(key, default) or 0.0)
    except (TypeError, ValueError):
        return default


def compact_text(text: str) -> str:
    return "".join(str(text or "").split())


def unique_preserve(values: Iterable[str]) -> List[str]:
    seen = set()
    out: List[str] = []
    for value in values:
        value = str(value or "")
        if not value or value in seen:
            continue
        seen.add(value)
        out.append(value)
    return out


def sorted_unique(values: Iterable[str]) -> List[str]:
    return sorted(set(str(v) for v in values if str(v)))


def report_impl(report: Mapping[str, Any]) -> Mapping[str, Any]:
    metadata = as_mapping(report.get("metadata"))
    implementation = as_mapping(metadata.get("implementation"))
    if implementation:
        return implementation
    return as_mapping(report.get("implementation"))


def stage_a_summary(report: Mapping[str, Any]) -> Mapping[str, Any]:
    return as_mapping(report.get("summary"))


def stage_a_goal_accounting_complete(report: Mapping[str, Any]) -> bool:
    summary = stage_a_summary(report)
    if "goal_accounting_complete" in summary:
        return bool(summary.get("goal_accounting_complete"))
    return bool(as_mapping(report.get("accounting")).get("goal_accounting_complete", False))


def stage_a_smoke_complete(report: Mapping[str, Any]) -> bool:
    summary = stage_a_summary(report)
    if "smoke_assessment_complete" in summary:
        return bool(summary.get("smoke_assessment_complete"))
    return bool(as_mapping(report.get("accounting")).get("smoke_assessment_complete", False))




def stage_a_soundness_clear(report: Mapping[str, Any]) -> bool:
    """Return whether Stage A reports no blocking certification soundness hazard.

    Open proof obligations are *not* a soundness hazard: Stage E is precisely
    trying to close them.  This gate is for parser/model/tool hazards recorded by
    Stage A's soundness accounting.  Older compatible synthetic tests may omit
    the section; in that case only explicit blocking hazards fail the gate.
    """
    metadata = as_mapping(report.get("metadata"))
    soundness = as_mapping(metadata.get("soundness"))
    if not soundness:
        soundness = as_mapping(report.get("soundness"))
    if "certification_soundness_clear" in soundness:
        return bool(soundness.get("certification_soundness_clear"))
    return not bool(as_list(soundness.get("blocking_hazards")))


def stage_a_scoped_authority(report: Mapping[str, Any]) -> Mapping[str, Any]:
    return as_mapping(report.get("_stage_e_scoped_authority"))


def stage_a_scoped_scope(report: Mapping[str, Any]) -> List[str]:
    meta = stage_a_scoped_authority(report)
    return sorted_unique(str(x) for x in as_list(meta.get("wp_function_scope")) if str(x))


def stage_a_effective_config_fingerprint(report: Mapping[str, Any]) -> str:
    """Return a comparison identity for global or Stage-E focused Stage-A runs.

    Native Stage-A fingerprints remain authoritative when present. A focused
    run may legitimately omit the global fingerprint; Stage E then uses the
    synthetic scope fingerprint attached by StageAVerifier. The synthetic token
    is never accepted for an unscoped report.
    """
    native = str(report.get("config_fingerprint", "") or "")
    if native:
        return "NATIVE:" + native
    meta = stage_a_scoped_authority(report)
    scoped = str(meta.get("scope_config_fingerprint", "") or "")
    if meta and bool(meta.get("enabled")) and scoped:
        return "SCOPED:" + scoped
    return ""


def stage_a_scoped_report_usable(report: Mapping[str, Any]) -> bool:
    """Fail-closed usability for Stage-E function-focused Stage-A observations.

    Stage A's normal report may mark global goal accounting incomplete when an
    explicit ``-wp-fct`` selector intentionally suppresses unrelated functions.
    Stage E may use such a report only when the complete translation unit ran
    cleanly, the scope is explicit, all observed function-bound goals stay in
    that scope, the verification configuration is fingerprinted, and Stage A
    reports no soundness hazard.  This is an observation-scope adjustment, not a
    relaxation of WP proof validity.
    """
    meta = stage_a_scoped_authority(report)
    scope = set(stage_a_scoped_scope(report))
    if not meta or not bool(meta.get("enabled")) or not scope:
        return False
    if not bool(meta.get("execution_ok")) or not bool(meta.get("report_materialized", True)):
        return False
    if str(report.get("run_status", "")) not in {"COMPLETED", "NO_GOALS"}:
        return False
    if not stage_a_soundness_clear(report):
        return False
    # StageA.4.4 exposes its own direct-certification scope metadata.  When the
    # native focus route is used, require Stage A's declared scope to match the
    # Stage-E authority decoration exactly and require the report to remain
    # explicitly excluded from ordinary proof-demand handoff.  This prevents a
    # stale/unfocused report from being promoted merely because E requested a
    # focused command line.
    focus_mode = str(meta.get("focus_mode", ""))
    native_scope = meta.get("native_stage_a_scope", {})
    if focus_mode == "NATIVE_STAGE_A44_FOCUS_FUNCTION":
        if not isinstance(native_scope, Mapping):
            return False
        native_functions = set(str(x) for x in as_list(native_scope.get("functions")) if str(x))
        if native_functions != scope:
            return False
        if bool(native_scope.get("full_translation_unit_coverage", True)):
            return False
        if bool(native_scope.get("proof_demand_input_eligible", True)):
            return False
    # Focused Stage-A runs may omit the native global config fingerprint even
    # though Stage E invoked baseline/candidate under the exact same -wp-fct
    # configuration. In that case the verifier decorator supplies a synthetic
    # scope configuration identity derived from the Stage-A runtime fingerprint
    # plus exact extra args. One of the two identities must exist.
    native_fp = str(report.get("config_fingerprint", "") or "")
    scoped_fp = str(meta.get("scope_config_fingerprint", "") or "")
    if not native_fp and not scoped_fp:
        return False
    # A focused report must not silently contain *proof-bearing* obligations
    # attributed to another concrete function.  Stage A may still emit smoke /
    # parser-health properties for the complete translation unit even when WP
    # itself is restricted by ``-wp-fct``.  Those smoke goals are not candidate
    # proof evidence and therefore do not invalidate exact function-scoped WP
    # authority.  Any out-of-scope non-smoke obligation remains fail-closed.
    for goal in as_list(report.get("goals")):
        if not isinstance(goal, Mapping):
            continue
        if bool(goal.get("smoke", False)):
            continue
        fn = str(goal.get("function", "") or goal.get("caller", "") or "")
        if fn and fn not in scope:
            return False
    return True


def stage_a_scoped_certification_eligible(report: Mapping[str, Any]) -> bool:
    if not stage_a_scoped_report_usable(report):
        return False
    if str(report.get("run_status", "")) != "COMPLETED":
        return False
    # NO_GOALS is an authoritative baseline anchor, never candidate proof.
    return any(
        isinstance(goal, Mapping) and not bool(goal.get("smoke", False))
        for goal in as_list(report.get("goals"))
    )

def stage_a_certification_eligible(report: Mapping[str, Any]) -> bool:
    """Return Stage A's explicit certification-grade eligibility.

    Current StageA.4.3 reports expose this both at top level and in summary.
    The conservative compatibility fallback is restricted to reports that are
    otherwise usable and soundness-clear, which keeps synthetic/legacy unit
    fixtures working without weakening current-report handling.
    """
    if stage_a_scoped_authority(report):
        return stage_a_scoped_certification_eligible(report)
    if "certification_eligible" in report:
        return bool(report.get("certification_eligible"))
    summary = stage_a_summary(report)
    if "certification_eligible" in summary:
        return bool(summary.get("certification_eligible"))
    return bool(stage_a_materialized(report) and stage_a_goal_accounting_complete(report) and stage_a_smoke_complete(report) and stage_a_soundness_clear(report))


def stage_a_materialized(report: Mapping[str, Any]) -> bool:
    return str(report.get("run_status", "")) in {"COMPLETED", "NO_GOALS"}


def stage_a_authoritative_empty(report: Mapping[str, Any]) -> bool:
    """Return whether Stage A authoritatively reports an empty WP goal set.

    ``NO_GOALS`` is not a verifier failure.  It is the proof-side analogue of
    Stage C's AUTHORITATIVE_EMPTY_GOAL_SET: there is simply no baseline proof
    obligation to preserve.  Candidate runs may still create new WP obligations,
    which must be proved before Stage E can admit a clause.
    """
    return bool(
        str(report.get("run_status", "")) == "NO_GOALS"
        and stage_a_materialized(report)
        and stage_a_soundness_clear(report)
    )


def stage_a_baseline_anchor_usable(report: Mapping[str, Any]) -> bool:
    return bool(
        stage_a_authoritative_empty(report)
        or (stage_a_materialized(report) and stage_a_goal_accounting_complete(report) and stage_a_smoke_complete(report))
    )


def stage_a_report_usable(report: Mapping[str, Any]) -> bool:
    # Focused Stage-E observations intentionally suppress unrelated WP goals; a
    # separate fail-closed policy validates that scope before accepting it.
    if stage_a_scoped_authority(report):
        return stage_a_scoped_report_usable(report)
    # A NO_GOALS report is a trustworthy empty comparison anchor.  It is not
    # itself proof evidence for a new clause; candidate certification still
    # requires a certification-eligible candidate report with attributable goals.
    return stage_a_baseline_anchor_usable(report)


def goal_passed(goal: Mapping[str, Any]) -> bool:
    if goal.get("passed") is True:
        return True
    verdict = str(goal.get("verdict", "")).upper()
    return verdict in {"VALID", "PROVED", "TRUE"}


def goal_open(goal: Mapping[str, Any]) -> bool:
    return not bool(goal.get("smoke", False)) and not goal_passed(goal)


def explicit_invalid(goal: Mapping[str, Any]) -> bool:
    return str(goal.get("verdict", "")).upper() in {"INVALID", "FALSE", "FAIL", "FAILED", "COUNTEREXAMPLE"}


def goal_ref(goal: Mapping[str, Any]) -> Dict[str, Any]:
    return {
        "goal_id": str(goal.get("goal_id", "")),
        "property_id": str(goal.get("property_id", "")),
        "function": str(goal.get("function", "")),
        "caller": str(goal.get("caller", "")),
        "callee": str(goal.get("callee", "")),
        "kind": str(goal.get("kind", "")),
        "verdict": str(goal.get("verdict", "")),
        "passed": bool(goal_passed(goal)),
        "smoke": bool(goal.get("smoke", False)),
        "property_text": str(goal.get("property_text", "")),
        "original_line": goal.get("original_line"),
        "original_anchor": str(goal.get("original_anchor", "")),
        "program_anchor": str(goal.get("program_anchor", "")),
        "original_program_anchor": str(goal.get("original_program_anchor", "")),
        "semantic_signature": str(goal.get("semantic_signature", "")),
        "relaxed_signature": str(goal.get("relaxed_signature", "")),
    }


def non_smoke_goals(report: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    return [x for x in as_list(report.get("goals")) if isinstance(x, Mapping) and not bool(x.get("smoke", False))]


def smoke_goals(report: Mapping[str, Any]) -> List[Mapping[str, Any]]:
    return [x for x in as_list(report.get("goals")) if isinstance(x, Mapping) and bool(x.get("smoke", False))]


def input_descriptor(path: str, payload: Mapping[str, Any]) -> Dict[str, Any]:
    p = Path(path).resolve()
    return {
        "path": str(p),
        "sha256": sha256_file(str(p)),
        "schema_version": str(payload.get("schema_version", "")),
        "run_status": str(payload.get("run_status", "")),
        "module_name": str(payload.get("module_name", "")),
        "implementation": dict(report_impl(payload)),
    }


def path_parent_or_cwd(path: str) -> Path:
    p = Path(path).resolve()
    return p.parent if p.parent.exists() else Path.cwd()


def candidate_group_cost(group: Mapping[str, Any], candidates: Mapping[str, Mapping[str, Any]]) -> float:
    clause_ids = [str(x) for x in as_list(group.get("clause_ids"))]
    clause_cost = float(len(clause_ids))
    risk = 0.0
    complexity = 0.0
    for cid in clause_ids:
        c = candidates.get(cid, {})
        risk += float(len(as_list(c.get("risk_flags"))))
        static = as_mapping(c.get("static_checks"))
        complexity += float_field(static, "ast_nodes", 0.0)
    ranking = as_mapping(group.get("ranking"))
    risk += float_field(ranking, "risk_score", 0.0)
    complexity += float_field(ranking, "complexity_nodes", 0.0)
    return clause_cost + 0.25 * risk + 0.02 * complexity


def objective_ids(group: Mapping[str, Any]) -> Tuple[set, set]:
    demands = set(str(x) for x in as_list(group.get("covered_demand_ids")) if str(x))
    slots = set(str(x) for x in as_list(group.get("covered_completion_slot_ids")) if str(x))
    return demands, slots

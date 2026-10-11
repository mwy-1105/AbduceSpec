"""Structured proof-obligation schema for AbduceSpec Stage A.

Version 2.6 remains the public schema. StageA.4.4 adds additive proof-outcome
classification and a property-anchored stable goal signature while preserving the
existing semantic/relaxed signatures used by downstream stages.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
from enum import Enum
import hashlib
import json
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence

from source_map import anchor_core, normalize_property_text
from stage_a_build import IMPLEMENTATION_REVISION, SCHEMA_VERSION

STAGE_A_IMPLEMENTATION_REVISION = IMPLEMENTATION_REVISION


class RunStatus(str, Enum):
    COMPLETED = "COMPLETED"
    TIMEOUT = "TIMEOUT"
    ABORTED = "ABORTED"
    PARSE_ERROR = "PARSE_ERROR"
    ANNOTATION_ERROR = "ANNOTATION_ERROR"
    TOOL_ERROR = "TOOL_ERROR"
    NO_GOALS = "NO_GOALS"


class GoalVerdict(str, Enum):
    VALID = "VALID"
    INVALID = "INVALID"
    UNKNOWN = "UNKNOWN"
    TIMEOUT = "TIMEOUT"
    STEPOUT = "STEPOUT"
    FAILED = "FAILED"
    NO_RESULT = "NO_RESULT"
    EXTERN = "EXTERN"


_OPEN_VERDICTS = {
    GoalVerdict.INVALID.value,
    GoalVerdict.UNKNOWN.value,
    GoalVerdict.TIMEOUT.value,
    GoalVerdict.STEPOUT.value,
    GoalVerdict.FAILED.value,
    GoalVerdict.NO_RESULT.value,
}


def _sha256_text(value: str) -> str:
    return hashlib.sha256(value.encode("utf-8", errors="replace")).hexdigest()


def normalize_ws(value: Any) -> str:
    text = "" if value is None else str(value)
    return re.sub(r"\s+", " ", text).strip()


def normalize_identifier(value: Any) -> str:
    """Remove volatile paths/model prefixes without erasing semantic indices."""
    text = normalize_ws(value).lower()
    text = re.sub(r"(?:[a-z]:)?[/\\][^\s'\"]*?wp_[^/\\\s'\"]+[/\\]", "<tmp>/", text)
    return text


def infer_goal_kind(
    goal_id: str = "",
    property_id: str = "",
    description: str = "",
    smoke: bool = False,
) -> str:
    if smoke:
        return "SMOKE"
    text = " ".join([goal_id, property_id, description]).lower()
    if "pre-condition" in text or "precondition" in text or "requires" in text:
        if "call" in text or "instance" in text:
            return "CALL_PRECONDITION"
        return "PRECONDITION"
    if "post-condition" in text or "postcondition" in text or "ensures" in text:
        return "POSTCONDITION"
    if "loop assigns" in text or ("assigns" in text and "loop" in text):
        return "LOOP_ASSIGNS"
    if "assigns" in text or "from" in text:
        return "ASSIGNS"
    if "invariant" in text:
        if any(token in text for token in ("establish", "init", "entry")):
            return "LOOP_INVARIANT_ESTABLISH"
        if any(token in text for token in ("preserv", "step", "body")):
            return "LOOP_INVARIANT_PRESERVE"
        return "LOOP_INVARIANT"
    if "variant" in text or "decreases" in text or "terminat" in text:
        return "TERMINATION"
    if "assert" in text:
        return "ASSERTION"
    if "complete behaviors" in text:
        return "COMPLETE_BEHAVIORS"
    if "disjoint behaviors" in text:
        return "DISJOINT_BEHAVIORS"
    if "default behavior" in text:
        return "DEFAULT_BEHAVIOR"
    if "exit-condition" in text or "exit condition" in text:
        return "EXIT_CONDITION"
    if "rte" in text or any(
        token in text
        for token in (
            "division_by_zero",
            "index_bound",
            "mem_access",
            "signed_overflow",
            "pointer",
        )
    ):
        return "RTE"
    return "OTHER"


def normalize_verdict(raw: Any, passed: Optional[bool] = None) -> str:
    text = normalize_ws(raw).lower().replace("-", "_").replace(" ", "_")
    aliases = {
        "valid": GoalVerdict.VALID.value,
        "passed": GoalVerdict.VALID.value,
        "true": GoalVerdict.VALID.value,
        "considered_valid": GoalVerdict.VALID.value,
        "invalid": GoalVerdict.INVALID.value,
        "false": GoalVerdict.INVALID.value,
        "unknown": GoalVerdict.UNKNOWN.value,
        "maybe": GoalVerdict.UNKNOWN.value,
        "timeout": GoalVerdict.TIMEOUT.value,
        "stepout": GoalVerdict.STEPOUT.value,
        "failed": GoalVerdict.FAILED.value,
        "failure": GoalVerdict.FAILED.value,
        "noresult": GoalVerdict.NO_RESULT.value,
        "no_result": GoalVerdict.NO_RESULT.value,
        "extern": GoalVerdict.EXTERN.value,
        "": GoalVerdict.NO_RESULT.value,
        "_": GoalVerdict.NO_RESULT.value,
    }
    if text in aliases:
        return aliases[text]
    if passed is True:
        return GoalVerdict.VALID.value
    if passed is False:
        return GoalVerdict.UNKNOWN.value
    return GoalVerdict.NO_RESULT.value


@dataclass
class ProofGoal:
    goal_id: str
    property_id: str = ""
    function: str = ""
    kind: str = "OTHER"
    verdict: str = GoalVerdict.NO_RESULT.value
    passed: bool = False
    smoke: bool = False
    elementary: bool = True
    origin: str = "WP_JSON"
    file: str = ""
    line: Optional[int] = None
    column: Optional[int] = None
    original_line: Optional[int] = None
    property_file: str = ""
    property_line: Optional[int] = None
    caller: str = ""
    callee: str = ""
    property_text: str = ""
    normalized_property_text: str = ""
    source_anchor: str = ""
    original_anchor: str = ""
    program_anchor: str = ""
    original_program_anchor: str = ""
    property_anchor: str = ""
    local_context: List[str] = field(default_factory=list)
    description: str = ""
    provers: List[Dict[str, Any]] = field(default_factory=list)
    proved: Optional[int] = None
    semantic_signature: str = ""
    relaxed_signature: str = ""
    stable_signature: str = ""
    proof_outcome: str = ""
    raw: Dict[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        self.goal_id = normalize_ws(self.goal_id)
        self.property_id = normalize_ws(self.property_id)
        self.function = normalize_ws(self.function)
        self.caller = normalize_ws(self.caller) or self.function
        self.callee = normalize_ws(self.callee)
        self.description = normalize_ws(self.description)
        self.kind = normalize_ws(self.kind) or infer_goal_kind(
            self.goal_id, self.property_id, self.description, self.smoke
        )
        self.verdict = normalize_verdict(self.verdict, self.passed)
        self.property_text = normalize_ws(self.property_text)
        self.normalized_property_text = (
            normalize_property_text(self.normalized_property_text or self.property_text)
        )
        if self.smoke:
            # For WP smoke goals the explicit boolean `passed` is authoritative.
            # Frama-C 29 can retain a raw prover verdict such as `timeout` even
            # when another prover established the smoke goal (`passed=true`,
            # `proved=1`).  Canonicalize successful smoke goals to VALID so raw
            # goal consumers do not mistake them for proof timeouts.
            self.passed = bool(self.passed)
            if self.passed:
                self.verdict = GoalVerdict.VALID.value
            elif self.verdict == GoalVerdict.VALID.value:
                self.verdict = GoalVerdict.FAILED.value
        else:
            self.passed = bool(self.passed) or self.verdict == GoalVerdict.VALID.value
            if self.passed:
                self.verdict = GoalVerdict.VALID.value
        self.refresh_signatures(force=not bool(self.semantic_signature))
        self.proof_outcome = self.compute_proof_outcome()

    @property
    def is_open(self) -> bool:
        return (not self.smoke) and (not self.passed or self.verdict in _OPEN_VERDICTS)

    @property
    def is_valid(self) -> bool:
        return (not self.smoke) and self.passed

    @property
    def smoke_failed(self) -> bool:
        return self.smoke and not self.passed

    def _property_basis(self) -> str:
        if self.normalized_property_text:
            return self.normalized_property_text.lower()
        return normalize_identifier(self.property_id or self.description)

    def compute_semantic_signature(self) -> str:
        payload = {
            "function": normalize_identifier(self.function),
            "kind": normalize_identifier(self.kind),
            "callee": normalize_identifier(self.callee),
            "property": self._property_basis(),
            # Elementary WP goal identifiers distinguish split VCs such as
            # assigns_part01/assigns_part02 and invariant
            # established/preserved. The verification configuration is part of
            # the report fingerprint, so retaining this structural identifier is
            # conservative and avoids false cross-goal matches.
            "elementary_id": normalize_identifier(self.goal_id) if self.elementary else "",
            "program_anchor": normalize_identifier(
                anchor_core(
                    self.original_program_anchor
                    or self.program_anchor
                    or self.original_anchor
                    or self.source_anchor
                )
            ),
        }
        return _sha256_text(json.dumps(payload, sort_keys=True, ensure_ascii=False))

    def compute_relaxed_signature(self) -> str:
        payload = {
            "function": normalize_identifier(self.function),
            "kind": normalize_identifier(self.kind),
            "callee": normalize_identifier(self.callee),
            "property": self._property_basis(),
        }
        return _sha256_text(json.dumps(payload, sort_keys=True, ensure_ascii=False))

    def compute_stable_signature(self) -> str:
        """Goal identity stable across volatile WP elementary identifiers.

        The signature keeps the property semantics, host/callee role and a
        source/program anchor, but deliberately omits ``goal_id``.  It is an
        additive identity channel: downstream code may keep using the stricter
        semantic_signature when split-VC distinction is required.
        """
        payload = {
            "function": normalize_identifier(self.function),
            "kind": normalize_identifier(self.kind),
            "callee": normalize_identifier(self.callee),
            "property": self._property_basis(),
            "program_anchor": normalize_identifier(
                anchor_core(
                    self.original_program_anchor
                    or self.program_anchor
                    or self.original_anchor
                    or self.source_anchor
                )
            ),
        }
        return _sha256_text(json.dumps(payload, sort_keys=True, ensure_ascii=False))

    def compute_proof_outcome(self) -> str:
        if self.smoke:
            return "SMOKE_PASSED" if self.passed else "SMOKE_FAILED"
        if self.verdict == GoalVerdict.VALID.value:
            return "PROVED_VALID"
        if self.verdict == GoalVerdict.INVALID.value:
            return "EXPLICIT_INVALID"
        if self.verdict == GoalVerdict.TIMEOUT.value:
            return "INCONCLUSIVE_TIMEOUT"
        if self.verdict == GoalVerdict.UNKNOWN.value:
            return "INCONCLUSIVE_UNKNOWN"
        if self.verdict == GoalVerdict.STEPOUT.value:
            return "INCONCLUSIVE_STEPOUT"
        if self.verdict == GoalVerdict.FAILED.value:
            return "INCONCLUSIVE_FAILED"
        if self.verdict == GoalVerdict.EXTERN.value:
            return "EXTERNAL_ASSUMPTION"
        return "NO_RESULT"

    def refresh_signatures(self, force: bool = True) -> None:
        if force or not self.semantic_signature:
            self.semantic_signature = self.compute_semantic_signature()
        if force or not self.relaxed_signature:
            self.relaxed_signature = self.compute_relaxed_signature()
        if force or not self.stable_signature:
            self.stable_signature = self.compute_stable_signature()

    def semantic_descriptor(self) -> str:
        return json.dumps(
            {
                "function": normalize_identifier(self.function),
                "kind": normalize_identifier(self.kind),
                "callee": normalize_identifier(self.callee),
                "property": self._property_basis(),
                "elementary_id": normalize_identifier(self.goal_id) if self.elementary else "",
                "program": normalize_identifier(anchor_core(self.original_program_anchor or self.program_anchor)),
            },
            sort_keys=True,
            ensure_ascii=False,
        )

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "ProofGoal":
        allowed = set(cls.__dataclass_fields__)
        return cls(**{key: value for key, value in dict(data).items() if key in allowed})


@dataclass
class VerificationDiagnostic:
    category: str
    message: str
    severity: str = "error"
    file: str = ""
    line: Optional[int] = None
    column: Optional[int] = None
    subtype: str = ""
    raw: str = ""

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass
class VerificationReport:
    module_name: str
    run_status: str
    source_sha256: str
    config_fingerprint: str
    goals: List[ProofGoal] = field(default_factory=list)
    report_properties: List[ProofGoal] = field(default_factory=list)
    diagnostics: List[VerificationDiagnostic] = field(default_factory=list)
    accounting: Dict[str, Any] = field(default_factory=dict)
    schema_version: str = SCHEMA_VERSION
    source_path: str = ""
    original_source_path: str = ""
    command: List[str] = field(default_factory=list)
    return_code: Optional[int] = None
    duration_seconds: float = 0.0
    wp_timeout: int = 0
    process_timeout: int = 0
    wp_model: str = ""
    provers: List[str] = field(default_factory=list)
    smoke_tests: bool = False
    tool_version: str = ""
    json_report_used: bool = False
    goal_source: str = ""
    stdout: str = ""
    stderr: str = ""
    metadata: Dict[str, Any] = field(default_factory=dict)

    @property
    def comparison_eligible(self) -> bool:
        """Whether the report is complete enough for before/after comparison.

        Smoke-test failures and explicit soundness hazards are verification
        results.  They must remain visible to the diff and certification layers,
        rather than making the authoritative goal inventories incomparable.
        """
        accounting_complete = bool(self.accounting.get("impact_accounting_complete", False))
        smoke_complete = bool(self.accounting.get("smoke_assessment_complete", not self.smoke_tests))
        fatal_diagnostic = any(
            diagnostic.severity.lower() == "fatal"
            for diagnostic in self.diagnostics
        )
        return (
            self.run_status == RunStatus.COMPLETED.value
            and bool(self.goals)
            and accounting_complete
            and smoke_complete
            and not fatal_diagnostic
        )

    @property
    def impact_eligible(self) -> bool:
        """Backward-compatible alias for comparison eligibility."""
        return self.comparison_eligible

    @property
    def certification_eligible(self) -> bool:
        soundness = dict(self.metadata.get("soundness") or {})
        blocking = list(soundness.get("blocking_hazards") or [])
        fatal_or_soundness = any(
            diagnostic.severity.lower() in {"fatal", "soundness"}
            for diagnostic in self.diagnostics
        )
        smoke_profile = dict(self.metadata.get("smoke_profile") or {})
        smoke_profile_complete = bool(
            smoke_profile.get("certification_complete", True)
        )
        return (
            self.comparison_eligible
            and not any(goal.smoke_failed for goal in self.goals)
            and not blocking
            and not fatal_or_soundness
            and smoke_profile_complete
        )

    def summary(self) -> Dict[str, Any]:
        non_smoke = [goal for goal in self.goals if not goal.smoke]
        smoke = [goal for goal in self.goals if goal.smoke]
        report_non_smoke = [goal for goal in self.report_properties if not goal.smoke]
        report_smoke = [goal for goal in self.report_properties if goal.smoke]
        counts: Dict[str, int] = {}
        kinds: Dict[str, int] = {}
        for goal in non_smoke:
            counts[goal.verdict] = counts.get(goal.verdict, 0) + 1
            kinds[goal.kind] = kinds.get(goal.kind, 0) + 1
        soundness = dict(self.metadata.get("soundness") or {})
        proof_outcomes: Dict[str, int] = {}
        for goal in non_smoke:
            key = goal.proof_outcome or goal.compute_proof_outcome()
            proof_outcomes[key] = proof_outcomes.get(key, 0) + 1
        demand_coverage = dict(self.metadata.get("proof_demand_coverage") or {})
        proof_service = dict(self.metadata.get("proof_service") or {})
        retry_stats = dict(proof_service.get("retry_statistics") or {})
        return {
            "goal_source": self.goal_source,
            "num_elementary_goals_total": len(self.goals),
            "num_goals": len(non_smoke),
            "num_non_smoke_goals": len(non_smoke),
            "num_valid": sum(1 for goal in non_smoke if goal.is_valid),
            "num_open_obligations": sum(1 for goal in non_smoke if goal.is_open),
            "num_smoke_goals": len(smoke),
            "num_smoke_failures": sum(1 for goal in smoke if goal.smoke_failed),
            "num_report_properties": len(self.report_properties),
            "num_report_open_properties": sum(1 for goal in report_non_smoke if goal.is_open),
            "num_report_smoke_properties": len(report_smoke),
            "verdict_counts": counts,
            "obligation_counts": kinds,
            "proof_outcome_counts": proof_outcomes,
            "num_inconclusive": sum(1 for goal in non_smoke if str(goal.proof_outcome).startswith("INCONCLUSIVE_") or goal.proof_outcome == "NO_RESULT"),
            "num_retry_attempts": int(retry_stats.get("num_retry_attempts") or 0),
            "num_retry_rescued_shards": int(retry_stats.get("num_rescued_shards") or 0),
            "num_retry_rescued_goals": int(retry_stats.get("num_rescued_goals") or 0),
            "proof_demand_function_coverage_ratio": demand_coverage.get("function_coverage_ratio"),
            "num_functions_without_non_smoke_goals": demand_coverage.get("num_functions_without_non_smoke_goals"),
            "num_diagnostics": len(self.diagnostics),
            "num_soundness_hazards": int(soundness.get("num_hazards") or 0),
            "goal_accounting_complete": bool(self.accounting.get("goal_accounting_complete", False)),
            "property_accounting_complete": bool(self.accounting.get("property_accounting_complete", False)),
            "smoke_assessment_complete": bool(self.accounting.get("smoke_assessment_complete", False)),
            "comparison_eligible": self.comparison_eligible,
            "impact_eligible": self.impact_eligible,
            "certification_eligible": self.certification_eligible,
        }

    def to_dict(self, include_raw_output: bool = True) -> Dict[str, Any]:
        result = asdict(self)
        result["summary"] = self.summary()
        result["comparison_eligible"] = self.comparison_eligible
        result["impact_eligible"] = self.impact_eligible
        result["certification_eligible"] = self.certification_eligible
        if not include_raw_output:
            result.pop("stdout", None)
            result.pop("stderr", None)
        return result

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "VerificationReport":
        obj = dict(data)
        obj.pop("summary", None)
        obj.pop("comparison_eligible", None)
        obj.pop("impact_eligible", None)
        obj.pop("certification_eligible", None)
        obj["goals"] = [ProofGoal.from_dict(item) for item in obj.get("goals", [])]
        obj["report_properties"] = [
            ProofGoal.from_dict(item) for item in obj.get("report_properties", [])
        ]
        obj["diagnostics"] = [
            VerificationDiagnostic(**item) if not isinstance(item, VerificationDiagnostic) else item
            for item in obj.get("diagnostics", [])
        ]
        allowed = set(cls.__dataclass_fields__)
        return cls(**{key: value for key, value in obj.items() if key in allowed})


def report_from_any(report: Any) -> VerificationReport:
    if isinstance(report, VerificationReport):
        return report
    if isinstance(report, Mapping):
        return VerificationReport.from_dict(report)
    raise TypeError(f"Unsupported report type: {type(report)!r}")


def config_fingerprint(
    wp_model: str,
    provers: Sequence[str],
    wp_timeout: int,
    smoke_tests: bool,
    extra_args: Optional[Sequence[str]] = None,
    tool_version: str = "",
) -> str:
    payload = {
        "wp_model": normalize_ws(wp_model),
        "provers": sorted(normalize_ws(item) for item in provers),
        "wp_timeout": int(wp_timeout),
        "smoke_tests": bool(smoke_tests),
        "extra_args": list(extra_args or []),
        "tool_version": normalize_ws(tool_version),
    }
    return _sha256_text(json.dumps(payload, sort_keys=True, ensure_ascii=False))


def source_fingerprint(source: str) -> str:
    return _sha256_text(source)


def all_non_smoke_goals_valid(report: Any) -> bool:
    parsed = report_from_any(report)
    goals = [goal for goal in parsed.goals if not goal.smoke]
    return parsed.certification_eligible and bool(goals) and all(goal.is_valid for goal in goals)


def open_goals(report: Any) -> List[ProofGoal]:
    return [goal for goal in report_from_any(report).goals if goal.is_open]


def valid_goals(report: Any) -> List[ProofGoal]:
    return [goal for goal in report_from_any(report).goals if goal.is_valid]

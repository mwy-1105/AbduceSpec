"""Risk-adaptive proof-failure-conditioned D repair for StageE.12.14.

Exact-D WP failures are attributed to selected Stage-D clauses.  ENSURES repair
uses source/evidence-conditioned LLM hypotheses plus deterministic proof-shape
alternatives, all independently checked by Frama-C/WP.  Explicit semantic or
structural failures may be corrected directly.  For TIMEOUT/UNKNOWN parents,
E12.12 permits a metric-facing strict weakening only when it preserves the same
caller-visible observable and passes a generic semantic-retention threshold;
otherwise the certified candidate remains shadow evidence.

ASSIGNS may only select dormant Stage-D alternatives; new REQUIRES and loop
contracts remain Stage-D-owned.  Oracle and benchmark-specific rules are absent.
"""
from __future__ import annotations

from dataclasses import dataclass
import copy
import hashlib
import json
import re
import time
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, MutableMapping, Optional, Sequence, Set, Tuple

from stage_e_abductive_synthesis import (
    _balanced_json, _json_payload_from_model, _plain_ensures_candidates,
    _function_excerpt,
    _invoke_project_api,
    _normalize_model_acsl,
)
from stage_e_build import PRECISION_GUARD_POLICY_VERSION, DEFAULT_TIMEOUT_REPAIR_MIN_SEMANTIC_RETENTION
from stage_e_impact import classify_group_trial
from stage_e_proof_scaffold import materialize_proof_witness
from stage_e_reformulation import expand_candidate_consequences
from stage_e_schema import CertificationStatus
from stage_e_semantic_equivalence import (
    semantic_key, baseline_theory_dominates_candidate, baseline_dominates_candidate,
    clause_equivalent, clause_propositionally_equivalent, complete_conditional_partition_replacement,
    semantic_retention_profile, semantic_role_key, semantic_role_profile,
)
from stage_e_source_recovery import candidate_type_safety
from stage_e_stage_d_replay import StageDBaselineReplay, materialize_refined_portfolio
from stage_e_utils import (
    as_list, as_mapping, sorted_unique, stage_a_report_usable, stage_a_soundness_clear,
    stage_a_scoped_report_usable, stage_a_certification_eligible, non_smoke_goals,
    goal_open, goal_passed,
)
from stage_e_wp import MaterializedBaselineSession, StageAVerifier

COMPONENT_REVISION = "StageE.12.14"

_ACCEPTED = {
    CertificationStatus.CERTIFIED.value,
    CertificationStatus.CERTIFIED_WITH_BOUNDARY_ASSUMPTION.value,
}


@dataclass
class _GuardBudget:
    max_trials: int
    max_seconds: float
    trials: int = 0
    verifier_seconds: float = 0.0

    def can_try(self) -> bool:
        return self.trials < self.max_trials and self.remaining_seconds() > 1.0

    def next(self) -> bool:
        if not self.can_try():
            return False
        self.trials += 1
        return True

    def charge(self, seconds: float) -> None:
        self.verifier_seconds += max(0.0, float(seconds or 0.0))

    def remaining_seconds(self) -> float:
        return max(0.0, float(self.max_seconds) - self.verifier_seconds)


def _sid(prefix: str, *parts: Any) -> str:
    blob = "\x1f".join(str(x) for x in parts)
    return f"{prefix}:{hashlib.sha256(blob.encode('utf-8', errors='replace')).hexdigest()[:20]}"


def _norm_text(text: Any) -> str:
    value = re.sub(r"\s+", "", str(text or "")).rstrip(";")
    value = re.sub(r"^ensures", "", value, flags=re.I)
    return value


def _candidate_map(stage_d: Mapping[str, Any]) -> Dict[str, Mapping[str, Any]]:
    return {
        str(x.get("candidate_id", "")): x
        for x in as_list(stage_d.get("candidates"))
        if isinstance(x, Mapping) and str(x.get("candidate_id", ""))
    }


def _selected_groups(stage_d: Mapping[str, Any], selected_group_ids: Iterable[str]) -> Dict[str, Mapping[str, Any]]:
    wanted = set(str(x) for x in selected_group_ids if str(x))
    return {
        str(x.get("candidate_group_id", "")): x
        for x in as_list(stage_d.get("candidate_groups"))
        if isinstance(x, Mapping) and str(x.get("candidate_group_id", "")) in wanted
    }


def _function_packs(stage_d: Mapping[str, Any]) -> Dict[str, List[Mapping[str, Any]]]:
    out: Dict[str, List[Mapping[str, Any]]] = {}
    for p in as_list(stage_d.get("target_packs")):
        if isinstance(p, Mapping) and str(p.get("target_function", "")):
            out.setdefault(str(p.get("target_function")), []).append(p)
    return out


def _direct_callees(stage_d: Mapping[str, Any], function: str) -> List[str]:
    names: Set[str] = set()
    for p in _function_packs(stage_d).get(function, []):
        summary = as_mapping(p.get("function_summary"))
        names.update(str(x) for x in as_list(summary.get("direct_internal_callees")) if str(x))
    return sorted(names)


def _risk(candidate: Mapping[str, Any]) -> Tuple[float, List[str], str]:
    """Generic metadata risk used only to prioritize auditing, never to delete."""
    kind = str(candidate.get("clause_kind", "")).upper()
    if kind not in {"ENSURES", "ASSIGNS"}:
        return 0.0, [], "NONE"
    score = 0.0
    reasons: List[str] = []
    strategy = str(candidate.get("generation_strategy", "")).upper()
    strength = str(candidate.get("candidate_strength", "")).upper()
    support = str(candidate.get("support_kind", "")).upper()
    risks = [str(x) for x in as_list(candidate.get("risk_flags")) if str(x)]
    if kind == "ASSIGNS":
        if risks:
            score += min(30.0, 10.0 * len(risks)); reasons.append("STAGE_D_RISK_FLAGS")
        if "WIDEN" in strategy or "APPROX" in strategy:
            score += 38.0; reasons.append("WIDENED_OR_APPROXIMATE_FRAME")
        if "PROVISIONAL" in strength or "APPROX" in strength:
            score += 24.0; reasons.append("PROVISIONAL_FRAME")
        if support and "SOURCE" not in support and "WP" not in support:
            score += 16.0; reasons.append("NON_SOURCE_FRAME_SUPPORT")
        tier = "HIGH" if score >= 45 else "MEDIUM" if score >= 24 else "LOW" if score > 0 else "NONE"
        return score, reasons, tier
    if risks:
        score += min(30.0, 10.0 * len(risks)); reasons.append("STAGE_D_RISK_FLAGS")
    if any(tag in strategy for tag in ("LLM", "FALLBACK", "HEURISTIC", "WIDEN", "APPROX")):
        score += 30.0; reasons.append("HIGH_VARIANCE_GENERATION_STRATEGY")
    if any(tag in strength for tag in ("PROVISIONAL", "HEURISTIC", "APPROX", "WEAK")):
        score += 22.0; reasons.append("PROVISIONAL_OR_APPROXIMATE_STRENGTH")
    if support and not any(tag in support for tag in ("SOURCE", "IMPLEMENTATION", "WP")):
        score += 18.0; reasons.append("NON_SOURCE_SUPPORT")
    evidence_count = sum(len(as_list(candidate.get(k))) for k in (
        "source_fact_ids", "source_transition_ids", "source_family_ids", "supported_demand_ids", "source_demand_ids"
    ))
    if evidence_count == 0:
        score += 14.0; reasons.append("NO_DIRECT_EVIDENCE_LINK")
    text = str(candidate.get("rendered_acsl", ""))
    if len(text) > 260:
        score += 8.0; reasons.append("HIGH_EXPRESSION_COMPLEXITY")
    if text.count(r"\old(") + text.count(r"\at(") >= 4:
        score += 6.0; reasons.append("DENSE_PRESTATE_COMPOSITION")
    if "INTERFACE_CLOSED_LOCAL_STATE_PROJECTION" in strategy or "SYMBOLIC_WRITE_LIFTING" in strategy:
        score += 8.0; reasons.append("BOUNDARY_PROJECTION_RISK")
    tier = "HIGH" if score >= 45 else "MEDIUM" if score >= 24 else "LOW"
    return score, reasons, tier



def _split_top_level_commas(text: str) -> List[str]:
    out: List[str] = []
    start = 0
    paren = bracket = brace = 0
    for i, ch in enumerate(text):
        if ch == "(": paren += 1
        elif ch == ")" and paren: paren -= 1
        elif ch == "[": bracket += 1
        elif ch == "]" and bracket: bracket -= 1
        elif ch == "{": brace += 1
        elif ch == "}" and brace: brace -= 1
        elif ch == "," and paren == bracket == brace == 0:
            item = text[start:i].strip()
            if item: out.append(item)
            start = i + 1
    tail = text[start:].strip()
    if tail: out.append(tail)
    return out


def _assigns_targets(candidate: Mapping[str, Any]) -> List[str]:
    text = str(candidate.get("rendered_acsl", "")).strip().rstrip(";").strip()
    if not re.match(r"^assigns\b", text, flags=re.I):
        return []
    body = re.sub(r"^assigns\b", "", text, count=1, flags=re.I).strip()
    if body == r"\nothing":
        return []
    return sorted_unique(re.sub(r"\s+", "", x) for x in _split_top_level_commas(body) if x.strip())


def _dormant_frame_alternatives(
    candidates: Mapping[str, Mapping[str, Any]], *, parent: Mapping[str, Any], exact_ids: Set[str],
) -> List[Mapping[str, Any]]:
    """Already-generated Stage-D frame alternatives for the same function/host.

    No new frame is synthesized here.  Alternatives are ordered by syntactic
    target-set size (narrower first), then deterministic candidate id.
    """
    function = str(parent.get("target_function", ""))
    entity = str(parent.get("target_entity_id", ""))
    out: List[Mapping[str, Any]] = []
    for cid, c in candidates.items():
        if cid in exact_ids:
            continue
        if str(c.get("clause_kind", "")).upper() != "ASSIGNS":
            continue
        if str(c.get("target_function", "")) != function:
            continue
        centity = str(c.get("target_entity_id", ""))
        if entity and centity and centity != entity:
            continue
        if str(c.get("status", "")).upper() not in {"", "STATICALLY_ADMISSIBLE", "ADMISSIBLE"}:
            continue
        out.append(c)
    out.sort(key=lambda c: (len(_assigns_targets(c)), str(c.get("candidate_id", ""))))
    return out


def _strictly_narrower_frame(child: Mapping[str, Any], parent: Mapping[str, Any]) -> bool:
    p = set(_assigns_targets(parent)); c = set(_assigns_targets(child))
    # \nothing is represented as the empty set and is strictly narrower than
    # any non-empty explicit frame.  Empty/failed parses of both sides do not
    # create a false precision ordering.
    return bool(p and c < p) or bool(p and not c and str(child.get("rendered_acsl", "")).strip().lower().startswith(r"assigns \nothing"))


def _same_function_ensures(candidates: Mapping[str, Mapping[str, Any]], ids: Sequence[str], function: str) -> List[str]:
    return [
        cid for cid in ids
        if cid in candidates
        and str(candidates[cid].get("target_function", "")) == function
        and str(candidates[cid].get("clause_kind", "")).upper() == "ENSURES"
    ]


def _theory_redundant_ids(candidates: Mapping[str, Mapping[str, Any]], ids: Sequence[str]) -> Tuple[List[str], List[Dict[str, Any]]]:
    """Conservatively prune same-function ENSURES redundancy.

    The ordering is intentionally proof-like rather than heuristic:

    1. exact semantic equivalence classes are collapsed;
    2. within one semantic-role bucket, pairwise conservative implication is
       used to remove a strictly weaker/equivalent representative;
    3. the remaining same-function theory is checked for propositional
       entailment exactly as in E12.14.

    A semantic-role match *never* licenses deletion by itself.  It only prevents
    unrelated observables/guards from being considered as pairwise substitutes.
    """
    by_function: Dict[str, List[str]] = {}
    for cid in ids:
        c = candidates.get(cid)
        if not c or str(c.get("clause_kind", "")).upper() != "ENSURES":
            continue
        by_function.setdefault(str(c.get("target_function", "")), []).append(cid)

    def rank(cid: str) -> Tuple[int, int, int, int, str]:
        c = candidates[cid]
        evidence = sum(
            len(as_list(c.get(k)))
            for k in (
                "source_fact_ids", "source_transition_ids", "source_family_ids",
                "supported_demand_ids", "residual_gap_atom_ids", "residual_demand_ids",
            )
        )
        source = 2 if "SOURCE" in str(c.get("support_kind", "")).upper() else 1 if "SOURCE" in str(c.get("generation_strategy", "")).upper() else 0
        exact = 2 if "EXACT" in str(c.get("candidate_strength", "")).upper() else 1 if "EXACT" in str(c.get("generation_strategy", "")).upper() else 0
        risk = len(as_list(c.get("risk_flags")))
        return (source, exact, evidence, -risk, cid)

    def pairwise_entails(aid: str, bid: str) -> Tuple[bool, str]:
        a = candidates[aid]; b = candidates[bid]
        ok, why = baseline_dominates_candidate(a, b)
        if ok:
            return True, why or "PAIRWISE_STRUCTURAL_ENTAILMENT"
        ok, why = baseline_theory_dominates_candidate([a], b)
        if ok:
            return True, why or "PAIRWISE_PROPOSITIONAL_ENTAILMENT"
        return False, ""

    pruned: List[str] = []
    records: List[Dict[str, Any]] = []
    for fn, fids in sorted(by_function.items()):
        survivors = list(sorted_unique(fids))

        # Phase 1: exact semantic classes.  Role metadata is recorded to make the
        # reason inspectable without changing the equivalence proof obligation.
        classes: Dict[str, List[str]] = {}
        for cid in survivors:
            classes.setdefault(semantic_key(candidates[cid]), []).append(cid)
        for key, members in sorted(classes.items()):
            if len(members) <= 1:
                continue
            keep = max(members, key=rank)
            for cid in sorted(members):
                if cid == keep:
                    continue
                pruned.append(cid)
                if cid in survivors:
                    survivors.remove(cid)
                records.append({
                    "candidate_id": cid,
                    "function": fn,
                    "reason": "SEMANTIC_EQUIVALENCE",
                    "representative_candidate_id": keep,
                    "semantic_key": key,
                    "semantic_role_key": semantic_role_key(candidates[keep]),
                    "semantic_role": dict(semantic_role_profile(candidates[keep])),
                })

        # Phase 2: role-local pairwise dominance.  Mutual implication is treated
        # as a wider proof-shape equivalence and the evidence-rich representative
        # wins deterministically.  One-way implication always removes the weaker
        # clause because the stronger retained clause preserves its information.
        role_groups: Dict[str, List[str]] = {}
        for cid in survivors:
            role_groups.setdefault(semantic_role_key(candidates[cid]), []).append(cid)
        for rkey, members in sorted(role_groups.items()):
            changed = True
            while changed:
                changed = False
                active = [cid for cid in members if cid in survivors]
                for i, aid in enumerate(active):
                    for bid in active[i + 1:]:
                        a_entails_b, why_ab = pairwise_entails(aid, bid)
                        b_entails_a, why_ba = pairwise_entails(bid, aid)
                        drop = keep = ""; why = ""
                        if a_entails_b and b_entails_a:
                            keep = max((aid, bid), key=rank)
                            drop = bid if keep == aid else aid
                            why = "ROLE_LOCAL_MUTUAL_ENTAILMENT"
                        elif a_entails_b:
                            keep, drop, why = aid, bid, why_ab
                        elif b_entails_a:
                            keep, drop, why = bid, aid, why_ba
                        if not drop:
                            continue
                        if drop in survivors:
                            survivors.remove(drop)
                            pruned.append(drop)
                            records.append({
                                "candidate_id": drop,
                                "function": fn,
                                "reason": "SEMANTIC_ROLE_DOMINANCE",
                                "entailment_reason": why,
                                "representative_candidate_id": keep,
                                "semantic_role_key": rkey,
                                "semantic_role": dict(semantic_role_profile(candidates[keep])),
                            })
                            changed = True
                            break
                    if changed:
                        break

        # Phase 3: conservative same-function theory entailment by the remaining
        # clauses.  This can detect A&&B -> A style redundancy that spans more
        # than one role bucket, while still using the existing sound
        # propositional abstraction.
        changed = True
        while changed:
            changed = False
            for cid in list(survivors):
                others = [candidates[x] for x in survivors if x != cid]
                ok, why = baseline_theory_dominates_candidate(others, candidates[cid])
                if ok:
                    survivors.remove(cid)
                    pruned.append(cid)
                    changed = True
                    records.append({
                        "candidate_id": cid,
                        "function": fn,
                        "reason": "SAME_FUNCTION_D_THEORY_ENTAILMENT",
                        "entailment_reason": why,
                        "semantic_role_key": semantic_role_key(candidates[cid]),
                        "semantic_role": dict(semantic_role_profile(candidates[cid])),
                    })
                    break
    return sorted_unique(pruned), records


def _minimal_context_candidates(
    *, stage_d: Mapping[str, Any], candidates: Mapping[str, Mapping[str, Any]], baseline_ids: Sequence[str], function: str
) -> Tuple[List[Mapping[str, Any]], List[str]]:
    """Proof context without target ENSURES, bounded to target + direct callees."""
    callees = _direct_callees(stage_d, function)
    allowed = set([function] + callees)
    out: List[Mapping[str, Any]] = []
    for cid in baseline_ids:
        c = candidates.get(cid)
        if not c: continue
        fn = str(c.get("target_function", "")); kind = str(c.get("clause_kind", "")).upper()
        if fn == function:
            if kind in {"REQUIRES", "LOOP_INVARIANT", "LOOP_ASSIGNS", "LOOP_VARIANT"}:
                out.append(c)
        elif fn in allowed:
            if kind in {"REQUIRES", "ENSURES", "ASSIGNS", "LOOP_INVARIANT", "LOOP_ASSIGNS", "LOOP_VARIANT"}:
                out.append(c)
    # stable candidate-id dedup
    uniq: Dict[str, Mapping[str, Any]] = {}
    for c in out:
        key = str(c.get("candidate_id", "")) or str(c.get("rendered_acsl", ""))
        uniq[key] = c
    return list(uniq.values()), sorted(allowed)


def _synthetic_group(candidate: Mapping[str, Any]) -> Dict[str, Any]:
    cid = str(candidate.get("candidate_id", ""))
    return {
        "candidate_group_id": _sid("e12pgg", cid),
        "target_pack_id": str(candidate.get("target_pack_id", "")),
        "target_function_id": str(candidate.get("target_function_id", "")),
        "target_function": str(candidate.get("target_function", "")),
        "target_entity_id": str(candidate.get("target_entity_id", "")),
        "interface_slot": "ENSURES",
        "clause_ids": [cid],
        "status": "STATICALLY_ADMISSIBLE",
        "certification_state": "UNCERTIFIED",
        "group_complete": True,
    }



def _direct_target_property_certificate(
    report: Mapping[str, Any], candidate: Mapping[str, Any]
) -> Dict[str, Any]:
    """Return direct WP evidence for the candidate's own ENSURES property.

    In an unscoped full-translation-unit fallback, unrelated baseline goals may
    drift between VALID/TIMEOUT and make whole-report delta comparison
    inconclusive.  For a replacement ENSURES, the soundness fact Stage E needs
    is narrower: the exact newly inserted postcondition itself must be VALID
    under the same parent-excluded contract context.  A directly matched VALID
    WP property is therefore sufficient proof evidence; unrelated timeout noise
    is diagnostic, not a reason to discard a proved clause.  This exception is
    ENSURES-only and still fails closed on parser/soundness/certification errors.
    """
    kind = str(candidate.get("clause_kind", "")).upper()
    if kind != "ENSURES":
        return {"certified": False, "reason": "NOT_ENSURES", "matched_goals": []}
    if not (stage_a_report_usable(report) and stage_a_soundness_clear(report) and stage_a_certification_eligible(report)):
        return {"certified": False, "reason": "REPORT_NOT_CERTIFICATION_ELIGIBLE", "matched_goals": []}
    function = str(candidate.get("target_function", ""))
    wanted = _normalized_clause_body(candidate.get("rendered_acsl", ""))
    if not function or not wanted:
        return {"certified": False, "reason": "MISSING_TARGET_IDENTITY", "matched_goals": []}
    matched: List[Mapping[str, Any]] = []
    for goal in non_smoke_goals(report):
        gkind = str(goal.get("kind", "")).upper()
        if gkind not in {"POSTCONDITION", "ENSURES"}:
            continue
        if str(goal.get("function", "") or goal.get("caller", "")) != function:
            continue
        if _normalized_clause_body(goal.get("property_text", "")) == wanted:
            matched.append(goal)
    refs = [{
        "goal_id": str(g.get("goal_id", "")),
        "property_id": str(g.get("property_id", "")),
        "function": str(g.get("function", "")),
        "kind": str(g.get("kind", "")),
        "verdict": str(g.get("verdict", "")),
        "passed": bool(goal_passed(g)),
        "property_text": str(g.get("property_text", "")),
    } for g in matched]
    if not matched:
        return {"certified": False, "reason": "TARGET_PROPERTY_NOT_FOUND", "matched_goals": refs}
    if not all(goal_passed(g) for g in matched):
        return {"certified": False, "reason": "TARGET_PROPERTY_NOT_ALL_VALID", "matched_goals": refs}
    return {
        "certified": True,
        "reason": "DIRECT_TARGET_POSTCONDITION_WP_VALID",
        "matched_goals": refs,
    }

class _DirectTargetOnlySession:
    """Candidate verifier for exact-attributed ENSURES without a baseline WP rerun.

    The exact-D report already establishes the proof configuration and the parent
    clause's failure.  Re-running a parent-excluded full translation unit merely
    to create a comparison baseline can consume most of E0.  For ENSURES only,
    E12.10 may therefore verify ``original + parent-excluded D context + repair``
    directly and admit it *only* through the exact target postcondition WP
    certificate.  No delta-comparison acceptance is available in this mode.
    """
    def __init__(self, *, verifier: StageAVerifier, report: Mapping[str, Any], root_source: str, context_candidates: Sequence[Mapping[str, Any]]) -> None:
        self.verifier = verifier
        self.report = dict(report)
        self.execution: Dict[str, Any] = {
            "direct_target_only": True,
            "baseline_verification_skipped": True,
            "reason": "EXACT_D_FAILURE_ATTRIBUTION_PLUS_DIRECT_TARGET_CERTIFICATE",
        }
        self._stage_e_root_source_text = root_source
        self._stage_e_context_candidates = [dict(x) for x in context_candidates]
        self._stage_e_direct_target_only = True

    @property
    def config_fingerprint(self) -> str:
        return str(self.report.get("config_fingerprint", "") or "")

    def verify_candidate(self, source_text: str, *, label: str, timeout_override: Optional[float] = None, **_: Any) -> Any:
        return self.verifier.verify_text(
            source_text, label=label, expected_config_fingerprint=self.config_fingerprint,
            timeout_override=timeout_override,
        )


def _verify_candidate(
    *, source_text: str, candidate: Mapping[str, Any], session: MaterializedBaselineSession,
    stage_b: Mapping[str, Any], budget: _GuardBudget, label: str,
    timeout_cap: Optional[float] = None,
) -> Dict[str, Any]:
    """Verify one precision-repair candidate in a coordinate-stable source.

    StageE.12.6 materialized the parent-excluded context first and then inserted
    a candidate into ``session.source_text`` using *original-program* line
    coordinates.  Any earlier contract/loop insertion shifts those coordinates,
    so the second pass can place an ENSURES inside an existing annotation or C
    body and every LLM repair becomes ``ANNOTATION_ERROR`` before WP sees it.

    E12.7 always replays from the immutable original source: baseline is
    ``original + context`` and the trial is ``original + same context +
    candidate`` in one pass.  The proof configuration is unchanged; only the
    materialization coordinate system is repaired.
    """
    cid = str(candidate.get("candidate_id", ""))
    if not budget.next():
        return {"candidate_id": cid, "status": "SKIPPED_BUDGET", "accepted": False, "reason": "PRECISION_GUARD_BUDGET_EXHAUSTED"}

    root_source = str(getattr(session, "_stage_e_root_source_text", source_text) or source_text)
    base_context = [
        dict(x) for x in list(getattr(session, "_stage_e_context_candidates", []) or [])
        if isinstance(x, Mapping)
    ]
    proof_text, manifest = materialize_proof_witness(
        root_source,
        interface_candidates=base_context + [candidate], loop_invariants=[], assertions=[],
    )
    manifest = dict(manifest)
    manifest["coordinate_policy"] = "ORIGINAL_SOURCE_SINGLE_PASS"
    manifest["num_base_context_candidates"] = len(base_context)
    inserted_ids = set(str(x) for x in as_list(manifest.get("selected_candidate_ids")))
    inserted_ids.update(str(x) for x in as_list(manifest.get("loop_scaffold_candidate_ids")))
    if cid and cid not in inserted_ids:
        return {
            "candidate_id": cid,
            "candidate_rendered_acsl": str(candidate.get("rendered_acsl", "")),
            "candidate_generation_strategy": str(candidate.get("generation_strategy", "")),
            "candidate_repair_mode": str(as_mapping(candidate.get("precision_guard")).get("repair_mode", "")),
            "status": "MATERIALIZATION_ERROR",
            "accepted": False,
            "reason": "Candidate insertion anchor was not materialized from original-source coordinates.",
            "materialization": manifest,
        }

    started = time.monotonic()
    try:
        timeout_value = budget.remaining_seconds()
        if timeout_cap is not None:
            timeout_value = min(timeout_value, max(1.0, float(timeout_cap)))
        artifact = session.verify_candidate(proof_text, label=label, timeout_override=timeout_value)
        duration = float(as_mapping(artifact.execution).get("duration_seconds", 0.0) or 0.0)
        if duration <= 0:
            duration = max(0.0, time.monotonic() - started)
        budget.charge(duration)
        direct_only = bool(getattr(session, "_stage_e_direct_target_only", False))
        direct_certificate = _direct_target_property_certificate(artifact.report, candidate)
        if direct_only:
            cert = {"status": CertificationStatus.INCONCLUSIVE.value, "reason": "DIRECT_TARGET_CERTIFICATE_REQUIRED", "proof_impact": {}}
            status = CertificationStatus.INCONCLUSIVE.value
            accepted = False
            reason = "Direct-target-only repair trials are admitted only when the exact target postcondition is WP-VALID."
        else:
            cert = classify_group_trial(
                baseline=session.report,
                candidate_report=artifact.report,
                group=_synthetic_group(candidate),
                candidates={cid: candidate},
                stage_b=stage_b,
                materialization=manifest,
                verifier_execution=artifact.execution,
            )
            status = str(cert.get("status", ""))
            accepted = status in _ACCEPTED
            reason = str(cert.get("reason", ""))
        if not accepted and bool(direct_certificate.get("certified")):
            status = CertificationStatus.CERTIFIED.value
            accepted = True
            reason = (
                "The candidate's exact target postcondition is WP-VALID under the "
                "parent-excluded repair context; unrelated translation-unit timeout "
                "drift is not used to reject this ENSURES certificate."
            )
        diagnostics = [
            {
                "category": str(x.get("category", "")),
                "severity": str(x.get("severity", "")),
                "message": str(x.get("message", ""))[:320],
            }
            for x in as_list(artifact.report.get("diagnostics"))[:6]
            if isinstance(x, Mapping)
        ]
        return {
            "candidate_id": cid,
            "candidate_rendered_acsl": str(candidate.get("rendered_acsl", "")),
            "candidate_generation_strategy": str(candidate.get("generation_strategy", "")),
            "candidate_repair_mode": str(as_mapping(candidate.get("precision_guard")).get("repair_mode", "")),
            "candidate_report_run_status": str(artifact.report.get("run_status", "")),
            "candidate_report_diagnostics": diagnostics,
            "status": status,
            "accepted": accepted,
            "reason": reason,
            "direct_target_property_certificate": direct_certificate,
            "direct_target_only_trial": direct_only,
            "proof_impact": dict(as_mapping(cert.get("proof_impact"))),
            "materialization": manifest,
            "verifier_execution": dict(artifact.execution),
            "verifier_report_path": artifact.report_path,
        }
    except Exception as exc:
        budget.charge(max(0.0, time.monotonic() - started))
        return {
            "candidate_id": cid,
            "candidate_rendered_acsl": str(candidate.get("rendered_acsl", "")),
            "candidate_generation_strategy": str(candidate.get("generation_strategy", "")),
            "candidate_repair_mode": str(as_mapping(candidate.get("precision_guard")).get("repair_mode", "")),
            "status": "VERIFIER_ERROR",
            "accepted": False,
            "reason": f"{type(exc).__name__}: {exc}",
        }



def _collect_referenced_evidence(root: Any, wanted_ids: Set[str], *, limit: int = 32) -> List[Dict[str, Any]]:
    """Collect only records explicitly referenced by the selected Stage-D clause.

    The traversal is schema-tolerant so the guard is not coupled to one benchmark
    or one exact B/C nesting layout.  It never promotes unreferenced observations
    into repair evidence.
    """
    if not wanted_ids or limit <= 0:
        return []
    id_keys = (
        "entity_id", "fact_id", "relation_id", "transition_id", "demand_id",
        "completion_slot_id", "candidate_id", "source_fact_id", "source_transition_id",
    )
    keep_keys = (
        "kind", "fact_type", "function", "original_line", "line", "expression",
        "target", "value", "operator", "predicate", "subject", "interface_slot",
        "completion_role", "demand_kind", "obligation_kind", "confidence", "origin",
        "normalized_text", "source_anchor",
    )
    out: List[Dict[str, Any]] = []
    seen: Set[str] = set()

    def walk(value: Any) -> None:
        if len(out) >= limit:
            return
        if isinstance(value, Mapping):
            matched = ""
            for key in id_keys:
                ident = str(value.get(key, "") or "")
                if ident and ident in wanted_ids:
                    matched = ident
                    break
            if matched and matched not in seen:
                seen.add(matched)
                rec: Dict[str, Any] = {"matched_id": matched}
                for key in id_keys + keep_keys:
                    if key in value and value.get(key) not in (None, "", [], {}):
                        rec[key] = value.get(key)
                out.append(rec)
                if len(out) >= limit:
                    return
            for child in value.values():
                if isinstance(child, (Mapping, list, tuple)):
                    walk(child)
                    if len(out) >= limit:
                        return
        elif isinstance(value, (list, tuple)):
            for child in value:
                walk(child)
                if len(out) >= limit:
                    return

    walk(root)
    return out



def _collect_function_evidence(root: Any, function: str, *, limit: int = 24) -> List[Dict[str, Any]]:
    """Bounded same-function B/C evidence used when a bad D clause has weak links.

    This does not broaden synthesis across functions and never reads an oracle.
    It exists because the selected clauses most in need of repair frequently have
    NO_DIRECT_EVIDENCE_LINK, which otherwise leaves a targeted LLM with only raw
    source text and no structured semantic packet.
    """
    if not function or limit <= 0:
        return []
    keep_keys = (
        "entity_id", "fact_id", "relation_id", "transition_id", "demand_id",
        "kind", "fact_type", "function", "target_function", "original_line", "line",
        "expression", "target", "value", "operator", "predicate", "demand_predicate",
        "demand_semantics", "subject", "interface_slot", "completion_role", "demand_class",
        "path_predicates", "source_anchor", "confidence", "origin",
    )
    out: List[Dict[str, Any]] = []
    seen: Set[str] = set()

    def walk(value: Any) -> None:
        if len(out) >= limit:
            return
        if isinstance(value, Mapping):
            fn = str(value.get("target_function", "") or value.get("function", ""))
            if fn == function:
                rec = {k: value.get(k) for k in keep_keys if k in value and value.get(k) not in (None, "", [], {})}
                key = json.dumps(rec, sort_keys=True, ensure_ascii=False, default=str)
                if rec and key not in seen:
                    seen.add(key); out.append(rec)
                    if len(out) >= limit:
                        return
            for child in value.values():
                if isinstance(child, (Mapping, list, tuple)):
                    walk(child)
                    if len(out) >= limit:
                        return
        elif isinstance(value, (list, tuple)):
            for child in value:
                walk(child)
                if len(out) >= limit:
                    return

    walk(root)
    return out

def _parent_evidence_packet(
    *, stage_b: Mapping[str, Any], stage_c: Mapping[str, Any], parent: Mapping[str, Any], limit: int = 32,
) -> Dict[str, Any]:
    wanted = {
        str(x) for key in (
            "source_fact_ids", "source_transition_ids", "source_family_ids",
            "supported_demand_ids", "source_demand_ids", "covered_completion_slot_ids",
        ) for x in as_list(parent.get(key)) if str(x)
    }
    function = str(parent.get("target_function", ""))
    referenced_b = _collect_referenced_evidence(stage_b, wanted, limit=limit)
    referenced_c = _collect_referenced_evidence(stage_c, wanted, limit=limit)
    # Always include a small same-function packet; it is particularly important
    # when the failed parent has no direct evidence IDs.
    return {
        "referenced_ids": sorted(wanted),
        "stage_b_records": referenced_b,
        "stage_c_records": referenced_c,
        "stage_b_function_records": _collect_function_evidence(stage_b, function, limit=min(24, limit)),
        "stage_c_function_records": _collect_function_evidence(stage_c, function, limit=min(24, limit)),
    }


def _failure_records_for_parent(attribution: Mapping[str, Any], candidate_id: str) -> List[Dict[str, Any]]:
    out: List[Dict[str, Any]] = []
    for raw in as_list(attribution.get("records")):
        if not isinstance(raw, Mapping):
            continue
        if candidate_id not in {str(x) for x in as_list(raw.get("attributed_candidate_ids"))}:
            continue
        out.append({
            "goal_id": str(raw.get("goal_id", "")),
            "function": str(raw.get("function", "")),
            "kind": str(raw.get("kind", "")),
            "verdict": str(raw.get("verdict", "")),
            "property_text": str(raw.get("property_text", "")),
        })
    return out


def _proof_feedback(trials: Sequence[Mapping[str, Any]], *, limit: int = 8) -> List[Dict[str, Any]]:
    """Compact verifier feedback for a second targeted LLM repair round.

    The model sees only proof symptoms and generated hypotheses; it never sees
    an oracle.  This is deliberately lossy so the repair loop remains bounded
    and benchmark independent.
    """
    out: List[Dict[str, Any]] = []
    for raw in trials[-max(0, int(limit)):]:
        if not isinstance(raw, Mapping):
            continue
        impact = as_mapping(raw.get("proof_impact"))
        execution = as_mapping(raw.get("verifier_execution"))
        out.append({
            "candidate_id": str(raw.get("candidate_id", "")),
            "status": str(raw.get("status", "")),
            "reason": str(raw.get("reason", ""))[:600],
            "timed_out": bool(execution.get("timed_out", False)),
            "new_open_non_call_obligations": list(as_list(impact.get("new_open_non_call_obligations")))[:8],
            "new_open_call_preconditions": list(as_list(impact.get("new_open_call_preconditions")))[:8],
            "explicit_invalid_new_goals": list(as_list(impact.get("explicit_invalid_new_goals")))[:8],
        })
    return out


def _repair_messages(
    *, function: str, excerpt: str, parent: Mapping[str, Any], sibling_clauses: Sequence[Mapping[str, Any]],
    evidence_packet: Mapping[str, Any], failure_records: Sequence[Mapping[str, Any]],
    verifier_feedback: Sequence[Mapping[str, Any]], round_index: int, max_candidates: int,
) -> List[Dict[str, str]]:
    payload = {
        "task": "PROOF_FAILURE_CONDITIONED_REPAIR_ONE_SELECTED_STAGE_D_POSTCONDITION",
        "target_function": function,
        "selected_stage_d_clause": str(parent.get("rendered_acsl", "")),
        "generation_strategy": str(parent.get("generation_strategy", "")),
        "candidate_strength": str(parent.get("candidate_strength", "")),
        "support_kind": str(parent.get("support_kind", "")),
        "risk_flags": list(as_list(parent.get("risk_flags"))),
        "source_fact_ids": list(as_list(parent.get("source_fact_ids")))[:20],
        "source_transition_ids": list(as_list(parent.get("source_transition_ids")))[:20],
        "source_demand_ids": list(as_list(parent.get("source_demand_ids")))[:20],
        "wp_failure_records_for_selected_clause": [dict(x) for x in failure_records[:12]],
        "previous_repair_verifier_feedback": [dict(x) for x in verifier_feedback[:8]],
        "other_selected_stage_d_clauses_for_function": [str(x.get("rendered_acsl", "")) for x in sibling_clauses[:24]],
        "source_excerpt": excerpt,
        "referenced_cross_stage_evidence": dict(evidence_packet),
        "repair_round": int(round_index),
        "output_contract": {
            "json_only": True,
            "max_candidates": int(max_candidates),
            "shape": {"candidates": [{
                "acsl": "ensures ...;",
                "repair_mode": "SOURCE_EXACT_CORRECTION|SEMANTIC_EQUIVALENT_REFORMULATION|PATH_PARTITIONED_CORRECTION|MINIMAL_PROVABLE_WEAKENING",
                "preserved_observables": ["\\result", "state-field"],
                "rationale": "..."
            }]},
            "allowed": [
                "function ENSURES only",
                "caller-visible relations over parameters/globals/parameter-reachable memory/\\result/\\old",
                "source-exact correction of the failed semantic target",
                "semantic-equivalent proof-shape reformulation",
                "path-partitioned direct relation",
                "minimal weakening only when an exact/equivalent repair is not justified by source evidence",
            ],
            "forbidden": [
                "requires", "assigns", "loop annotations", "assertions", "new declarations", "source patches",
                "benchmark-specific assumptions", "oracle facts", "claims that a clause is proved",
                "automatic local variables in the function contract", "raw C helper calls inside ACSL",
                "tautologies", "type-range trivia", "unrelated weak corollaries",
            ],
        },
    }
    system = (
        "You are a proof-failure-conditioned formal specification repair component for C/ACSL. "
        "A selected Stage-D ENSURES has failed, timed out, or remained open under Frama-C/WP. "
        "Do NOT merely make the clause arbitrarily weaker. Reconstruct the intended caller-visible semantic target from the function source and the referenced Stage-B/Stage-C evidence. "
        "Prefer, in order: (1) source-exact direct result/state relation, (2) semantically equivalent proof-friendly form, (3) a complete exact path partition that preserves all important branches, and only then (4) a high-retention informative weakening over the same observable. If the failed clause is a conditional relation, emit complementary guarded arms together whenever source evidence supports both; otherwise keep the strongest source-supported branch rather than switching semantic topic. "
        "When prior verifier feedback is present, use it to change proof shape or remove an unsupported subclaim rather than switching to a different semantic topic. "
        "Never add assumptions, never use benchmark/oracle knowledge, never call C functions from ACSL, and never mention automatic locals. "
        "Return JSON only. Frama-C/WP, not you, decides validity."
    )
    user = (
        "Generate at most %d semantically distinct repairs for repair round %d. Keep the repair centered on the failed Stage-D clause's semantic target. "
        "If the parent bundled multiple independent claims, you may return separate atomic repairs. Packet:\n%s"
        % (max_candidates, round_index, json.dumps(payload, ensure_ascii=False))
    )
    return [{"role": "system", "content": system}, {"role": "user", "content": user}]

def _parse_repair_candidates_with_status(content: str) -> Tuple[List[Mapping[str, Any]], str, str]:
    obj, json_error = _json_payload_from_model(content)
    if isinstance(obj, list):
        return [x for x in obj if isinstance(x, Mapping)], "OK", ""
    if isinstance(obj, Mapping):
        seq = obj.get("candidates", [])
        if isinstance(seq, list):
            return [x for x in seq if isinstance(x, Mapping)], "OK", ""
        if any(k in obj for k in ("acsl", "ensures", "rendered_acsl")):
            return [obj], "OK", ""
    plain = [dict(x) for x in _plain_ensures_candidates(content)]
    if plain:
        return plain, "RECOVERED_PLAIN_ENSURES", str(json_error or "")
    if not str(content or "").strip():
        return [], "EMPTY_RESPONSE", ""
    return [], "ERROR", str(json_error or "MODEL_RESPONSE_NOT_JSON")

def _parse_repair_candidates(content: str) -> List[Mapping[str, Any]]:
    # Backward-compatible helper retained for tests/callers.
    items, _status, _error = _parse_repair_candidates_with_status(content)
    return items


def _llm_replacements(
    *, source_path: str, source_text: str, stage_b: Mapping[str, Any], stage_c: Mapping[str, Any],
    stage_d: Mapping[str, Any], parent: Mapping[str, Any], sibling_clauses: Sequence[Mapping[str, Any]],
    failure_records: Sequence[Mapping[str, Any]], verifier_feedback: Sequence[Mapping[str, Any]], round_index: int,
    api_function: str, timeout_seconds: int, max_candidates: int, project_root: str,
    progress=None,
) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    function = str(parent.get("target_function", ""))
    fallback = ""
    for p in _function_packs(stage_d).get(function, []):
        fallback = str(as_mapping(p.get("function")).get("source_excerpt", "") or p.get("source_excerpt", ""))
        if fallback: break
    excerpt = _function_excerpt(source_text, function, fallback, max_chars=12000)
    if progress:
        progress(f"LLM repair fn={function} round={round_index} request=START timeout={int(timeout_seconds)}s")
    call = _invoke_project_api(
        _repair_messages(
            function=function, excerpt=excerpt, parent=parent, sibling_clauses=sibling_clauses,
            evidence_packet=_parent_evidence_packet(stage_b=stage_b, stage_c=stage_c, parent=parent),
            failure_records=failure_records, verifier_feedback=verifier_feedback,
            round_index=round_index, max_candidates=max_candidates,
        ),
        api_function=api_function, timeout=timeout_seconds, project_root=project_root,
    )
    content = str(call.get("content", "") or "")
    response_nonempty = bool(content.strip())
    raw_items: List[Mapping[str, Any]] = []
    parse_status = "NOT_ATTEMPTED"
    parse_error = ""
    if call.get("ok"):
        raw_items, parse_status, parse_error = _parse_repair_candidates_with_status(content)
    call["response_nonempty"] = response_nonempty
    call["response_chars"] = len(content)
    call["parse_status"] = parse_status
    call["parse_error"] = parse_error
    call["num_raw_candidates"] = len(raw_items)
    if not call.get("ok"):
        call["num_admitted_candidates"] = 0
        call["normal_data_returned"] = False
        if progress:
            err = str(call.get("error", "") or "LLM_REQUEST_FAILED").replace("\n", " ").strip()
            if len(err) > 180: err = err[:177] + "..."
            progress(f"LLM repair fn={function} round={round_index} transport=ERROR response=EMPTY chars=0 parse=NOT_ATTEMPTED raw=0 admitted=0 error={err}")
        return [], call
    out: List[Dict[str, Any]] = []
    for raw in raw_items[:max(0, int(max_candidates))]:
        rendered, error, repairs = _normalize_model_acsl(str(raw.get("acsl", raw.get("ensures", raw.get("rendered_acsl", ""))) or ""))
        if error or not rendered:
            continue
        c = dict(parent)
        c["candidate_id"] = _sid("e1211pfr", parent.get("candidate_id", ""), round_index, rendered)
        c["rendered_acsl"] = rendered
        c["generation_strategy"] = "PROOF_FAILURE_CONDITIONED_LLM_REPAIR"
        c["generation_channels"] = sorted_unique(list(as_list(parent.get("generation_channels"))) + ["PRECISION_GUARD", "LLM_REPAIR", "PROOF_FAILURE_CONDITIONED"])
        c["parent_candidate_id"] = str(parent.get("candidate_id", ""))
        repair_mode = str(raw.get("repair_mode", "SOURCE_EXACT_CORRECTION") or "SOURCE_EXACT_CORRECTION").upper()
        if repair_mode not in {"SOURCE_EXACT_CORRECTION", "SEMANTIC_EQUIVALENT_REFORMULATION", "PATH_PARTITIONED_CORRECTION", "MINIMAL_PROVABLE_WEAKENING"}:
            repair_mode = "SOURCE_EXACT_CORRECTION"
        c["precision_guard"] = {
            "policy_version": PRECISION_GUARD_POLICY_VERSION,
            "relation_to_parent": "PROOF_FAILURE_CONDITIONED_REPAIR",
            "repair_mode": repair_mode,
            "repair_round": int(round_index),
            "preserved_observables": [str(x) for x in as_list(raw.get("preserved_observables")) if str(x)][:12],
            "rationale": str(raw.get("rationale", "")),
            "json_escape_repairs": repairs,
            "failure_goal_ids": [str(x.get("goal_id", "")) for x in failure_records if str(x.get("goal_id", ""))],
        }
        c["status"] = "STATICALLY_ADMISSIBLE"
        c["certification_state"] = "UNCERTIFIED"
        ok, _why = candidate_type_safety(c, stage_d)
        if not ok:
            continue
        out.append(c)
    # Stable text dedup.
    seen: Set[str] = set(); unique: List[Dict[str, Any]] = []
    for c in out:
        key = _norm_text(c.get("rendered_acsl"))
        if not key or key in seen or key == _norm_text(parent.get("rendered_acsl")):
            continue
        seen.add(key); unique.append(c)
    call["num_admitted_candidates"] = len(unique)
    call["normal_data_returned"] = bool(call.get("ok") and response_nonempty and parse_status in {"OK", "RECOVERED_PLAIN_ENSURES"})
    if progress:
        transport = "OK" if call.get("ok") else "ERROR"
        response = "NONEMPTY" if response_nonempty else "EMPTY"
        err = str(parse_error or call.get("error", "") or "").replace("\n", " ").strip()
        if len(err) > 180: err = err[:177] + "..."
        suffix = f" error={err}" if err and parse_status == "ERROR" else ""
        progress(
            f"LLM repair fn={function} round={round_index} transport={transport} response={response} "
            f"chars={len(content)} parse={parse_status} raw={len(raw_items)} admitted={len(unique)}{suffix}"
        )
    return unique, call

def _guard_manifest_groups(
    *, stage_d: Mapping[str, Any], exact_manifest: Mapping[str, Any], retained_d_ids: Set[str],
    theory_pruned_ids: Set[str], hard_changed_ids: Set[str], replacement_candidates: Sequence[Mapping[str, Any]],
) -> Tuple[List[str], List[Dict[str, Any]]]:
    selected = _selected_groups(stage_d, as_list(exact_manifest.get("selected_group_ids")))
    keep_groups: List[str] = []
    for gid, group in selected.items():
        members = {str(x) for x in as_list(group.get("clause_ids")) if str(x)}
        # Theory-preserving pruning does not invalidate a group's semantic credit.
        if not (members & hard_changed_ids):
            keep_groups.append(gid)
    synthetic: List[Dict[str, Any]] = []
    for c in replacement_candidates:
        gid = _sid("e12pgg", c.get("candidate_id", ""))
        synthetic.append({
            "candidate_group_id": gid,
            "target_pack_id": str(c.get("target_pack_id", "")),
            "target_function_id": str(c.get("target_function_id", "")),
            "target_function": str(c.get("target_function", "")),
            "interface_slot": "ENSURES",
            "clause_ids": [str(c.get("candidate_id", ""))],
            "status": "STATICALLY_ADMISSIBLE",
            "certification_state": "WP_CERTIFIED_BY_STAGE_E_PRECISION_GUARD",
            "group_complete": True,
            "objective_complete": False,
            "covered_demand_ids": sorted_unique(list(as_list(c.get("supported_demand_ids"))) + list(as_list(c.get("source_demand_ids")))),
            "covered_completion_slot_ids": sorted_unique(as_list(c.get("covered_completion_slot_ids"))),
            "precision_guard_group": True,
        })
        keep_groups.append(gid)
    return sorted_unique(keep_groups), synthetic



def _goal_clause_kind(goal: Mapping[str, Any]) -> str:
    kind = str(goal.get("kind", "") or "").upper()
    if kind in {"POSTCONDITION", "ENSURES"}:
        return "ENSURES"
    if kind == "ASSIGNS":
        return "ASSIGNS"
    if kind in {"PRECONDITION", "REQUIRES"}:
        return "REQUIRES"
    return ""


def _normalized_clause_body(text: Any) -> str:
    value = re.sub(r"\s+", "", str(text or "")).rstrip(";")
    value = re.sub(r"^(?:ensures|assigns|requires)", "", value, flags=re.I)
    return value


def _attribute_unproved_selected_d(
    report: Mapping[str, Any], candidates: Mapping[str, Mapping[str, Any]], exact_ids: Sequence[str]
) -> Dict[str, Any]:
    """Attribute exact-D open goals to selected clauses for repair ranking only."""
    open_goals = [dict(g) for g in non_smoke_goals(report) if goal_open(g)] if report else []
    attributed: Set[str] = set()
    records: List[Dict[str, Any]] = []
    exact_set = {str(x) for x in exact_ids}
    for goal in open_goals:
        gfn = str(goal.get("function", "") or goal.get("caller", "") or "")
        gkind = _goal_clause_kind(goal)
        if gkind not in {"ENSURES", "ASSIGNS"}:
            continue
        gsig = str(goal.get("semantic_signature", "") or "")
        grsig = str(goal.get("relaxed_signature", "") or "")
        gbody = _normalized_clause_body(goal.get("property_text", ""))
        pool: List[Tuple[int, str]] = []
        for cid in sorted(exact_set):
            c = candidates.get(cid)
            if not c or str(c.get("target_function", "")) != gfn or str(c.get("clause_kind", "")).upper() != gkind:
                continue
            score = 0
            if gsig and gsig == str(c.get("semantic_signature", "") or ""):
                score = 5
            elif grsig and grsig == str(c.get("relaxed_signature", "") or ""):
                score = 4
            else:
                cbody = _normalized_clause_body(c.get("rendered_acsl", ""))
                if gbody and cbody and gbody == cbody:
                    score = 3
                elif min(len(gbody), len(cbody)) >= 12 and (gbody in cbody or cbody in gbody):
                    score = 2
            pool.append((score, cid))
        positive = [x for x in pool if x[0] > 0]
        chosen: List[str] = []
        if positive:
            best = max(x[0] for x in positive)
            chosen = [cid for sc, cid in positive if sc == best]
        elif len(pool) == 1:
            chosen = [pool[0][1]]
        attributed.update(chosen)
        records.append({
            "goal_id": str(goal.get("goal_id", "")),
            "function": gfn,
            "kind": gkind,
            "verdict": str(goal.get("verdict", "")),
            "property_text": str(goal.get("property_text", "")),
            "attributed_candidate_ids": sorted_unique(chosen),
        })
    unresolved_records = [r for r in records if not as_list(r.get("attributed_candidate_ids")) and str(r.get("kind", "")) in {"ENSURES", "ASSIGNS"}]
    open_functions_by_kind: Dict[str, List[str]] = {}
    for r in records:
        kind = str(r.get("kind", ""))
        fn = str(r.get("function", ""))
        if kind in {"ENSURES", "ASSIGNS"} and fn:
            open_functions_by_kind.setdefault(kind, []).append(fn)
    return {
        "num_exact_d_open_goals": len(open_goals),
        "num_attributed_unproved_stage_d_clauses": len(attributed),
        "num_unattributed_exact_d_open_goals": len(unresolved_records),
        "attributed_unproved_stage_d_candidate_ids": sorted_unique(attributed),
        "open_functions_by_clause_kind": {k: sorted_unique(v) for k, v in open_functions_by_kind.items()},
        "records": records,
    }



_PROOF_HARDNESS_VERDICTS = {"TIMEOUT", "UNKNOWN", "OPEN", "UNPROVED", "INCONCLUSIVE"}
_EXPLICIT_FAILURE_VERDICTS = {"INVALID", "FALSE", "FAILED", "FAIL", "COUNTEREXAMPLE", "DISPROVED"}

def _failure_is_proof_hardness_only(failure_records: Sequence[Mapping[str, Any]], parent_trial: Mapping[str, Any]) -> bool:
    """Return True when the parent is merely unproved, not semantically falsified.

    Stage-A/WP ``TIMEOUT`` is evidence about proof cost, not about the truth of
    the contract.  E12.10 allowed any WP-valid weakening to replace such a
    parent, which can trade Recall for Precision.  E12.11 therefore permits a
    metric-facing TIMEOUT repair only when semantics are structurally preserved.
    """
    verdicts={str(x.get("verdict","") or "").upper() for x in failure_records if str(x.get("verdict","") or "")}
    if str(parent_trial.get("status","") or "").upper() == CertificationStatus.INVALID.value:
        return False
    if bool(as_list(as_mapping(parent_trial.get("proof_impact")).get("explicit_invalid_new_goals"))):
        return False
    if verdicts & _EXPLICIT_FAILURE_VERDICTS:
        return False
    return bool(verdicts) and verdicts.issubset(_PROOF_HARDNESS_VERDICTS)

def _timeout_safe_certified_set(
    parent: Mapping[str, Any],
    certified: Sequence[Tuple[Dict[str, Any], Dict[str, Any], str]],
    *,
    min_retention: float = DEFAULT_TIMEOUT_REPAIR_MIN_SEMANTIC_RETENTION,
) -> Tuple[List[Tuple[Dict[str, Any], Dict[str, Any], str]], List[Dict[str, Any]], str]:
    """Select metric-facing repairs for a proof-hard parent.

    E12.11 admitted only exact/equivalent repairs or a complete two-arm
    conditional partition.  That is semantically pristine but can suppress
    useful Stage-E corrections when the original D clause is proof-hard and the
    implementation supports only a simpler caller-visible facet within budget.

    E12.12 keeps the strong cases first, then admits *one* WP-certified strict
    weakening when it preserves the same observable and reaches a generic
    semantic-retention threshold.  Lower-retention candidates remain certified
    shadow evidence.  This is risk-adaptive rather than benchmark-specific.
    """
    if not certified:
        return [], [], "NO_CERTIFIED_REPAIR"
    safe: List[Tuple[Dict[str, Any], Dict[str, Any], str]] = []
    shadow: List[Dict[str, Any]] = []
    scored_weakenings: List[Tuple[float, Tuple[Dict[str, Any], Dict[str, Any], str], Dict[str, Any]]] = []
    for item in certified:
        cand, trial, kind = item
        eq = clause_equivalent(parent, cand)
        peq, peq_reason = clause_propositionally_equivalent(parent, cand)
        pdom, pdom_reason = baseline_dominates_candidate(parent, cand)
        profile = dict(semantic_retention_profile(parent, cand))
        if eq or peq:
            safe.append(item)
            continue
        shadow_record = {
            "candidate_id": str(cand.get("candidate_id", "")),
            "rendered_acsl": str(cand.get("rendered_acsl", "")),
            "repair_mode": str(as_mapping(cand.get("precision_guard")).get("repair_mode", "")),
            "proof_status": str(trial.get("status", "")),
            "strict_weakening_of_parent": bool(pdom),
            "weakening_reason": pdom_reason,
            "semantic_equivalence_reason": peq_reason,
            "semantic_retention": profile,
            "shadow_reason": "LOW_RETENTION_OR_UNCLASSIFIED_PROOF_HARD_REPAIR",
        }
        score = float(profile.get("score", 0.0) or 0.0)
        anchor = bool(profile.get("observable_anchor_preserved", False))
        if score >= float(min_retention) and anchor:
            scored_weakenings.append((score, item, shadow_record))
        else:
            shadow.append(shadow_record)

    # A complete partition is safe as a set even if each arm is individually a
    # strict consequence.  Prefer it over every heuristic high-retention repair.
    partition_pair: List[Tuple[Dict[str, Any], Dict[str, Any], str]] = []
    for i in range(len(certified)):
        for j in range(i + 1, len(certified)):
            complete, _why = complete_conditional_partition_replacement(parent, [certified[i][0], certified[j][0]])
            if complete:
                partition_pair = [certified[i], certified[j]]
                break
        if partition_pair:
            break
    if safe:
        return safe, shadow, "SEMANTIC_EQUIVALENCE_ONLY"
    if partition_pair:
        return partition_pair, shadow, "COMPLETE_EXACT_CONDITIONAL_PARTITION"
    if scored_weakenings:
        # One high-retention weakening per proof-hard parent bounds metric noise
        # while restoring the active repair behavior lost in E12.11.
        scored_weakenings.sort(key=lambda x: (-x[0], str(x[1][0].get("candidate_id", ""))))
        chosen = scored_weakenings[0][1]
        for _score, _item, rec in scored_weakenings[1:]:
            rec["shadow_reason"] = "LOWER_RANKED_HIGH_RETENTION_ALTERNATIVE"
            shadow.append(rec)
        return [chosen], shadow, "RISK_ADAPTIVE_HIGH_RETENTION_WEAKENING"
    return [], shadow, "ONLY_LOW_RETENTION_OR_UNPROVEN_WEAKENINGS"

def _select_certified_component_set(
    certified: Sequence[Tuple[Dict[str, Any], Dict[str, Any], str]], *, max_repairs: int
) -> List[Tuple[Dict[str, Any], Dict[str, Any], str]]:
    def rank(item: Tuple[Dict[str, Any], Dict[str, Any], str]) -> Tuple[int, int, int, str]:
        cand, _trial, kind = item
        mode = str(as_mapping(cand.get("precision_guard")).get("repair_mode", "")).upper()
        mode_rank = {
            "SOURCE_EXACT_CORRECTION": 0,
            "SEMANTIC_EQUIVALENT_REFORMULATION": 1,
            "PATH_PARTITIONED_CORRECTION": 2,
            "MINIMAL_PROVABLE_WEAKENING": 4,
        }.get(mode, 3 if kind == "LLM_FAILURE_REPAIR" else 5)
        # Prefer direct relational shapes over short weak trivia.  Length is only
        # a late tie-breaker; E12.4 incorrectly favored the shortest consequence.
        text = str(cand.get("rendered_acsl", ""))
        relational = 0 if any(tok in text for tok in ("==", "<==>", "==>", r"\old(")) else 1
        return (mode_rank, relational, -min(len(text), 800), str(cand.get("candidate_id", "")))
    ordered = sorted(certified, key=rank)
    out: List[Tuple[Dict[str, Any], Dict[str, Any], str]] = []
    seen: Set[str] = set()
    for item in ordered:
        key = semantic_key(item[0])
        if not key or key in seen:
            continue
        seen.add(key)
        out.append(item)
        if len(out) >= max(1, int(max_repairs)):
            break
    return out


def _diagnostic_structural_invalid_ids(
    report: Mapping[str, Any], candidates: Mapping[str, Mapping[str, Any]], selected_ids: Sequence[str],
    *, exact_source_text: str = "", exact_manifest: Mapping[str, Any] | None = None,
) -> Tuple[Set[str], List[Dict[str, Any]]]:
    """Conservatively identify selected-D clauses named by fatal ACSL diagnostics.

    Two generic certificates are accepted:
      1) Frama-C explicitly names an ``unbound logic variable X`` and the
         selected annotation lexically references X;
      2) a fatal PARSE/ANNOTATION diagnostic points to the exact generated line
         occupied by one selected candidate inside the Stage-D insertion block.

    The second rule uses the already replayed exact-D source and manifest; it is
    not benchmark-specific and does not guess from nearby lines.  Ambiguous
    diagnostics remain diagnostic-only.
    """
    selected = {str(x) for x in selected_ids}
    bad: Set[str] = set()
    records: List[Dict[str, Any]] = []

    # Build exact generated-line -> selected candidate mapping from replay text.
    line_to_candidates: Dict[int, Set[str]] = {}
    if exact_source_text and exact_manifest:
        cursor = 0
        for ins in as_list(exact_manifest.get("insertions")):
            if not isinstance(ins, Mapping):
                continue
            block = str(ins.get("rendered_block", ""))
            if not block:
                continue
            pos = exact_source_text.find(block, cursor)
            if pos < 0:
                pos = exact_source_text.find(block)
            if pos < 0:
                continue
            cursor = pos + len(block)
            first_line = exact_source_text[:pos].count("\n") + 1
            block_lines = block.splitlines()
            for cid in [str(x) for x in as_list(ins.get("candidate_ids")) if str(x) in selected]:
                c = candidates.get(cid)
                if not c:
                    continue
                rendered = re.sub(r"\s+", "", str(c.get("rendered_acsl", "")))
                if not rendered:
                    continue
                matching = []
                for i, line in enumerate(block_lines):
                    compact = re.sub(r"\s+", "", line)
                    if rendered in compact or compact in rendered:
                        matching.append(first_line + i)
                if len(matching) == 1:
                    line_to_candidates.setdefault(matching[0], set()).add(cid)

    for diag in as_list(report.get("diagnostics")):
        if not isinstance(diag, Mapping):
            continue
        message = str(diag.get("message", ""))
        category = str(diag.get("category", "")).upper()
        severity = str(diag.get("severity", "")).lower()
        if severity not in {"fatal", "error"} and category not in {"PARSE_ERROR", "ANNOTATION_ERROR"}:
            continue

        # Certificate 1: explicit unbound logic identifier.
        m = re.search(r"unbound\s+logic\s+variable\s+([A-Za-z_]\w*)", message, flags=re.I)
        if m:
            symbol = m.group(1)
            matched = []
            for cid in sorted(selected):
                c = candidates.get(cid)
                if c and re.search(rf"\b{re.escape(symbol)}\b", str(c.get("rendered_acsl", ""))):
                    bad.add(cid); matched.append(cid)
            records.append({
                "diagnostic_category": category,
                "diagnostic_message": message,
                "unbound_logic_variable": symbol,
                "matched_candidate_ids": matched,
                "decision_basis": "FRAMA_C_FATAL_UNBOUND_LOGIC_VARIABLE",
            })
            continue

        # Certificate 2: exact line attribution to one candidate annotation.
        lm = re.search(r"\b[^\s:]+\.c:(\d+)\b", message)
        if lm and category in {"PARSE_ERROR", "ANNOTATION_ERROR"}:
            line = int(lm.group(1))
            matched = sorted(line_to_candidates.get(line, set()))
            if len(matched) == 1:
                bad.add(matched[0])
                records.append({
                    "diagnostic_category": category,
                    "diagnostic_message": message,
                    "generated_line": line,
                    "matched_candidate_ids": matched,
                    "decision_basis": "FRAMA_C_FATAL_EXACT_GENERATED_CANDIDATE_LINE",
                })
            elif matched:
                records.append({
                    "diagnostic_category": category,
                    "diagnostic_message": message,
                    "generated_line": line,
                    "matched_candidate_ids": matched,
                    "decision_basis": "AMBIGUOUS_GENERATED_LINE_DIAGNOSTIC_ONLY",
                })
    return bad, records

def _e128_reference_seconds(report: Mapping[str, Any]) -> float:
    summary = as_mapping(report.get("summary"))
    for value in (summary.get("runtime_total_seconds"), summary.get("total_runtime_seconds"), report.get("duration_seconds")):
        try:
            f = float(value or 0.0)
            if f > 0:
                return f
        except (TypeError, ValueError):
            pass
    return 20.0


def _budget_fair_candidate_timeout(
    budget: _GuardBudget, session: Any, *, remaining_targets: int = 1,
) -> float:
    """Return a viable proof window, or 0 when starting a trial would be waste.

    E12.9 sometimes launched the last critical repair with only 4--20 seconds
    left even though one complete Stage-A pass had just cost about 20--30 seconds.
    Such a trial is predictably uninformative and steals budget from later phases.
    E12.10 admits a WP trial only when the remaining budget can fund a baseline-
    calibrated viability window.  The cap remains bounded; this is not a blanket
    budget increase.
    """
    remaining = budget.remaining_seconds()
    if remaining <= 1.0:
        return 0.0
    reference = _e128_reference_seconds(session.report)
    natural = min(120.0, max(36.0, 2.05 * reference + 6.0))
    minimum_viable = max(26.0, 1.50 * reference + 4.0)
    if remaining < minimum_viable:
        return 0.0
    slots = max(1, min(3, int(remaining_targets)))
    fair = remaining / slots
    return max(minimum_viable, min(remaining, natural, max(minimum_viable, fair)))

def _cluster_risk_phase_by_function(
    rows: Sequence[Tuple[float, str, List[str], str]],
    *, candidates: Mapping[str, Mapping[str, Any]],
) -> List[Tuple[float, str, List[str], str]]:
    """Stable per-function clustering without changing phase priority."""
    ordered = sorted(rows, key=lambda x: (-float(x[0]), str(x[1])))
    fn_rank: Dict[str, int] = {}
    for i, row in enumerate(ordered):
        fn = str(candidates.get(str(row[1]), {}).get("target_function", ""))
        fn_rank.setdefault(fn, i)
    return sorted(ordered, key=lambda x: (
        fn_rank.get(str(candidates.get(str(x[1]), {}).get("target_function", "")), 10**9),
        -float(x[0]), str(x[1]),
    ))


def _schedule_risk_rows(
    rows: Sequence[Tuple[float, str, List[str], str]],
    *, candidates: Mapping[str, Mapping[str, Any]],
    attributed_unproved: Set[str],
    max_rows: int,
) -> List[Tuple[float, str, List[str], str]]:
    """Critical-first, benchmark-independent E0 audit schedule.

    Exact WP attribution is stronger evidence than a heuristic risk score.  All
    exact-attributed rows therefore precede every secondary audit.  Within the
    critical phase, ENSURES precede ASSIGNS because only ENSURES admit bounded
    failure-conditioned synthesis; no other clause kind is synthesized here.
    """
    critical_ensures: List[Tuple[float, str, List[str], str]] = []
    critical_assigns: List[Tuple[float, str, List[str], str]] = []
    critical_other: List[Tuple[float, str, List[str], str]] = []
    secondary: List[Tuple[float, str, List[str], str]] = []
    for row in rows:
        cid = str(row[1])
        if cid not in attributed_unproved:
            secondary.append(row); continue
        kind = str(candidates.get(cid, {}).get("clause_kind", "")).upper()
        if kind == "ENSURES": critical_ensures.append(row)
        elif kind == "ASSIGNS": critical_assigns.append(row)
        else: critical_other.append(row)
    scheduled: List[Tuple[float, str, List[str], str]] = []
    for phase in (critical_ensures, critical_assigns, critical_other, secondary):
        scheduled.extend(_cluster_risk_phase_by_function(phase, candidates=candidates))
    return scheduled[:max(0, int(max_rows))]


def run_precision_guard(
    *, source_path: str, source_text: str, stage_b: Mapping[str, Any], stage_c: Mapping[str, Any], stage_d: Mapping[str, Any],
    exact_baseline: StageDBaselineReplay, verifier: StageAVerifier, baseline_mode: str,
    enabled: bool = True, llm_enabled: bool = True, api_function: str = "api:gpt_request_wrapper",
    llm_timeout_seconds: int = 300, max_llm_calls: int = 2, max_llm_candidates_per_call: int = 4,
    max_audited_clauses: int = 16, max_wp_trials: int = 36, verifier_budget_seconds: float = 180.0,
    risk_threshold: float = 32.0, theory_pruning_enabled: bool = False, runtime_progress: bool = True,
    exact_d_report: Optional[Mapping[str, Any]] = None, max_certified_repairs_per_parent: int = 3,
    failure_repair_rounds_per_clause: int = 2, failure_repair_max_target_clauses: int = 8,
) -> Dict[str, Any]:
    started = time.monotonic()
    progress = (lambda msg: print(f"[StageE.12.14][PrecisionGuard] {msg}", flush=True)) if runtime_progress else (lambda msg: None)
    candidates = _candidate_map(stage_d)
    exact_ids = [str(x) for x in as_list(exact_baseline.manifest.get("effective_stage_d_candidate_ids")) if str(x) in candidates]
    if not enabled or not exact_ids:
        return {
            "policy_version": PRECISION_GUARD_POLICY_VERSION,
            "enabled": bool(enabled),
            "status": "DISABLED" if not enabled else "NO_STAGE_D_CLAUSES",
            "exact_stage_d_candidate_ids": sorted_unique(exact_ids),
            "retained_stage_d_candidate_ids": sorted_unique(exact_ids),
            "theory_pruned_stage_d_candidate_ids": [],
            "diagnostic_theory_redundant_stage_d_candidate_ids": [],
            "theory_pruning_enabled": bool(theory_pruning_enabled),
            "hard_changed_stage_d_candidate_ids": [],
            "removed_stage_d_candidate_ids": [],
            "replacement_candidate_ids": [],
            "replacement_candidates": [],
            "effective_stage_d": dict(stage_d),
            "guarded_baseline": exact_baseline,
            "summary": {"num_llm_calls": 0, "num_wp_trials": 0, "verifier_seconds": 0.0, "duration_seconds": time.monotonic()-started, "num_diagnostic_theory_redundant_clauses": 0, "num_theory_pruned_clauses": 0, "theory_pruning_enabled": bool(theory_pruning_enabled), "oracle_used": False, "stage_d_preview_c_used": False},
        }

    diagnostic_theory_pruned, theory_records = _theory_redundant_ids(candidates, exact_ids)
    # E12.1 uses shadow calibration by default.  Logical redundancy is useful
    # evidence for ranking/ablation, but physically deleting such clauses can
    # reduce oracle-style coverage without correcting a false semantic claim.
    # Therefore only an explicit ablation flag enables theory pruning.
    theory_pruned = list(diagnostic_theory_pruned) if theory_pruning_enabled else []
    retained: Set[str] = set(exact_ids) - set(theory_pruned)
    budget = _GuardBudget(max_trials=max(0, int(max_wp_trials)), max_seconds=max(1.0, float(verifier_budget_seconds)))
    llm_calls = 0
    audit_records: List[Dict[str, Any]] = []
    replacements: List[Dict[str, Any]] = []
    hard_changed: Set[str] = set()
    failure_repair_target_count = 0
    failure_conditioned_llm_calls = 0
    failure_conditioned_llm_candidates = 0
    direct_target_only_contexts = 0
    skipped_nonviable_repair_trials = 0
    timeout_only_repair_targets = 0
    timeout_only_shadowed_repairs = 0
    timeout_only_metric_replacements = 0
    timeout_equivalent_replacements = 0
    timeout_complete_partition_replacements = 0
    timeout_high_retention_replacements = 0
    timeout_replacement_retention_scores: List[float] = []
    timeout_low_retention_shadowed = 0

    exact_d_attribution = _attribute_unproved_selected_d(exact_d_report or {}, candidates, exact_ids)
    attributed_unproved = set(as_list(exact_d_attribution.get("attributed_unproved_stage_d_candidate_ids")))
    open_by_kind = {str(k): set(str(x) for x in as_list(v)) for k, v in as_mapping(exact_d_attribution.get("open_functions_by_clause_kind")).items()}
    exact_d_run_status = str(as_mapping(exact_d_report).get("run_status", "") or "").upper()
    exact_d_structural_failure = exact_d_run_status in {"PARSE_ERROR", "ANNOTATION_ERROR"}

    # Remove only clauses for which Frama-C itself supplies an explicit fatal
    # scope certificate.  This is deliberately narrower than generic parse-error
    # guessing and is applicable to any Stage-D clause kind, including loop
    # scaffolds. Stage E still does not synthesize replacement loop contracts.
    structural_invalid_ids, structural_diagnostic_records = _diagnostic_structural_invalid_ids(
        exact_d_report or {}, candidates, sorted(retained),
        exact_source_text=exact_baseline.source_text,
        exact_manifest=exact_baseline.manifest,
    )
    for bad_cid in sorted(structural_invalid_ids):
        retained.discard(bad_cid); hard_changed.add(bad_cid)
        c = candidates.get(bad_cid, {})
        audit_records.append({
            "parent_candidate_id": bad_cid,
            "target_function": str(c.get("target_function", "")),
            "parent_clause_kind": str(c.get("clause_kind", "")),
            "risk_score": 200.0,
            "risk_tier": "CRITICAL",
            "risk_reasons": [str(next((x.get("decision_basis") for x in structural_diagnostic_records if bad_cid in as_list(x.get("matched_candidate_ids"))), "FRAMA_C_FATAL_STRUCTURAL_DIAGNOSTIC"))],
            "parent_rendered_acsl": str(c.get("rendered_acsl", "")),
            "decision": "REMOVE_STRUCTURALLY_INVALID_STAGE_D_CLAUSE",
            "replacement_trials": [],
            "structural_certificate": next((x for x in structural_diagnostic_records if bad_cid in as_list(x.get("matched_candidate_ids"))), {}),
        })

    risk_rows: List[Tuple[float, str, List[str], str]] = []
    for cid in sorted(retained):
        score, reasons, tier = _risk(candidates[cid])
        clause_kind = str(candidates[cid].get("clause_kind", "")).upper()
        function = str(candidates[cid].get("target_function", ""))
        if cid in attributed_unproved:
            score = max(score, 125.0)
            reasons = sorted_unique(list(reasons) + ["EXACT_D_WP_UNPROVED_ATTRIBUTION"])
            tier = "CRITICAL"
        elif function and function in open_by_kind.get(clause_kind, set()):
            # Exact goal-to-clause matching can be ambiguous when Stage A omits
            # property text.  Audit same-function candidates instead of silently
            # missing a real failure; only a failed parent trial triggers LLM.
            score = max(score, 70.0)
            reasons = sorted_unique(list(reasons) + ["EXACT_D_FUNCTION_HAS_OPEN_CLAUSE_GOAL"])
            tier = "HIGH"
        elif exact_d_structural_failure and clause_kind == "ENSURES":
            # A module-level parser/annotation failure is not evidence against
            # every selected postcondition.  E12.7 promoted every ENSURES to a
            # costly isolation audit, which consumed E0 before the structural
            # culprit could be addressed.  E12.8 relies on the explicit
            # structural sanitizer above; remaining ENSURES keep only their
            # ordinary source/evidence risk score unless independently linked
            # to an open goal.
            pass
        if score >= float(risk_threshold) or cid in attributed_unproved:
            risk_rows.append((score, cid, reasons, tier))
    # E12.9 critical-first scheduling.  E12.8 selected exact-attributed rows
    # first, but then clustered *all* selected rows by function.  That allowed
    # secondary audits from the first function to run before an exact WP failure
    # in another function, starving actionable repairs under a finite E0 budget.
    # We now preserve two strict phases:
    #   A) exact-attributed failures (ENSURES first because they have an LLM
    #      repair lane, then ASSIGNS which can only use dormant-D frames), and
    #   B) ordinary high-risk audits.
    # Function clustering is applied only *inside* each phase, so it still reuses
    # parent-excluded contexts without crossing the proof-evidence boundary.
    risk_rows = _schedule_risk_rows(
        risk_rows, candidates=candidates, attributed_unproved=attributed_unproved,
        max_rows=max(0, int(max_audited_clauses)),
    )

    context_cache: Dict[Tuple[str, bool], Tuple[Optional[Any], Dict[str, Any]]] = {}

    def context_for(function: str, *, direct_target_only: bool = False) -> Tuple[Optional[Any], Dict[str, Any]]:
        """Return a parent-excluded proof context.

        Exact-attributed ENSURES use a lazy direct-target-only context whenever
        the exact-D report is certification-grade.  This avoids a redundant
        full-TU baseline run; the candidate can then be accepted only by its
        exact WP-valid target postcondition certificate.  All other clause kinds
        retain the normal audited D-local/intrinsic baseline cascade.
        """
        nonlocal direct_target_only_contexts
        cache_key = (function, bool(direct_target_only))
        if cache_key in context_cache:
            return context_cache[cache_key]
        ctx_candidates, scope = _minimal_context_candidates(
            stage_d=stage_d, candidates=candidates, baseline_ids=sorted(retained), function=function,
        )
        context_text, manifest = materialize_proof_witness(source_text, interface_candidates=ctx_candidates, loop_invariants=[], assertions=[])
        attempts: List[Dict[str, Any]] = []

        if direct_target_only and exact_d_report and stage_a_report_usable(exact_d_report) and stage_a_soundness_clear(exact_d_report) and stage_a_certification_eligible(exact_d_report):
            scoped = verifier.with_wp_function_scope(scope)
            session = _DirectTargetOnlySession(
                verifier=scoped, report=exact_d_report, root_source=source_text, context_candidates=ctx_candidates,
            )
            direct_target_only_contexts += 1
            attempts.append({
                "lane": "D_LOCAL_PARENT_EXCLUDED_DIRECT_TARGET_ONLY",
                "scope": scope, "usable": True, "execution": dict(session.execution),
                "materialization": manifest, "baseline_wp_seconds": 0.0,
            })
            info = {
                "selected_lane": "D_LOCAL_PARENT_EXCLUDED_DIRECT_TARGET_ONLY",
                "scope": scope, "attempts": attempts, "materialization": manifest,
                "candidate_materialization_mode": "ORIGINAL_SOURCE_SINGLE_PASS",
                "baseline_verification_skipped": True,
                "acceptance_rule": "DIRECT_TARGET_POSTCONDITION_WP_VALID_ONLY",
            }
            context_cache[cache_key] = (session, info)
            return context_cache[cache_key]

        # Lane 1: audited D-local context.
        try:
            scoped = verifier.with_wp_function_scope(scope)
            session = MaterializedBaselineSession(
                verifier=scoped, source_text=context_text, baseline_mode=baseline_mode,
                label=f"precision_guard_d_local_{function}", timeout_override=budget.remaining_seconds(),
            )
            budget.charge(float(as_mapping(session.execution).get("duration_seconds", 0.0) or 0.0))
            ok = bool(stage_a_report_usable(session.report) and stage_a_soundness_clear(session.report))
            attempts.append({"lane": "D_LOCAL_PARENT_EXCLUDED", "scope": scope, "usable": ok, "execution": dict(session.execution), "focus_mode": str(session.execution.get("focus_mode", "")), "materialization": manifest})
            if ok:
                session._stage_e_root_source_text = source_text
                session._stage_e_context_candidates = [dict(x) for x in ctx_candidates]
                info = {"selected_lane": "D_LOCAL_PARENT_EXCLUDED", "scope": scope, "attempts": attempts, "materialization": manifest, "candidate_materialization_mode": "ORIGINAL_SOURCE_SINGLE_PASS"}
                context_cache[cache_key] = (session, info)
                return context_cache[cache_key]
        except Exception as exc:
            attempts.append({"lane": "D_LOCAL_PARENT_EXCLUDED", "scope": scope, "usable": False, "error": f"{type(exc).__name__}: {exc}", "materialization": manifest})

        # Lane 2: intrinsic implementation.
        intrinsic_scope = [function] if function else []
        try:
            scoped = verifier.with_wp_function_scope(intrinsic_scope)
            session = MaterializedBaselineSession(
                verifier=scoped, source_text=source_text, baseline_mode=baseline_mode,
                label=f"precision_guard_intrinsic_{function}", timeout_override=budget.remaining_seconds(),
            )
            budget.charge(float(as_mapping(session.execution).get("duration_seconds", 0.0) or 0.0))
            ok = bool(stage_a_report_usable(session.report) and stage_a_soundness_clear(session.report))
            attempts.append({"lane": "INTRINSIC_PARENT_EXCLUDED", "scope": intrinsic_scope, "usable": ok, "execution": dict(session.execution), "focus_mode": str(session.execution.get("focus_mode", ""))})
            if ok:
                session._stage_e_root_source_text = source_text
                session._stage_e_context_candidates = []
                info = {"selected_lane": "INTRINSIC_PARENT_EXCLUDED", "scope": intrinsic_scope, "attempts": attempts, "candidate_materialization_mode": "ORIGINAL_SOURCE_SINGLE_PASS"}
                context_cache[cache_key] = (session, info)
                return context_cache[cache_key]
        except Exception as exc:
            attempts.append({"lane": "INTRINSIC_PARENT_EXCLUDED", "scope": intrinsic_scope, "usable": False, "error": f"{type(exc).__name__}: {exc}"})

        context_cache[cache_key] = (None, {"selected_lane": "NONE", "scope": scope, "attempts": attempts, "error": "NO_PARENT_EXCLUDED_PROOF_BASELINE_AFTER_CAPABILITY_SAFE_FALLBACK"})
        return context_cache[cache_key]

    for score, cid, reasons, tier in risk_rows:
        parent = candidates[cid]
        function = str(parent.get("target_function", ""))
        if cid not in retained:
            continue
        if not budget.can_try():
            audit_records.append({
                "parent_candidate_id": cid, "target_function": function,
                "parent_clause_kind": str(parent.get("clause_kind", "")),
                "risk_score": score, "risk_tier": tier, "risk_reasons": reasons,
                "parent_rendered_acsl": str(parent.get("rendered_acsl", "")),
                "context": {}, "decision": "KEEP_UNAUDITED_PRECISION_GUARD_BUDGET_EXHAUSTED",
                "replacement_trials": [],
            })
            continue
        kind = str(parent.get("clause_kind", "")).upper()
        use_direct_target_context = bool(cid in attributed_unproved and kind == "ENSURES")
        session, ctx_info = context_for(function, direct_target_only=use_direct_target_context)
        record: Dict[str, Any] = {
            "parent_candidate_id": cid, "target_function": function,
            "parent_clause_kind": str(parent.get("clause_kind", "")),
            "risk_score": score, "risk_tier": tier, "risk_reasons": reasons,
            "parent_rendered_acsl": str(parent.get("rendered_acsl", "")),
            "context": ctx_info, "decision": "KEEP_UNAUDITED_CONTEXT_UNAVAILABLE" if session is None else "PENDING",
            "exact_d_wp_unproved_attributed": cid in attributed_unproved,
            "replacement_trials": [],
        }
        if session is None or not budget.can_try():
            audit_records.append(record); continue

        progress(f"auditing selected-D candidate={cid} function={function} risk={score:.1f}")
        # Exact Stage-D goal attribution is already proof-failure evidence.  E12.7
        # spent another full Stage-A run merely to rediscover the same timeout,
        # often consuming half of E0 before a repair candidate was tried.
        if cid in attributed_unproved and kind == "ENSURES":
            parent_trial = {
                "candidate_id": cid,
                "status": "EVIDENCE_BACKED_EXACT_D_UNPROVED",
                "accepted": False,
                "reason": "Exact-D Stage-A goal attribution already records this selected ENSURES as unproved; redundant parent re-proof skipped.",
                "proof_impact": {},
                "evidence_backed_parent_rerun_skipped": True,
            }
        else:
            parent_trial = _verify_candidate(
                source_text=source_text, candidate=parent, session=session, stage_b=stage_b,
                budget=budget, label=f"precision_parent_{cid}",
            )
        record["parent_trial"] = parent_trial

        if kind == "ASSIGNS":
            # Frame precision is a Stage-D selection-quality issue.  Stage E0 may
            # only choose among dormant Stage-D frame alternatives; it never asks
            # the LLM to synthesize a new frame.
            dormant = _dormant_frame_alternatives(candidates, parent=parent, exact_ids=set(exact_ids))
            if parent_trial.get("accepted"):
                dormant = [c for c in dormant if _strictly_narrower_frame(c, parent)]
            record["dormant_frame_candidate_ids"] = [str(c.get("candidate_id", "")) for c in dormant]
            frame_certified: List[Tuple[Dict[str, Any], Dict[str, Any], str]] = []
            for raw in dormant:
                if not budget.can_try(): break
                c = dict(raw)
                ok, _ = candidate_type_safety(c, stage_d)
                if not ok: continue
                trial = _verify_candidate(
                    source_text=source_text, candidate=c, session=session, stage_b=stage_b,
                    budget=budget, label=f"precision_frame_{c.get('candidate_id','')}",
                )
                record["replacement_trials"].append(trial)
                if trial.get("accepted"):
                    frame_certified.append((c, trial, "DORMANT_STAGE_D_FRAME"))
            if frame_certified:
                # Prefer the smallest certified explicit write set.  Ties are
                # stable and source-independent.
                frame_certified.sort(key=lambda item: (len(_assigns_targets(item[0])), str(item[0].get("candidate_id", ""))))
                chosen, _, chosen_kind = frame_certified[0]
                chosen = dict(chosen)
                chosen["certification_state"] = "WP_CERTIFIED_BY_STAGE_E_PRECISION_GUARD"
                chosen["generation_channels"] = sorted_unique(list(as_list(chosen.get("generation_channels"))) + ["PRECISION_GUARD_REPLACEMENT"])
                chosen["precision_guard"] = {
                    "policy_version": PRECISION_GUARD_POLICY_VERSION,
                    "relation_to_parent": "DORMANT_STAGE_D_FRAME_REPLACEMENT",
                    "parent_candidate_id": cid,
                    "wp_certified": True,
                }
                retained.discard(cid); hard_changed.add(cid); replacements.append(chosen)
                record["decision"] = "REPLACE_WITH_CERTIFIED_DORMANT_STAGE_D_FRAME"
                record["selected_replacement_candidate_id"] = str(chosen.get("candidate_id", ""))
                record["selected_replacement_kind"] = chosen_kind
            elif str(parent_trial.get("status", "")) == CertificationStatus.INVALID.value or bool(as_list(as_mapping(parent_trial.get("proof_impact")).get("explicit_invalid_new_goals"))):
                retained.discard(cid); hard_changed.add(cid)
                record["decision"] = "REMOVE_EXPLICITLY_INVALID_PARENT"
            else:
                record["decision"] = "KEEP_PARENT_WP_CERTIFIED_NO_NARROWER_FRAME" if parent_trial.get("accepted") else "KEEP_PARENT_UNCERTIFIED_NO_SAFE_REPLACEMENT"
            audit_records.append(record)
            continue

        if parent_trial.get("accepted"):
            record["decision"] = "KEEP_PARENT_WP_CERTIFIED"
            audit_records.append(record); continue

        explicit_invalid = str(parent_trial.get("status", "")) == CertificationStatus.INVALID.value or bool(
            as_mapping(parent_trial.get("proof_impact")).get("explicit_invalid_new_goals")
        )

        # E12.5: a genuinely unproved selected-D ENSURES is a targeted repair
        # problem.  LLM repair is attempted *before* deterministic weakening so
        # a trivial provable consequence cannot suppress source-semantic repair.
        # The prompt is conditioned on exact-D failure attribution plus verifier
        # feedback from the parent and earlier repair rounds.
        certified: List[Tuple[Dict[str, Any], Dict[str, Any], str]] = []
        failure_records = _failure_records_for_parent(exact_d_attribution, cid)
        if not failure_records:
            failure_records = [{
                "goal_id": "",
                "function": function,
                "kind": "ENSURES",
                "verdict": str(parent_trial.get("status", "")),
                "property_text": str(parent.get("rendered_acsl", "")),
            }]
        record["proof_failure_packet"] = failure_records
        record["failure_repair_targeted"] = False
        record["llm_calls"] = []

        parent_run_status = str(parent_trial.get("candidate_report_run_status", "")).upper()
        # A module-level structural failure is not proof that an arbitrary ENSURES
        # is wrong.  Repair such a clause only when its isolated replay itself is
        # structurally invalid/explicitly invalid.  Exact WP-attributed failures
        # remain immediate repair targets.
        structural_repair_evidence = bool(
            cid in attributed_unproved
            or not exact_d_structural_failure
            or parent_run_status in {"PARSE_ERROR", "ANNOTATION_ERROR"}
            or explicit_invalid
            or "EXACT_D_FUNCTION_HAS_OPEN_CLAUSE_GOAL" in reasons
        )
        may_target_failure = bool(
            structural_repair_evidence
            and llm_enabled
            and failure_repair_target_count < max(0, int(failure_repair_max_target_clauses))
            and llm_calls < max(0, int(max_llm_calls))
            and budget.can_try()
        )
        if may_target_failure:
            failure_repair_target_count += 1
            record["failure_repair_targeted"] = True
            siblings = [candidates[x] for x in _same_function_ensures(candidates, sorted(retained), function) if x != cid]
            round_feedback: List[Mapping[str, Any]] = [parent_trial]
            for repair_round in range(1, max(1, int(failure_repair_rounds_per_clause)) + 1):
                if llm_calls >= max(0, int(max_llm_calls)) or not budget.can_try():
                    break
                llm_candidates, call = _llm_replacements(
                    source_path=source_path, source_text=source_text, stage_b=stage_b, stage_c=stage_c,
                    stage_d=stage_d, parent=parent, sibling_clauses=siblings,
                    failure_records=failure_records, verifier_feedback=_proof_feedback(round_feedback),
                    round_index=repair_round, api_function=api_function, timeout_seconds=llm_timeout_seconds,
                    max_candidates=max_llm_candidates_per_call, project_root=str(Path(__file__).resolve().parent),
                    progress=progress,
                )
                llm_calls += 1
                failure_conditioned_llm_calls += 1
                failure_conditioned_llm_candidates += len(llm_candidates)
                record["llm_calls"].append({
                    **{k: v for k, v in call.items() if k != "content"},
                    "repair_round": repair_round,
                    "candidate_ids": [str(x.get("candidate_id", "")) for x in llm_candidates],
                })
                round_trials: List[Dict[str, Any]] = []
                remaining_repair_rows = sum(
                    1 for _score2, cid2, _reasons2, _tier2 in risk_rows
                    if cid2 in retained and cid2 != cid and str(candidates.get(cid2, {}).get("clause_kind", "")).upper() == "ENSURES"
                )
                # Breadth first under unscoped Stage A: try one representative
                # hypothesis per failed clause before spending budget on variants
                # of the first clause.  If this is the last target, allow two.
                partition_pair_candidates: List[Dict[str, Any]] = []
                for _i in range(len(llm_candidates)):
                    for _j in range(_i + 1, len(llm_candidates)):
                        _complete, _partition_reason = complete_conditional_partition_replacement(
                            parent, [llm_candidates[_i], llm_candidates[_j]]
                        )
                        if _complete:
                            partition_pair_candidates = [llm_candidates[_i], llm_candidates[_j]]
                            break
                    if partition_pair_candidates:
                        break
                # A complete two-arm partition must be certified as a set;
                # otherwise its first arm would be a strict weakening.  Try the
                # actual matching pair rather than assuming it occupies positions
                # 0 and 1 in the model response.
                if partition_pair_candidates:
                    trial_candidates = partition_pair_candidates
                else:
                    ref_seconds = _e128_reference_seconds(session.report)
                    min_window = max(26.0, 1.50 * ref_seconds + 4.0)
                    # With extra budget, search one additional hypothesis for the
                    # current exact failure while still reserving one viable pass
                    # for every later repair target.
                    can_fund_second = budget.remaining_seconds() >= min_window * (remaining_repair_rows + 2)
                    trial_cap = 2 if (remaining_repair_rows <= 0 or can_fund_second) else 1
                    trial_candidates = llm_candidates[:trial_cap]
                for c in trial_candidates:
                    if not budget.can_try():
                        break
                    fair_timeout = _budget_fair_candidate_timeout(
                        budget, session, remaining_targets=max(1, remaining_repair_rows + 1)
                    )
                    if fair_timeout <= 0.0:
                        skipped_nonviable_repair_trials += 1
                        trial = {
                            "candidate_id": str(c.get("candidate_id", "")),
                            "candidate_rendered_acsl": str(c.get("rendered_acsl", "")),
                            "status": "SKIPPED_NONVIABLE_WP_WINDOW",
                            "accepted": False,
                            "reason": "Remaining Precision Guard budget is below the baseline-calibrated minimum viable Stage-A proof window.",
                            "viability_gate": {
                                "remaining_seconds": budget.remaining_seconds(),
                                "reference_seconds": _e128_reference_seconds(session.report),
                            },
                        }
                        record["replacement_trials"].append(trial)
                        round_trials.append(trial)
                        break
                    trial = _verify_candidate(
                        source_text=source_text, candidate=c, session=session, stage_b=stage_b,
                        budget=budget, label=f"failure_repair_r{repair_round}_{c['candidate_id']}",
                        timeout_cap=fair_timeout,
                    )
                    record["replacement_trials"].append(trial)
                    round_trials.append(trial)
                    if trial.get("accepted"):
                        certified.append((c, trial, "LLM_FAILURE_REPAIR"))
                round_feedback.extend(round_trials)
                # An exact/equivalent/path-partitioned certified repair is a
                # sufficient reason to stop.  If round 1 produced only a minimal
                # weakening, allow round 2 to seek higher semantic fidelity.
                strong = [item for item in certified if str(as_mapping(item[0].get("precision_guard")).get("repair_mode", "")).upper() in {
                    "SOURCE_EXACT_CORRECTION", "SEMANTIC_EQUIVALENT_REFORMULATION", "PATH_PARTITIONED_CORRECTION"
                }]
                if strong:
                    certified = strong + [item for item in certified if item not in strong]
                    break
                # True breadth-first scheduling: when other selected-D ENSURES
                # still need repair, do not spend a second LLM round on the
                # current parent.  E12.7 could exhaust the whole guard budget
                # on variants of the first failed clause under unscoped Stage A.
                if remaining_repair_rows > 0:
                    ref_seconds = _e128_reference_seconds(session.report)
                    min_window = max(26.0, 1.50 * ref_seconds + 4.0)
                    # Continue a deeper repair round only if doing so cannot
                    # starve the remaining distinct targets of a first viable WP.
                    if budget.remaining_seconds() < min_window * (remaining_repair_rows + 2):
                        break

        # Deterministic logical consequences are fallback repair shapes.  Preserve
        # breadth across distinct failed clauses: while later ENSURES remain, a
        # failed parent gets at most its first proof-conditioned LLM hypothesis in
        # this pass.  Deterministic weakening is useful only after repair breadth
        # is no longer competing for the same bounded verifier budget.
        remaining_repair_rows_after = sum(
            1 for _score2, cid2, _reasons2, _tier2 in risk_rows
            if cid2 in retained and cid2 != cid
            and str(candidates.get(cid2, {}).get("clause_kind", "")).upper() == "ENSURES"
        )
        if not certified and remaining_repair_rows_after <= 0:
            deterministic: List[Dict[str, Any]] = []
            for c in expand_candidate_consequences(parent, max_variants=8):
                c = dict(c)
                c["candidate_id"] = _sid("e1211pgdet", cid, c.get("rendered_acsl", ""))
                c["generation_strategy"] = "PRECISION_GUARD_ENTAILED_CONSEQUENCE_FALLBACK"
                c["parent_candidate_id"] = cid
                c["precision_guard"] = {
                    "policy_version": PRECISION_GUARD_POLICY_VERSION,
                    "relation_to_parent": "PARENT_IMPLIES_CHILD",
                    "source": "DETERMINISTIC_LOGICAL_CONSEQUENCE_FALLBACK",
                }
                ok, _why = candidate_type_safety(c, stage_d)
                if ok:
                    deterministic.append(c)
            for c in deterministic:
                if not budget.can_try():
                    break
                trial = _verify_candidate(
                    source_text=source_text, candidate=c, session=session, stage_b=stage_b,
                    budget=budget, label=f"precision_det_{c['candidate_id']}",
                )
                record["replacement_trials"].append(trial)
                if trial.get("accepted"):
                    certified.append((c, trial, "DETERMINISTIC_CONSEQUENCE"))

        proof_hardness_only = _failure_is_proof_hardness_only(failure_records, parent_trial)
        record["parent_failure_classification"] = "PROOF_HARDNESS_ONLY" if proof_hardness_only else ("EXPLICIT_INVALID" if explicit_invalid else "OPEN_FAILURE")
        if proof_hardness_only:
            timeout_only_repair_targets += 1
            safe_timeout, shadow_timeout, timeout_rule = _timeout_safe_certified_set(parent, certified)
            record["timeout_repair_semantic_guard"] = {
                "policy": "RISK_ADAPTIVE_SEMANTIC_RETENTION_V2",
                "decision_basis": timeout_rule,
                "num_certified_candidates_before_guard": len(certified),
                "num_metric_safe_candidates": len(safe_timeout),
                "shadow_certified_repairs": shadow_timeout,
            }
            timeout_only_shadowed_repairs += len(shadow_timeout)
            timeout_low_retention_shadowed += sum(1 for x in shadow_timeout if str(x.get("shadow_reason", "")).startswith("LOW_RETENTION"))
            certified = safe_timeout
            if certified:
                timeout_only_metric_replacements += len(certified)
                for _cand, _trial, _kind in certified:
                    prof = semantic_retention_profile(parent, _cand)
                    timeout_replacement_retention_scores.append(float(prof.get("score", 0.0) or 0.0))
                if timeout_rule == "SEMANTIC_EQUIVALENCE_ONLY":
                    timeout_equivalent_replacements += len(certified)
                elif timeout_rule == "COMPLETE_EXACT_CONDITIONAL_PARTITION":
                    timeout_complete_partition_replacements += len(certified)
                elif timeout_rule == "RISK_ADAPTIVE_HIGH_RETENTION_WEAKENING":
                    timeout_high_retention_replacements += len(certified)

        if certified:
            chosen_set = _select_certified_component_set(certified, max_repairs=max_certified_repairs_per_parent)
            materialized: List[Dict[str, Any]] = []
            kinds: List[str] = []
            for chosen_raw, _chosen_trial, chosen_kind in chosen_set:
                chosen = dict(chosen_raw)
                chosen["certification_state"] = "WP_CERTIFIED_BY_STAGE_E_PRECISION_GUARD"
                chosen["precision_guard"] = dict(as_mapping(chosen.get("precision_guard")))
                chosen["precision_guard"]["wp_certified"] = True
                chosen["precision_guard"]["parent_candidate_id"] = cid
                chosen["generation_channels"] = sorted_unique(list(as_list(chosen.get("generation_channels"))) + ["PRECISION_GUARD_REPLACEMENT"])
                materialized.append(chosen)
                kinds.append(chosen_kind)
            retained.discard(cid); hard_changed.add(cid); replacements.extend(materialized)
            record["decision"] = (
                "REPLACE_WITH_FAILURE_CONDITIONED_LLM_REPAIR_SET"
                if any(k == "LLM_FAILURE_REPAIR" for k in kinds)
                else ("REPLACE_WITH_CERTIFIED_COMPONENT_SET" if len(materialized) > 1 else "REPLACE_WITH_CERTIFIED_CONSEQUENCE")
            )
            record["selected_replacement_candidate_ids"] = [str(x.get("candidate_id", "")) for x in materialized]
            if len(materialized) == 1:
                record["selected_replacement_candidate_id"] = str(materialized[0].get("candidate_id", ""))
                record["selected_replacement_kind"] = kinds[0] if kinds else ""
            record["selected_replacement_kinds"] = kinds
            record["num_selected_repair_components"] = len(materialized)
        elif explicit_invalid:
            retained.discard(cid); hard_changed.add(cid)
            record["decision"] = "REMOVE_EXPLICITLY_INVALID_PARENT"
        else:
            # Unknown/open/timeout remains uncertainty. Do not optimize precision
            # by treating prover incompleteness as semantic falsity.
            record["decision"] = "KEEP_PARENT_UNCERTIFIED_NO_SAFE_REPLACEMENT"
        audit_records.append(record)

    replacement_map = {str(c.get("candidate_id", "")): c for c in replacements if str(c.get("candidate_id", ""))}
    all_candidates: Dict[str, Mapping[str, Any]] = dict(candidates); all_candidates.update(replacement_map)
    guarded = materialize_refined_portfolio(
        source_text=source_text, baseline=exact_baseline,
        retained_baseline_ids=sorted(retained), accepted_addition_ids=sorted(replacement_map),
        candidates=all_candidates,
    )

    selected_group_ids, synthetic_groups = _guard_manifest_groups(
        stage_d=stage_d, exact_manifest=exact_baseline.manifest, retained_d_ids=retained,
        theory_pruned_ids=set(theory_pruned), hard_changed_ids=hard_changed,
        replacement_candidates=replacements,
    )
    guarded_manifest = dict(guarded.manifest)
    effective_ids = sorted_unique(list(retained) + list(replacement_map))
    guarded_manifest.update({
        "mode": "STAGE_E_PRECISION_GUARDED_D_BASELINE",
        "exact_stage_d_candidate_ids": sorted_unique(exact_ids),
        "effective_stage_d_candidate_ids": effective_ids,
        "semantic_coverage_candidate_ids": sorted_unique(effective_ids + list(theory_pruned)),
        "retained_stage_d_candidate_ids": sorted_unique(retained),
        "precision_guard_removed_stage_d_candidate_ids": sorted_unique(set(exact_ids)-retained),
        "precision_guard_theory_pruned_stage_d_candidate_ids": sorted_unique(theory_pruned),
        "precision_guard_hard_changed_stage_d_candidate_ids": sorted_unique(hard_changed),
        "precision_guard_replacement_candidate_ids": sorted_unique(replacement_map),
        "selected_group_ids": selected_group_ids,
        "precision_guard_policy_version": PRECISION_GUARD_POLICY_VERSION,
        "stage_d_baseline_preserved_as_separate_ablation_artifact": True,
    })
    guarded = StageDBaselineReplay(guarded.source_text, guarded_manifest)

    effective_stage_d: MutableMapping[str, Any] = copy.deepcopy(dict(stage_d))
    effective_candidate_map: Dict[str, Dict[str, Any]] = {}
    for item in list(as_list(effective_stage_d.get("candidates"))) + [dict(c) for c in replacements]:
        if not isinstance(item, Mapping):
            continue
        key = str(item.get("candidate_id", ""))
        if key:
            effective_candidate_map[key] = dict(item)
    effective_stage_d["candidates"] = list(effective_candidate_map.values())
    effective_stage_d["candidate_groups"] = list(as_list(effective_stage_d.get("candidate_groups"))) + synthetic_groups

    total = time.monotonic() - started
    removed = sorted_unique(set(exact_ids)-retained)
    all_replacement_trials = [
        t for r in audit_records for t in as_list(r.get("replacement_trials"))
        if isinstance(t, Mapping)
    ]
    num_annotation_error_trials = sum(
        1 for t in all_replacement_trials
        if str(t.get("candidate_report_run_status", "")).upper() == "ANNOTATION_ERROR"
    )
    num_direct_property_certificates = sum(
        1 for t in all_replacement_trials
        if bool(as_mapping(t.get("direct_target_property_certificate")).get("certified"))
    )
    num_coordinate_stable_trials = sum(
        1 for t in all_replacement_trials
        if str(as_mapping(t.get("materialization")).get("coordinate_policy", "")) == "ORIGINAL_SOURCE_SINGLE_PASS"
    )
    all_llm_call_records = [
        as_mapping(c) for r in audit_records for c in as_list(r.get("llm_calls"))
        if isinstance(c, Mapping)
    ]
    num_llm_transport_failures = sum(1 for c in all_llm_call_records if not bool(c.get("ok")))
    num_llm_nonempty_responses = sum(1 for c in all_llm_call_records if bool(c.get("response_nonempty")))
    num_llm_empty_responses = sum(1 for c in all_llm_call_records if bool(c.get("ok")) and not bool(c.get("response_nonempty")))
    num_llm_parse_failures = sum(1 for c in all_llm_call_records if str(c.get("parse_status", "")) == "ERROR")
    num_llm_parse_recoveries = sum(1 for c in all_llm_call_records if str(c.get("parse_status", "")) == "RECOVERED_PLAIN_ENSURES")
    num_llm_normal_data_responses = sum(1 for c in all_llm_call_records if bool(c.get("normal_data_returned")))
    return {
        "policy_version": PRECISION_GUARD_POLICY_VERSION,
        "enabled": True,
        "status": "COMPLETED",
        "exact_stage_d_candidate_ids": sorted_unique(exact_ids),
        "retained_stage_d_candidate_ids": sorted_unique(retained),
        "theory_pruned_stage_d_candidate_ids": sorted_unique(theory_pruned),
        "diagnostic_theory_redundant_stage_d_candidate_ids": sorted_unique(diagnostic_theory_pruned),
        "theory_pruning_enabled": bool(theory_pruning_enabled),
        "hard_changed_stage_d_candidate_ids": sorted_unique(hard_changed),
        "removed_stage_d_candidate_ids": removed,
        "replacement_candidate_ids": sorted_unique(replacement_map),
        "replacement_candidates": [dict(c) for c in replacements],
        "theory_pruning_records": theory_records,
        "exact_d_open_goal_attribution": exact_d_attribution,
        "audit_records": audit_records,
        "guarded_baseline": guarded,
        "effective_stage_d": dict(effective_stage_d),
        "summary": {
            "num_exact_stage_d_clauses": len(exact_ids),
            "num_theory_pruned_clauses": len(theory_pruned),
            "num_diagnostic_theory_redundant_clauses": len(diagnostic_theory_pruned),
            "theory_pruning_enabled": bool(theory_pruning_enabled),
            "num_risk_audited_clauses": len(audit_records),
            "num_hard_changed_clauses": len(hard_changed),
            "num_removed_stage_d_clauses": len(removed),
            "num_replacement_clauses": len(replacement_map),
            "exact_d_run_status": exact_d_run_status,
            "exact_d_structural_failure_isolation_enabled": bool(exact_d_structural_failure),
            "num_exact_d_open_goals": int(exact_d_attribution.get("num_exact_d_open_goals", 0) or 0),
            "num_attributed_unproved_stage_d_clauses": int(exact_d_attribution.get("num_attributed_unproved_stage_d_clauses", 0) or 0),
            "num_unattributed_exact_d_open_goals": int(exact_d_attribution.get("num_unattributed_exact_d_open_goals", 0) or 0),
            "attributed_unproved_stage_d_candidate_ids": list(as_list(exact_d_attribution.get("attributed_unproved_stage_d_candidate_ids"))),
            "num_certified_component_repairs": sum(int(r.get("num_selected_repair_components", 0) or 0) for r in audit_records),
            "num_multi_clause_repairs": sum(1 for r in audit_records if int(r.get("num_selected_repair_components", 0) or 0) > 1),
            "num_llm_calls": llm_calls,
            "num_llm_transport_failures": num_llm_transport_failures,
            "num_llm_nonempty_responses": num_llm_nonempty_responses,
            "num_llm_empty_responses": num_llm_empty_responses,
            "num_llm_parse_failures": num_llm_parse_failures,
            "num_llm_parse_recoveries": num_llm_parse_recoveries,
            "num_llm_normal_data_responses": num_llm_normal_data_responses,
            "llm_console_observability_enabled": bool(runtime_progress),
            "num_failure_repair_target_clauses": failure_repair_target_count,
            "num_failure_conditioned_llm_calls": failure_conditioned_llm_calls,
            "num_failure_conditioned_llm_candidates": failure_conditioned_llm_candidates,
            "num_targeted_failure_repairs_succeeded": sum(1 for r in audit_records if r.get("failure_repair_targeted") and str(r.get("decision", "")).startswith("REPLACE_WITH_")),
            "num_targeted_failure_repairs_unresolved": sum(1 for r in audit_records if r.get("failure_repair_targeted") and not str(r.get("decision", "")).startswith("REPLACE_WITH_")),
            "candidate_materialization_policy": "ORIGINAL_SOURCE_SINGLE_PASS",
            "num_coordinate_stable_repair_trials": num_coordinate_stable_trials,
            "num_repair_candidate_annotation_errors": num_annotation_error_trials,
            "num_direct_target_property_certificates": num_direct_property_certificates,
            "num_direct_target_only_contexts": direct_target_only_contexts,
            "num_skipped_nonviable_repair_trials": skipped_nonviable_repair_trials,
            "num_timeout_only_repair_targets": timeout_only_repair_targets,
            "num_timeout_only_shadowed_repairs": timeout_only_shadowed_repairs,
            "num_timeout_only_metric_replacements": timeout_only_metric_replacements,
            "num_timeout_equivalent_replacements": timeout_equivalent_replacements,
            "num_timeout_complete_partition_replacements": timeout_complete_partition_replacements,
            "timeout_replacement_policy": "RISK_ADAPTIVE_SEMANTIC_RETENTION_V2",
            "timeout_repair_min_semantic_retention": float(DEFAULT_TIMEOUT_REPAIR_MIN_SEMANTIC_RETENTION),
            "num_timeout_high_retention_replacements": timeout_high_retention_replacements,
            "num_timeout_low_retention_shadowed": timeout_low_retention_shadowed,
            "avg_timeout_replacement_retention_score": (sum(timeout_replacement_retention_scores) / len(timeout_replacement_retention_scores)) if timeout_replacement_retention_scores else 0.0,
            "num_evidence_backed_parent_reruns_skipped": sum(1 for r in audit_records if bool(as_mapping(r.get("parent_trial")).get("evidence_backed_parent_rerun_skipped"))),
            "num_structurally_invalid_stage_d_clauses_removed": len(structural_invalid_ids),
            "structural_diagnostic_records": structural_diagnostic_records,
            "repair_trial_scheduling": "CRITICAL_FIRST_PHASED_VIABILITY_GATED_DIRECT_TARGET_SEMANTIC_CONSERVATION",
            "num_wp_trials": budget.trials,
            "verifier_seconds": budget.verifier_seconds,
            "duration_seconds": total,
            "oracle_used": False,
            "stage_d_preview_c_used": False,
        },
    }

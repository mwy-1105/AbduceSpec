"""Boundary-residual candidate recovery for AbduceSpec StageE.12.14.

Actionable Stage-E units are tied to boundary-observable residual semantic atoms
or explicitly universalizable residual proof demands. Broad loop/frame completion
remains Stage-D-owned. Each source-grounded ENSURES may additionally yield a small
portfolio of mechanically entailed proof-shape consequences; WP, not static rank,
decides which novel relation can enter the Stage-E delta.
"""
from __future__ import annotations

from collections import defaultdict
import hashlib
import re
from typing import Any, Dict, List, Mapping, Sequence, Set, Tuple

from stage_e_build import (
    CANDIDATE_RECOVERY_POLICY_VERSION, DOMINANCE_POLICY_VERSION,
    PRIORITY_STAGE_C_RESIDUAL, PRIORITY_STAGE_D_RESIDUAL_GROUP,
    PRIORITY_SOURCE_RESIDUAL, DEFAULT_MAX_ALTERNATIVES_PER_ATOM,
    DEFAULT_SEMANTIC_DEPTH_EXPANSION_ENABLED, DEFAULT_MAX_SEMANTIC_DEPTH_UNITS,
    DEFAULT_MAX_SEMANTIC_DEPTH_UNITS_PER_FUNCTION,
)
from stage_e_source_recovery import build_semantic_gap_candidates, candidate_type_safety
from stage_e_semantic_gap import candidate_covers_semantic_atom
from stage_e_reformulation import expand_candidate_consequences
from stage_e_semantic_equivalence import baseline_dominates_candidate, baseline_theory_dominates_candidate, semantic_key
from stage_e_utils import as_list, as_mapping, sorted_unique

COMPONENT_REVISION = "StageE.12.14"


def _sid(prefix: str, *parts: Any) -> str:
    blob="\x1f".join(str(x) for x in parts)
    return f"{prefix}:{hashlib.sha256(blob.encode('utf-8',errors='replace')).hexdigest()[:20]}"


def _compact(x: Any) -> str: return re.sub(r"\s+", "", str(x or ""))

def _norm_kind(x: Any) -> str:
    v=str(x or "").strip().upper().replace(" ","_")
    return {"POSTCONDITION":"ENSURES","PRECONDITION":"REQUIRES","INVARIANT":"LOOP_INVARIANT","VARIANT":"LOOP_VARIANT","LOOPASSIGNS":"LOOP_ASSIGNS"}.get(v,v)


def _candidate_map(stage_d: Mapping[str, Any]) -> Dict[str, Mapping[str, Any]]:
    return {str(c.get("candidate_id","")):c for c in as_list(stage_d.get("candidates")) if isinstance(c,Mapping) and str(c.get("candidate_id",""))}


def _group_map(stage_d: Mapping[str, Any]) -> Dict[str, Mapping[str, Any]]:
    return {str(g.get("candidate_group_id","")):g for g in as_list(stage_d.get("candidate_groups")) if isinstance(g,Mapping) and str(g.get("candidate_group_id",""))}


def _is_llm(c: Mapping[str, Any]) -> bool:
    blob=" ".join([str(c.get("generation_strategy",""))," ".join(str(x) for x in as_list(c.get("generation_channels"))),str(c.get("origin",""))]).upper()
    return "LLM" in blob


def _safe(c: Mapping[str, Any], *, stage_d: Mapping[str, Any], allow_requires: bool, include_llm: bool) -> Tuple[bool,str]:
    if str(c.get("status","STATICALLY_ADMISSIBLE")) not in {"STATICALLY_ADMISSIBLE",""}: return False,"NOT_STATICALLY_ADMISSIBLE"
    kind=_norm_kind(c.get("clause_kind"))
    if kind=="REQUIRES" and not allow_requires: return False,"NEW_REQUIRES_DISABLED"
    if _is_llm(c) and not include_llm: return False,"STAGE_D_LLM_ALTERNATIVE_DISABLED"
    if kind not in {"ENSURES","REQUIRES"}: return False,"STAGE_D_OWNED_STRUCTURAL_KIND"
    ok,why=candidate_type_safety(c,stage_d)
    if not ok: return False,why
    return True,""


def _stage_c_candidate(d: Mapping[str, Any], stage_d: Mapping[str, Any], source_path: str, allow_requires: bool) -> Dict[str, Any] | None:
    pred=str(d.get("demand_predicate","") or d.get("demand_semantics","")).strip()
    kind=_norm_kind(d.get("interface_slot"))
    if not pred or not bool(d.get("candidate_usable_as_universal",False)): return None
    if kind=="REQUIRES" and not allow_requires: return None
    if kind not in {"ENSURES","REQUIRES"}: return None
    fn=str(d.get("function","") or d.get("target_function","")); fid=str(d.get("target_function_id","")); entity=str(d.get("target_entity_id","") or fid)
    packs=[p for p in as_list(stage_d.get("target_packs")) if isinstance(p,Mapping) and str(p.get("target_function",""))==fn]
    pack=next((p for p in packs if str(p.get("target_entity_id",""))==entity and _norm_kind(p.get("interface_slot"))==kind),None) or next((p for p in packs if _norm_kind(p.get("interface_slot"))==kind),None) or (packs[0] if packs else {})
    if not pack: return None
    if kind=="ENSURES": rendered=f"ensures {pred.rstrip(';')};"
    elif kind=="REQUIRES": rendered=f"requires {pred.rstrip(';')};"
    elif kind=="ASSIGNS": rendered=f"assigns {pred.rstrip(';')};"
    elif kind=="LOOP_ASSIGNS": rendered=f"loop assigns {pred.rstrip(';')};"
    elif kind=="LOOP_VARIANT": rendered=f"loop variant {pred.rstrip(';')};"
    else: rendered=f"loop invariant {pred.rstrip(';')};"
    fnrec=as_mapping(pack.get("function")); fline=int(fnrec.get("original_line",fnrec.get("line",0)) or 0); eline=int(as_mapping(pack.get("loop")).get("original_line",0) or fline)
    placement="BEFORE_LOOP" if kind.startswith("LOOP_") else "BEFORE_FUNCTION_DEFINITION"
    c={"candidate_id":_sid("e80c",str(d.get("demand_id","")),rendered),"target_pack_id":str(pack.get("target_pack_id","")),"target_function_id":fid or str(pack.get("target_function_id","")),"target_function":fn,"target_entity_id":entity,"target_entity_kind":str(d.get("target_entity_kind","") or ("LOOP" if placement=="BEFORE_LOOP" else "FUNCTION")),"clause_kind":kind,"rendered_acsl":rendered,"insertion":{"source_path":source_path,"anchor_entity_id":entity,"function_original_line":fline,"entity_original_line":eline,"placement":placement},"status":"STATICALLY_ADMISSIBLE","certification_state":"UNCERTIFIED","generation_strategy":"STAGE_C_RESIDUAL_DIRECT","generation_channels":["STAGE_C_RESIDUAL"],"semantic_gap":{"atom_ids":[],"completion_slot_ids":[]},"source_recovery":{"priority":10.0}}
    ok,_=_safe(c,stage_d=stage_d,allow_requires=allow_requires,include_llm=True)
    return c if ok else None


def _atom_maps(semantic_gap: Mapping[str, Any]) -> Tuple[Dict[str,Mapping[str,Any]], Dict[str,List[Mapping[str,Any]]]]:
    byid={str(a.get("atom_id","")):a for a in as_list(semantic_gap.get("atoms")) if isinstance(a,Mapping) and str(a.get("atom_id",""))}
    byfn: Dict[str,List[Mapping[str,Any]]]=defaultdict(list)
    gaps=set(str(x) for x in as_list(semantic_gap.get("gap_atom_ids")) if str(x))
    for aid,a in byid.items():
        if aid in gaps: byfn[str(a.get("function",""))].append(a)
    return byid,dict(byfn)


def _candidate_gap_atoms(c: Mapping[str, Any], gaps_by_fn: Mapping[str, Sequence[Mapping[str, Any]]]) -> List[str]:
    explicit=[str(x) for x in as_list(as_mapping(c.get("semantic_gap")).get("atom_ids")) if str(x)]
    if explicit: return sorted_unique(explicit)
    fn=str(c.get("target_function","")); out=[]
    for a in gaps_by_fn.get(fn,[]):
        ok,_=candidate_covers_semantic_atom(c,a)
        if ok: out.append(str(a.get("atom_id","")))
    return sorted_unique(out)


def _unguarded_path_return_overclaim(
    c: Mapping[str, Any],
    atom_ids: Sequence[str],
    atom_by_id: Mapping[str, Mapping[str, Any]],
) -> bool:
    """Reject an unconditional exact result equality that only witnesses one
    path-conditioned return of a multi-return function.

    A source/Stage-D atom may truthfully say ``return 1`` on a guarded path.
    Lifting that event to ``ensures \\result == 1`` is not semantics-preserving
    when another syntactically distinct return expression exists.  Stage E may
    still recover a guarded implication or a complete path partition; it must
    not erase the path condition merely because the dormant clause is concise.
    """
    if _norm_kind(c.get("clause_kind")) != "ENSURES":
        return False
    text = str(c.get("rendered_acsl", "") or "")
    compact = _compact(text)
    if "==>" in compact or "<==>" in compact:
        return False
    if not re.match(r"^ensures\(?\\result==", compact):
        return False
    matched = [atom_by_id.get(str(aid), {}) for aid in atom_ids]
    matched = [a for a in matched if isinstance(a, Mapping) and str(a.get("atom_kind", "")).upper() == "RETURN"]
    if not matched or not any(as_list(a.get("path_predicates")) for a in matched):
        return False
    fn = str(c.get("target_function", "") or matched[0].get("function", ""))
    matched_exprs = {_compact(a.get("expression", "")) for a in matched if str(a.get("expression", "")).strip()}
    other_exprs = {
        _compact(a.get("expression", ""))
        for a in atom_by_id.values()
        if isinstance(a, Mapping)
        and str(a.get("function", "")) == fn
        and str(a.get("atom_kind", "")).upper() == "RETURN"
        and str(a.get("expression", "")).strip()
    }
    return bool(other_exprs - matched_exprs)


def _candidate_completion_ids(c: Mapping[str, Any], atom_by_id: Mapping[str, Mapping[str, Any]], atom_ids: Sequence[str]) -> List[str]:
    explicit=[str(x) for x in as_list(as_mapping(c.get("semantic_gap")).get("completion_slot_ids")) if str(x)]
    ids=list(explicit)
    for aid in atom_ids: ids.extend(str(x) for x in as_list(atom_by_id.get(aid,{}).get("completion_slot_ids")) if str(x))
    return sorted_unique(ids)


def _strength(c: Mapping[str, Any]) -> float:
    kind=_norm_kind(c.get("clause_kind")); text=str(c.get("rendered_acsl","")); ct=_compact(text); strategy=str(c.get("generation_strategy","")).upper()
    if kind=="ENSURES" and r"\result" in text:
        if re.match(r"^\s*ensures\s+\(?\s*\\result\s*==",text) and "==>" not in text and "||" not in text: return 10.0
        if "INTERPROCEDURAL" in strategy: return 9.5
        if "==>" in text and "\\result" in ct: return 7.5
        if "||" in text: return 5.0
        if any(op in text for op in ("<=",">=","<",">")): return 4.0
    if kind=="ENSURES":
        if "==" in text and "==>" not in text: return 9.0
        if "==>" in text: return 6.0
    if kind=="LOOP_INVARIANT": return 8.0
    if kind in {"LOOP_ASSIGNS","ASSIGNS"}: return 7.0
    if kind=="LOOP_VARIANT": return 7.5
    return 3.0


def _unit(channel: str, cids: Sequence[str], candidates: Mapping[str, Mapping[str, Any]], *, priority: float, atom_ids: Sequence[str], completion_ids: Sequence[str], demand_ids: Sequence[str]=(), source_group_id: str="", rationale: str="") -> Dict[str, Any]:
    first=candidates[str(cids[0])]; fn=str(first.get("target_function",""))
    fragment_ids: List[str] = []
    required_fragment_ids: List[str] = []
    partial_atom_ids: List[str] = []
    for cid in cids:
        claim = as_mapping(as_mapping(candidates.get(str(cid), {})).get("semantic_gap"))
        frag = str(claim.get("fragment_id", "") or "")
        if frag:
            fragment_ids.append(frag)
        required_fragment_ids.extend(str(x) for x in as_list(claim.get("fragment_family_ids")) if str(x))
        partial_atom_ids.extend(str(x) for x in as_list(claim.get("partial_atom_ids")) if str(x))
    return {"unit_id":_sid("e80unit",channel,*sorted(cids)),"source_channel":channel,"source_group_id":source_group_id,"candidate_ids":sorted_unique(cids),"target_function":fn,"target_function_id":str(first.get("target_function_id","")),"target_pack_id":str(first.get("target_pack_id","")),"interface_slot":_norm_kind(first.get("clause_kind")),"priority":float(priority),"semantic_gap_atom_ids":sorted_unique(atom_ids),"semantic_fragment_ids":sorted_unique(fragment_ids),"required_semantic_fragment_ids":sorted_unique(required_fragment_ids),"partial_semantic_atom_ids":sorted_unique(partial_atom_ids),"residual_completion_slot_ids":sorted_unique(completion_ids),"residual_demand_ids":sorted_unique(demand_ids),"residual_features":[],"semantic_strength":max(_strength(candidates[str(x)]) for x in cids if str(x) in candidates),"rationale":rationale}


def _build_semantic_depth_units(
    *,
    selected: Set[str],
    base: Mapping[str, Mapping[str, Any]],
    allc: Dict[str, Mapping[str, Any]],
    semantic_gap: Mapping[str, Any],
    stage_d: Mapping[str, Any],
    max_units: int,
    max_units_per_function: int,
    max_variants_per_parent: int,
) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Decompose already-selected D postconditions into caller-facing facets.

    A Stage-D semantic atom is considered *covered* once one selected clause
    represents it.  That is a width/coverage notion, not a statement that the
    selected contract exposes every useful branch/value consequence of the
    implementation.  StageE.12.14 therefore permits a bounded *semantic-depth*
    lane: mechanically entailed children of a selected ENSURES may be tested as
    independent interface facts.  They are never advertised as new semantic
    discoveries; they are D-entailed interface refinements and still require WP.
    """
    if not max_units or max_units < 0:
        return [], []
    covered_by_candidate: Dict[str, List[str]] = defaultdict(list)
    atom_salience: Dict[str, float] = {}
    for atom in as_list(semantic_gap.get("atoms")):
        if not isinstance(atom, Mapping):
            continue
        aid = str(atom.get("atom_id", ""))
        if not aid or not bool(atom.get("covered_by_stage_d", False)):
            continue
        if str(atom.get("projection_grade", "")).upper() == "ANALYSIS_ONLY":
            continue
        atom_salience[aid] = float(atom.get("salience", 0.0) or 0.0)
        for cid in as_list(atom.get("covered_by_candidate_ids")):
            cid = str(cid)
            if cid in selected:
                covered_by_candidate[cid].append(aid)

    proposals: List[Tuple[float, str, Dict[str, Any]]] = []
    diagnostics: List[Dict[str, Any]] = []
    for parent_id in sorted(selected):
        parent = base.get(parent_id)
        if not parent or _norm_kind(parent.get("clause_kind")) != "ENSURES":
            continue
        covered_ids = sorted_unique(covered_by_candidate.get(parent_id, []))
        if not covered_ids:
            continue
        children = expand_candidate_consequences(parent, max_variants=max(1, int(max_variants_per_parent)))
        for child in children:
            child = dict(child)
            cid = str(child.get("candidate_id", ""))
            if not cid or cid in allc:
                continue
            ok, why = _safe(child, stage_d=stage_d, allow_requires=False, include_llm=True)
            if not ok:
                diagnostics.append({"candidate_id": cid, "parent_candidate_id": parent_id,
                                    "status": "SEMANTIC_DEPTH_FILTERED", "reason": why})
                continue
            # Exact equivalence adds no interface facet.  Logical entailment is
            # expected here and is intentionally *not* a rejection criterion.
            eq, eqwhy = baseline_dominates_candidate(parent, child)
            if eq and eqwhy == "SEMANTIC_EQUIVALENCE":
                diagnostics.append({"candidate_id": cid, "parent_candidate_id": parent_id,
                                    "status": "SEMANTIC_DEPTH_FILTERED", "reason": "SEMANTIC_EQUIVALENCE"})
                continue
            child["generation_strategy"] = "CERTIFIED_INTERFACE_FACET_REFINEMENT"
            channels = sorted_unique(as_list(child.get("generation_channels")) + ["SEMANTIC_DEPTH_REFINEMENT"])
            child["generation_channels"] = channels
            child["semantic_depth_refinement"] = {
                "policy": "SELECTED_D_ENTAILED_CALLER_FACET_EXPANSION_V1",
                "parent_candidate_id": parent_id,
                "covered_atom_ids": covered_ids,
                "logical_relation": "SELECTED_D_PARENT_IMPLIES_CHILD",
                "trust": "UNTRUSTED_UNTIL_WP",
            }
            allc[cid] = child
            unit = _unit(
                "SEMANTIC_DEPTH_REFINEMENT", [cid], allc, priority=86.0,
                atom_ids=[], completion_ids=[], demand_ids=[], source_group_id="",
                rationale="Mechanically entailed caller-facing facet of an already selected Stage-D ENSURES.",
            )
            unit["semantic_refinement_atom_ids"] = covered_ids
            unit["parent_stage_d_candidate_id"] = parent_id
            # Covered-atom salience affects only scheduling among equally bounded
            # depth refinements; it never creates trust.
            score = sum(atom_salience.get(a, 0.0) for a in covered_ids)
            proposals.append((score, str(child.get("target_function", "")), unit))

    proposals.sort(key=lambda x: (-x[0], x[1], str(x[2].get("unit_id", ""))))
    counts: Dict[str, int] = defaultdict(int)
    selected_units: List[Dict[str, Any]] = []
    for _, fn, unit in proposals:
        if counts[fn] >= max(1, int(max_units_per_function)):
            diagnostics.append({"unit_id": unit.get("unit_id"), "status": "SEMANTIC_DEPTH_PER_FUNCTION_CAP"})
            continue
        counts[fn] += 1
        selected_units.append(unit)
        if len(selected_units) >= max(0, int(max_units)):
            break
    return selected_units, diagnostics


def build_residual_candidate_units(*, source_path: str, stage_c: Mapping[str, Any], stage_d: Mapping[str, Any], baseline_manifest: Mapping[str, Any], residual_map: Mapping[str, Any], semantic_gap: Mapping[str, Any], stage_b: Mapping[str, Any] | None=None, max_units: int=40, max_units_per_function: int=10, max_alternatives_per_atom: int=DEFAULT_MAX_ALTERNATIVES_PER_ATOM, allow_requires: bool=False, include_stage_d_llm: bool=False, semantic_depth_enabled: bool=DEFAULT_SEMANTIC_DEPTH_EXPANSION_ENABLED, max_semantic_depth_units: int=DEFAULT_MAX_SEMANTIC_DEPTH_UNITS, max_semantic_depth_units_per_function: int=DEFAULT_MAX_SEMANTIC_DEPTH_UNITS_PER_FUNCTION) -> Dict[str, Any]:
    base=_candidate_map(stage_d); allc: Dict[str,Mapping[str,Any]]=dict(base); selected=set(str(x) for x in as_list(baseline_manifest.get("effective_stage_d_candidate_ids")) if str(x)); atom_by_id,gaps_by_fn=_atom_maps(semantic_gap); gap_ids=set(str(x) for x in as_list(semantic_gap.get("gap_atom_ids")) if str(x)); residual_completion=set(str(x) for x in as_list(residual_map.get("residual_completion_slot_ids")) if str(x)); residual_demands=set(str(x) for x in as_list(residual_map.get("residual_stage_c_demand_ids")) if str(x)); diagnostics=[]; units=[]

    # Direct Stage-C demands.
    demand_map={str(d.get("demand_id","")):d for d in as_list(residual_map.get("demand_records")) if isinstance(d,Mapping)}
    demand_atom_by_did={str(x):aid for aid,a in atom_by_id.items() for x in as_list(a.get("stage_c_demand_ids"))}
    for did in sorted(residual_demands):
        c=_stage_c_candidate(demand_map.get(did,{}),stage_d,source_path,allow_requires)
        if not c:
            diagnostics.append({"source":"STAGE_C","demand_id":did,"status":"NOT_DIRECTLY_RENDERABLE"}); continue
        aid=demand_atom_by_did.get(did,""); c=dict(c); c["semantic_gap"]={"atom_ids":[aid] if aid else [],"completion_slot_ids":[]}; allc[str(c["candidate_id"])]=c
        units.append(_unit("STAGE_C_RESIDUAL_DEMAND",[str(c["candidate_id"])],allc,priority=PRIORITY_STAGE_C_RESIDUAL,atom_ids=[aid] if aid else [],completion_ids=[],demand_ids=[did],rationale="Direct Stage-C residual demand."))

    # Deterministic source/evidence atoms.
    pool=build_semantic_gap_candidates(stage_d=stage_d,source_path=source_path,baseline_candidate_ids=sorted(selected),semantic_gap=semantic_gap,max_candidates=max(64,max_units*4))
    diagnostics.extend(as_list(pool.get("diagnostics")))
    for raw in as_list(pool.get("candidates")):
        if not isinstance(raw,Mapping): continue
        c=dict(raw); cid=str(c.get("candidate_id",""));
        if not cid: continue
        ok,why=_safe(c,stage_d=stage_d,allow_requires=allow_requires,include_llm=True)
        if not ok: diagnostics.append({"candidate_id":cid,"status":"TYPE_OR_KIND_FILTERED","reason":why}); continue
        atom_ids=[x for x in _candidate_gap_atoms(c,gaps_by_fn) if x in gap_ids]
        if not atom_ids: continue
        comp=_candidate_completion_ids(c,atom_by_id,atom_ids)
        claim=dict(as_mapping(c.get("semantic_gap")))
        claim["atom_ids"]=atom_ids; claim["completion_slot_ids"]=comp
        c["semantic_gap"]=claim; allc[cid]=c
        units.append(_unit("SEMANTIC_GAP_SOURCE_RECOVERY",[cid],allc,priority=PRIORITY_SOURCE_RESIDUAL+float(as_mapping(c.get("source_recovery")).get("priority",0) or 0)+4*len(atom_ids),atom_ids=atom_ids,completion_ids=comp,rationale="Deterministic source/Stage-B/Stage-D evidence atom recovery."))

    # Atomic Stage-D salvage, mapped to semantic atoms rather than function slots.
    groups=_group_map(stage_d); candidate_groups: Dict[str,List[str]]=defaultdict(list)
    for gid,g in groups.items():
        for cid in as_list(g.get("clause_ids")): candidate_groups[str(cid)].append(gid)
    for cid,c0 in sorted(base.items()):
        if cid in selected: continue
        ok,why=_safe(c0,stage_d=stage_d,allow_requires=allow_requires,include_llm=include_stage_d_llm)
        if not ok:
            diagnostics.append({"source":"STAGE_D_ATOM","candidate_id":cid,"status":"TYPE_FILTERED","reason":why})
            continue
        atom_ids=[x for x in _candidate_gap_atoms(c0,gaps_by_fn) if x in gap_ids]
        if not atom_ids: continue
        comp=_candidate_completion_ids(c0,atom_by_id,atom_ids); allc[cid]=c0
        units.append(_unit("STAGE_D_ATOMIC_SEMANTIC_SALVAGE",[cid],allc,priority=PRIORITY_STAGE_D_RESIDUAL_GROUP+4*len(atom_ids),atom_ids=atom_ids,completion_ids=comp,source_group_id=",".join(sorted_unique(candidate_groups.get(cid,[]))),rationale="Unselected deterministic Stage-D atom directly expresses an uncovered semantic atom."))

    # Proof-shape consequence lattice.  These are not new semantic guesses:
    # each child is mechanically entailed by a source-grounded parent ENSURES.
    # Keep them as independent alternatives so focused WP, rather than static
    # strength ranking, decides which useful consequence is certifiable.
    reform_units=[]
    for u in list(units):
        aids=[str(x) for x in as_list(u.get("semantic_gap_atom_ids")) if str(x)]
        if not aids:
            continue
        for pcid in [str(x) for x in as_list(u.get("candidate_ids")) if str(x) in allc]:
            parent=allc[pcid]
            for child in expand_candidate_consequences(parent, max_variants=max(1, int(max_alternatives_per_atom))):
                cid=str(child.get("candidate_id", ""))
                if not cid or cid in allc:
                    continue
                ok,why=_safe(child,stage_d=stage_d,allow_requires=allow_requires,include_llm=True)
                if not ok:
                    diagnostics.append({"candidate_id":cid,"status":"REFORMULATION_FILTERED","reason":why,"parent_candidate_id":pcid})
                    continue
                allc[cid]=child
                reform_units.append(_unit(
                    "PROOF_SHAPE_REFORMULATION",[cid],allc,
                    priority=float(u.get("priority",0) or 0)-0.25,
                    atom_ids=aids, completion_ids=as_list(u.get("residual_completion_slot_ids")),
                    demand_ids=as_list(u.get("residual_demand_ids")),
                    source_group_id=str(u.get("source_group_id", "")),
                    rationale="Logically entailed proof-shape consequence of a residual boundary claim.",
                ))
    units.extend(reform_units)

    # Path-preservation gate.  An unconditional exact result equality cannot
    # be credited to a guarded source return when another distinct return
    # exists in the same function.  This applies uniformly to source recovery,
    # Stage-C direct candidates, and dormant Stage-D alternatives.
    path_safe_units=[]
    for u in units:
        atom_ids=[str(x) for x in as_list(u.get("semantic_gap_atom_ids")) if str(x)]
        kept=[]
        for cid in [str(x) for x in as_list(u.get("candidate_ids")) if str(x)]:
            c=allc.get(cid)
            if c is None:
                continue
            if _unguarded_path_return_overclaim(c, atom_ids, atom_by_id):
                diagnostics.append({
                    "unit_id":u.get("unit_id"), "candidate_id":cid,
                    "status":"PATH_SEMANTIC_FILTERED",
                    "reason":"UNGUARDED_PATH_RETURN_OVERCLAIM",
                    "atom_ids":atom_ids,
                })
                continue
            kept.append(cid)
        if kept:
            nu=dict(u); nu["candidate_ids"]=kept; path_safe_units.append(nu)
    units=path_safe_units

    # Mandatory D-baseline semantic novelty gate.  This runs *before* WP and
    # before E-vs-E dominance.  Formatting/grouping variants and structurally
    # entailed branch fragments of a stronger selected-D clause are not Stage-E
    # gains and must never consume proof budget.
    selected_candidates=[base[x] for x in sorted(selected) if x in base]
    novelty_units=[]; baseline_equiv_rejections=0; baseline_entailed_rejections=0
    for u in units:
        kept=[]; rejected=[]
        for cid in [str(x) for x in as_list(u.get("candidate_ids")) if str(x)]:
            c=allc.get(cid)
            if not c: continue
            reason=""; witness=""
            for d in selected_candidates:
                dom,why=baseline_dominates_candidate(d,c)
                if dom:
                    reason=why; witness=str(d.get("candidate_id","")); break
            if not reason:
                dom,why=baseline_theory_dominates_candidate(selected_candidates,c)
                if dom:
                    reason=why; witness="SELECTED_D_THEORY"
            if reason:
                if reason=="SEMANTIC_EQUIVALENCE": baseline_equiv_rejections+=1
                else: baseline_entailed_rejections+=1
                rejected.append(cid)
                diagnostics.append({"unit_id":u.get("unit_id"),"candidate_id":cid,"status":"BASELINE_SEMANTIC_NOOP","reason":reason,"baseline_witness_candidate_id":witness})
            else:
                kept.append(cid)
        if not kept:
            continue
        nu=dict(u); nu["candidate_ids"]=kept; novelty_units.append(nu)
    units=novelty_units

    # Semantic-depth expansion is intentionally separate from the residual
    # novelty gate above.  Its children are logically entailed by selected D,
    # so treating entailment as a no-op would defeat the purpose.  They are
    # reported separately from true semantic novelty and remain WP-gated.
    semantic_depth_units: List[Dict[str, Any]] = []
    semantic_depth_diagnostics: List[Dict[str, Any]] = []
    if semantic_depth_enabled:
        semantic_depth_units, semantic_depth_diagnostics = _build_semantic_depth_units(
            selected=selected, base=base, allc=allc, semantic_gap=semantic_gap, stage_d=stage_d,
            max_units=max_semantic_depth_units,
            max_units_per_function=max_semantic_depth_units_per_function,
            max_variants_per_parent=max(2, min(4, int(max_alternatives_per_atom))),
        )
        units.extend(semantic_depth_units)
        diagnostics.extend(semantic_depth_diagnostics)

    # Proof-aware bounded portfolio.  E9.0 selected exactly one strongest static
    # representative per atom *before* WP.  That is unsound as a search policy:
    # a semantically stronger formula may simply be harder for WP while a weaker,
    # still novel consequence is provable and useful.  Stage E therefore retains
    # a small, semantics-distinct portfolio per residual atom and lets WP decide.
    ordered=sorted(units,key=lambda u:(-float(u.get("semantic_strength",0)),-float(u.get("priority",0)),str(u.get("target_function","")),str(u.get("unit_id",""))))
    per_atom_keys: Dict[str,Set[str]]=defaultdict(set)
    per_atom_counts: Dict[str,int]=defaultdict(int)
    survivors=[]; dominated=[]
    k=max(1,int(max_alternatives_per_atom))
    for u0 in ordered:
        aids=[str(x) for x in as_list(u0.get("semantic_gap_atom_ids")) if str(x)]
        cids=[str(x) for x in as_list(u0.get("candidate_ids")) if str(x) in allc]
        keys=sorted_unique(semantic_key(allc[cid]) for cid in cids)
        fragment_ids=[str(x) for x in as_list(u0.get("semantic_fragment_ids")) if str(x)]
        unit_key="||".join(keys) or str(u0.get("unit_id",""))
        retained=[]
        for aid in aids:
            # Complementary path fragments refine one source atom jointly; they
            # are not alternatives and therefore must not consume the per-atom
            # alternative budget.  The per-function cap still bounds growth.
            if fragment_ids:
                retained.append(aid)
                continue
            if unit_key in per_atom_keys[aid]:
                continue
            if per_atom_counts[aid] >= k:
                continue
            retained.append(aid)
        if aids and not retained:
            dominated.append(str(u0.get("unit_id","")))
            diagnostics.append({"unit_id":u0.get("unit_id"),"status":"SKIPPED_PORTFOLIO_CAP_OR_EQUIVALENT","atom_ids":aids,"policy":DOMINANCE_POLICY_VERSION,"max_alternatives_per_atom":k})
            continue
        u=dict(u0)
        if retained:
            u["semantic_gap_atom_ids"]=retained
            comp=[]
            ranks={}
            for aid in retained:
                comp.extend(str(x) for x in as_list(atom_by_id.get(aid,{}).get("completion_slot_ids")) if str(x))
                if fragment_ids:
                    ranks[aid]=0
                else:
                    per_atom_counts[aid]+=1
                    per_atom_keys[aid].add(unit_key)
                    ranks[aid]=per_atom_counts[aid]
            u["residual_completion_slot_ids"]=sorted_unique(comp)
            u["semantic_alternative_rank_by_atom"]=ranks
        survivors.append(u)

    # Per-function cap after semantic dominance.
    counts=defaultdict(int); selected_units=[]
    for u in sorted(survivors,key=lambda u:(-float(u.get("priority",0)),-float(u.get("semantic_strength",0)),str(u.get("target_function","")))):
        fn=str(u.get("target_function",""))
        if counts[fn]>=max(1,int(max_units_per_function)):
            diagnostics.append({"unit_id":u.get("unit_id"),"status":"PER_FUNCTION_CAP"}); continue
        counts[fn]+=1; selected_units.append(u)
        if len(selected_units)>=max(0,int(max_units)): break

    cids=sorted_unique(str(x) for u in selected_units for x in as_list(u.get("candidate_ids")) if str(x))
    recover_atoms=set(str(x) for u in selected_units for x in as_list(u.get("semantic_gap_atom_ids")) if str(x))
    # A partial source claim is recoverable only when the retained portfolio
    # contains the complete structural fragment family.  This keeps the
    # recoverability metric aligned with what Stage E could actually certify.
    retained_fragments=set(str(x) for u in selected_units for x in as_list(u.get("semantic_fragment_ids")) if str(x))
    partial_requirements: Dict[str,Set[str]]=defaultdict(set)
    for u in selected_units:
        partial=[str(x) for x in as_list(u.get("partial_semantic_atom_ids")) if str(x)]
        required=set(str(x) for x in as_list(u.get("required_semantic_fragment_ids")) if str(x))
        for aid in partial:
            partial_requirements[aid].update(required)
    for aid, required in sorted(partial_requirements.items()):
        if required and not required.issubset(retained_fragments):
            recover_atoms.discard(aid)
            diagnostics.append({"atom_id":aid,"status":"PARTIAL_CLAIM_FAMILY_INCOMPLETE","required_fragment_ids":sorted(required),"retained_fragment_ids":sorted(required & retained_fragments)})
    recover_comp=set(str(x) for u in selected_units for x in as_list(u.get("residual_completion_slot_ids")) if str(x)) & residual_completion
    recover_dem=set(str(x) for u in selected_units for x in as_list(u.get("residual_demand_ids")) if str(x)) & residual_demands
    return {"policy_version":CANDIDATE_RECOVERY_POLICY_VERSION,"dominance_policy_version":DOMINANCE_POLICY_VERSION,"units":selected_units,"unit_ids":[str(u.get("unit_id")) for u in selected_units],"candidates":[dict(allc[x]) for x in cids if x in allc],"candidate_ids":cids,"diagnostics":diagnostics,"source_recovery_diagnostics":as_list(pool.get("diagnostics")),"recoverable_semantic_atom_ids":sorted(recover_atoms),"recoverable_completion_slot_ids":sorted(recover_comp),"recoverable_stage_c_demand_ids":sorted(recover_dem),"summary":{"num_units":len(selected_units),"num_candidates":len(cids),"num_semantic_gap_atoms":len(gap_ids),"num_recoverable_semantic_atoms":len(recover_atoms),"semantic_atom_recoverability_coverage":len(recover_atoms)/len(gap_ids) if gap_ids else 1.0,"num_residual_completion_slots":len(residual_completion),"num_recoverable_completion_slots":len(recover_comp),"completion_recoverability_coverage":len(recover_comp)/len(residual_completion) if residual_completion else 1.0,"num_residual_stage_c_demands":len(residual_demands),"num_recoverable_stage_c_demands":len(recover_dem),"demand_recoverability_coverage":len(recover_dem)/len(residual_demands) if residual_demands else 1.0,"num_dominance_rejections":len(dominated),"max_alternatives_per_atom":max(1,int(max_alternatives_per_atom)),"num_baseline_equivalent_rejections":baseline_equiv_rejections,"num_baseline_entailed_rejections":baseline_entailed_rejections,"num_semantic_noop_candidates_rejected":baseline_equiv_rejections+baseline_entailed_rejections,"num_true_novel_units":sum(1 for u in selected_units if str(u.get("source_channel", ""))!="SEMANTIC_DEPTH_REFINEMENT"),"num_semantic_depth_refinement_units":sum(1 for u in selected_units if str(u.get("source_channel", ""))=="SEMANTIC_DEPTH_REFINEMENT"),"semantic_depth_expansion_enabled":bool(semantic_depth_enabled),"num_proof_shape_reformulation_units":sum(1 for u in selected_units if str(u.get("source_channel", ""))=="PROOF_SHAPE_REFORMULATION"),"num_annotation_type_rejections":sum(1 for d in diagnostics if str(d.get("status","")) in {"TYPE_OR_KIND_FILTERED","TYPE_FILTERED","TYPE_REJECTED_VOID_RESULT"}),"num_pre_wp_admissibility_rejections":sum(1 for d in diagnostics if str(d.get("status","")) in {"TYPE_OR_KIND_FILTERED","TYPE_FILTERED","TYPE_REJECTED_VOID_RESULT"}),"num_malformed_acsl_rejections":sum(1 for d in diagnostics if str(d.get("reason","" )).startswith("MALFORMED_ACSL_")),"num_exit_state_rejections":sum(1 for d in diagnostics if str(d.get("status",""))=="EXIT_STATE_FILTERED"),"include_stage_d_llm_alternatives":bool(include_stage_d_llm),"allow_new_requires":bool(allow_requires)},"llm_used":False,"oracle_used":False,"stage_d_preview_c_used":False}

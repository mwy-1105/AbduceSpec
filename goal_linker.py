"""Link authoritative Stage A proof goals to Stage B program entities.

Generated ``_terminates_partN`` suffixes are proof-partition identifiers, not
universally loop ordinals.  Stage B uses source evidence to discriminate three
cases: an exact loop anchor, a unique loop, or a complete one-part-per-loop
profile.  Otherwise the goal is conservatively retained at function scope.
Ordinary ``*_terminates`` goals remain function-termination properties.
"""
from __future__ import annotations

from collections import Counter, defaultdict
import re
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

from stage_b_schema import Confidence, GoalLink
from stage_a_goal_channel import classify_stage_a_goal_channel

_CONFIDENCE_RANK = {
    Confidence.UNKNOWN.value: 0,
    Confidence.LOW.value: 1,
    Confidence.MEDIUM.value: 2,
    Confidence.HIGH.value: 3,
    Confidence.EXACT.value: 4,
}
_TERMINATES_PART = re.compile(r"(?:^|[^A-Za-z0-9])_?terminates_part(?P<part>[1-9][0-9]*)(?:[^A-Za-z0-9]|$)", re.IGNORECASE)


class GoalLinker:
    def __init__(
        self,
        program_index: Mapping[str, Any],
        forward_evidence: Mapping[str, Any],
        stage_a_report: Mapping[str, Any],
    ):
        self.index = program_index
        self.evidence = forward_evidence
        self.report = stage_a_report
        self.functions = list(program_index.get("functions", []))
        self.loops = list(program_index.get("loops", []))
        self.calls = list(program_index.get("calls", []))
        self.statements = list(program_index.get("statements", []))
        self.facts = list(forward_evidence.get("facts", []))
        self.annotations = list(forward_evidence.get("annotations", []))
        self.by_function_name: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
        for function in self.functions:
            self.by_function_name[str(function.get("name", ""))].append(function)
        self.by_anchor: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
        for entity in self.functions + self.loops + self.calls + self.statements:
            anchor = str(entity.get("original_anchor", ""))
            if anchor:
                self.by_anchor[anchor].append(entity)
        self.loops_by_function: Dict[str, List[Mapping[str, Any]]] = defaultdict(list)
        for loop in self.loops:
            self.loops_by_function[str(loop.get("function", ""))].append(loop)
        for function, loops in self.loops_by_function.items():
            loops.sort(key=self._loop_source_order_key)
        self.termination_part_counts: Counter[Tuple[str, int]] = Counter()
        self.termination_parts_by_function: Dict[str, List[int]] = defaultdict(list)
        for goal in self.report.get("goals", []):
            if str(goal.get("kind", "")) != "TERMINATION":
                continue
            part = _termination_part(goal)
            if part is not None:
                function = str(goal.get("caller") or goal.get("function") or "")
                self.termination_part_counts[(function, part)] += 1
                self.termination_parts_by_function[function].append(part)

    def build(self) -> Dict[str, Any]:
        links = [self._link_goal(goal).to_dict() for goal in self.report.get("goals", [])]
        non_smoke = [link for link in links if not link["smoke"]]
        open_links = [link for link in non_smoke if link["is_open"]]
        high_open = [
            link for link in open_links
            if _CONFIDENCE_RANK.get(link["confidence"], 0) >= _CONFIDENCE_RANK[Confidence.HIGH.value]
            and link.get("binding_complete", True)
        ]
        unmapped_open = [link for link in open_links if not link["primary_entity_id"]]
        low_open = [
            link for link in open_links
            if _CONFIDENCE_RANK.get(link["confidence"], 0) < _CONFIDENCE_RANK[Confidence.HIGH.value]
            or not link.get("binding_complete", True)
        ]
        # Only partitioned termination goals claim a one-to-one loop identity.
        # Ordinary function-termination goals may legitimately belong to a
        # loop-free or multi-loop function and are bound at function scope.
        termination_failures = [
            link for link in non_smoke
            if link.get("goal_kind") == "TERMINATION"
            and link.get("termination_partitioned") is True
            and not link.get("binding_complete", False)
        ]
        open_termination_failures = [link for link in termination_failures if link.get("is_open")]
        goal_channel = classify_stage_a_goal_channel(self.report)
        # Report eligibility means "safe to use as a proof-goal inventory", not
        # "contains at least one open proof obligation".  A complete empty goal
        # set is therefore eligible and its linkage is vacuously complete.
        stage_a_eligible = bool(goal_channel.get("available", False))
        link_eligible = (
            stage_a_eligible
            and not unmapped_open
            and not low_open
            and not termination_failures
        )
        return {
            "links": links,
            "summary": {
                "stage_a_report_eligible": stage_a_eligible,
                "stage_a_goal_channel_mode": goal_channel.get("mode", ""),
                "stage_a_goal_channel_available": bool(goal_channel.get("available", False)),
                "stage_a_goal_set_empty": bool(goal_channel.get("empty", False)),
                "stage_a_impact_eligible": bool(self.report.get("impact_eligible", False)),
                "num_goals": len(links),
                "num_non_smoke_goals": len(non_smoke),
                "num_open_goals": len(open_links),
                "num_open_high_confidence_links": len(high_open),
                "num_open_unmapped": len(unmapped_open),
                "num_open_low_confidence": len(low_open),
                "num_termination_binding_failures": len(termination_failures),
                "num_open_termination_binding_failures": len(open_termination_failures),
                "termination_binding_complete": not termination_failures,
                "termination_binding_strategy": "EVIDENCE_DISCRIMINATED_PROOF_PARTITION_V3",
                "open_goal_link_coverage": len(high_open) / len(open_links) if open_links else 1.0,
                "link_eligible": link_eligible,
            },
            "unmapped_open_goal_ids": [link["goal_id"] for link in unmapped_open],
            "low_confidence_open_goal_ids": [link["goal_id"] for link in low_open],
            "unbound_termination_goal_ids": [link["goal_id"] for link in termination_failures],
        }

    def _link_goal(self, goal: Mapping[str, Any]) -> GoalLink:
        goal_id = str(goal.get("goal_id", ""))
        function_name = str(goal.get("caller") or goal.get("function") or "")
        callee = str(goal.get("callee", ""))
        kind = str(goal.get("kind", "OTHER"))
        original_line = _as_int(goal.get("original_line"))
        anchor = str(goal.get("original_program_anchor") or goal.get("original_anchor") or "")
        property_text = str(goal.get("property_text", ""))
        smoke = bool(goal.get("smoke", False))
        is_open = (not smoke) and not bool(goal.get("passed", False))
        reasons: List[str] = []
        entities: List[Mapping[str, Any]] = []
        primary: Optional[Mapping[str, Any]] = None
        confidence = Confidence.UNKNOWN.value
        link_kind = ""
        binding_complete = True
        binding_status = "BOUND"
        termination_part: Optional[int] = None
        termination_loop_id = ""
        termination_partitioned = False

        exact_entities = self.by_anchor.get(anchor, []) if anchor else []
        exact_entities = [
            entity for entity in exact_entities
            if not function_name or entity.get("function") == function_name or entity.get("name") == function_name
        ]
        if kind == "CALL_PRECONDITION":
            calls = [call for call in self.calls if call.get("function") == function_name]
            if callee:
                calls = [call for call in calls if call.get("callee") == callee]
            exact_calls = [call for call in calls if anchor and call.get("original_anchor") == anchor]
            line_calls = [call for call in calls if original_line is not None and call.get("original_line") == original_line]
            candidates = exact_calls or line_calls
            if len(candidates) == 1:
                primary = candidates[0]; entities = [primary]
                confidence = Confidence.EXACT.value if exact_calls else Confidence.HIGH.value
                link_kind = "CALL_SITE"
                reasons.append("callee and stable call-site anchor matched" if exact_calls else "callee and original call-site line matched")
            elif len(candidates) > 1:
                primary = self._nearest(candidates, original_line); entities = candidates
                confidence = Confidence.MEDIUM.value; link_kind = "AMBIGUOUS_CALL_SITE"
                reasons.append("multiple call sites matched the same coarse location")
        elif kind.startswith("LOOP_") or kind == "LOOP_ASSIGNS":
            loops = self.loops_by_function.get(function_name, [])
            exact_loops = [loop for loop in loops if anchor and loop.get("original_anchor") == anchor]
            containing = [
                loop for loop in loops
                if original_line is not None and loop.get("original_line") is not None
                and loop.get("original_end_line") is not None
                and int(loop["original_line"]) <= original_line <= int(loop["original_end_line"])
            ]
            candidates = exact_loops or containing
            if candidates:
                spans = sorted(candidates, key=lambda loop: (
                    (int(loop.get("original_end_line") or 0) - int(loop.get("original_line") or 0)),
                    self._loop_source_order_key(loop),
                ))
                smallest_span = int(spans[0].get("original_end_line") or 0) - int(spans[0].get("original_line") or 0)
                smallest = [loop for loop in spans if int(loop.get("original_end_line") or 0) - int(loop.get("original_line") or 0) == smallest_span]
                if len(smallest) == 1:
                    primary = smallest[0]; entities = candidates
                    confidence = Confidence.EXACT.value if exact_loops else Confidence.HIGH.value
                    link_kind = "LOOP"; reasons.append("loop anchor matched" if exact_loops else "unique innermost containing loop matched")
                else:
                    binding_complete = False; binding_status = "AMBIGUOUS_LOOP_SPAN"
                    confidence = Confidence.LOW.value; reasons.append("multiple loops have indistinguishable containing spans")
        elif kind == "TERMINATION":
            (
                primary, entities, confidence, link_kind, reasons,
                binding_complete, binding_status, termination_part,
                termination_partitioned,
            ) = self._link_termination(goal, function_name, anchor, original_line)
            if primary and primary.get("kind") == "LOOP":
                termination_loop_id = str(primary.get("entity_id", ""))
        elif kind in {"PRECONDITION", "POSTCONDITION", "ASSIGNS", "DEFAULT_BEHAVIOR", "EXIT_CONDITION"}:
            function = self._unique_function(function_name)
            if function:
                primary = function; entities = [function]
                confidence = Confidence.HIGH.value; link_kind = "FUNCTION_CONTRACT"
                reasons.append("contract goal linked by unique function name")
                if kind == "ASSIGNS":
                    entities.extend([
                        fact for fact in self.facts
                        if fact.get("function_id") == function.get("entity_id")
                        and fact.get("fact_type") in {"WRITE", "UPDATE"}
                    ])
                    reasons.append("syntactic write evidence attached for frame reasoning")
        elif kind == "OTHER" and _is_function_exits_property(goal, function_name):
            # Frama-C/WP can synthesize a default function-level ``exits``
            # property for abrupt program termination.  Stage A preserves its
            # authoritative property identity even when no explicit source ACSL
            # clause exists.  An exact ``<function>_exits`` property therefore
            # identifies the kernel function itself; treating it as a generic
            # OTHER property would unnecessarily degrade the link to MEDIUM.
            function = self._unique_function(function_name)
            if function:
                primary = function; entities = [function]
                confidence = Confidence.HIGH.value
                link_kind = "FUNCTION_EXITS_CONTRACT"
                reasons.append("authoritative function-level exits property identity matched the unique function")
        elif kind in {"ASSERTION", "RTE", "OTHER"}:
            normalized_property = " ".join(property_text.split()).rstrip(";")
            annotations = [
                annotation for annotation in self.annotations
                if annotation.get("function") == function_name
                and " ".join(str(annotation.get("text", "")).split()).rstrip(";") == normalized_property
            ]
            if len(annotations) == 1:
                annotation = dict(annotations[0]); annotation["entity_id"] = annotation.get("annotation_id", "")
                primary = annotation; entities = [annotation]
                confidence = Confidence.EXACT.value; link_kind = "ANNOTATION"
                reasons.append("concrete ACSL property text matched a unique source annotation")
            statements = [statement for statement in self.statements if statement.get("function") == function_name]
            if primary is None:
                exact_statements = [statement for statement in statements if anchor and statement.get("original_anchor") == anchor]
                candidates = exact_statements or ([statement for statement in statements if statement.get("original_line") is not None] if original_line is not None else [])
                if candidates:
                    primary = self._nearest(candidates, original_line); entities = [primary]
                    confidence = Confidence.EXACT.value if exact_statements else Confidence.HIGH.value
                    link_kind = "STATEMENT"
                    reasons.append("statement anchor matched" if exact_statements else "nearest statement in the same function matched")

        # A failed termination binding must not be converted into a function fallback.
        allow_fallback = not (kind == "TERMINATION" and not binding_complete)
        if primary is None and exact_entities and allow_fallback:
            primary = self._prefer_entity(exact_entities, kind); entities = exact_entities
            confidence = Confidence.EXACT.value; link_kind = "ANCHOR"
            reasons.append("stable original program anchor matched")
        if primary is None and allow_fallback:
            function = self._unique_function(function_name)
            if function:
                primary = function; entities = [function]
                confidence = Confidence.MEDIUM.value; link_kind = "FUNCTION_FALLBACK"
                reasons.append("only the containing function could be established")
            else:
                reasons.append("no unique program entity could be established")

        entity_ids = _unique([str(entity.get("entity_id", "")) for entity in entities if entity.get("entity_id")])
        primary_id = str(primary.get("entity_id", "")) if primary else ""
        if not primary_id:
            binding_complete = False
            if binding_status == "BOUND":
                binding_status = "UNMAPPED"
        return GoalLink(
            goal_id=goal_id, property_id=str(goal.get("property_id", "")), function=function_name,
            goal_kind=kind, is_open=is_open, smoke=smoke, entity_ids=entity_ids,
            primary_entity_id=primary_id, link_kind=link_kind, confidence=confidence,
            reasons=reasons, original_line=original_line, property_text=property_text,
            binding_complete=binding_complete, binding_status=binding_status,
            termination_part=termination_part, termination_loop_id=termination_loop_id,
            termination_partitioned=termination_partitioned,
        )

    def _link_termination(
        self, goal: Mapping[str, Any], function_name: str, anchor: str, original_line: Optional[int]
    ) -> Tuple[Optional[Mapping[str, Any]], List[Mapping[str, Any]], str, str, List[str], bool, str, Optional[int], bool]:
        loops = list(self.loops_by_function.get(function_name, []))
        function = self._unique_function(function_name)
        part, selector_status = _termination_part_info(goal)
        partitioned = selector_status != "ABSENT"

        if selector_status == "CONFLICT":
            return (
                None, [], Confidence.LOW.value, "AMBIGUOUS_LOOP_TERMINATION",
                ["conflicting _terminates_partN selectors occur in the same goal identity"],
                False, "CONFLICTING_TERMINATION_PART", None, True,
            )

        exact = [loop for loop in loops if anchor and loop.get("original_anchor") == anchor]
        if len(exact) > 1:
            return (
                None, [], Confidence.LOW.value, "AMBIGUOUS_LOOP_TERMINATION",
                ["termination anchor matched multiple loops"], False,
                "NON_UNIQUE_ANCHOR", part, partitioned,
            )

        # An exact source anchor is stronger evidence than a generated part
        # suffix.  Frama-C may split one loop/function termination property into
        # several proof parts, so the numeric suffix cannot contradict an exact
        # source identity by itself.
        if len(exact) == 1:
            loop = exact[0]
            return (
                loop, [loop], Confidence.EXACT.value, "LOOP_TERMINATION",
                ["termination goal matched an exact source loop anchor"], True,
                "BOUND_EXACT_ANCHOR", part, partitioned,
            )

        if part is not None:
            # A function with one source loop may legitimately produce part1,
            # part2, ... from WP proof decomposition.  All such parts refer to
            # the same unique loop.
            if len(loops) == 1:
                return (
                    loops[0], loops, Confidence.HIGH.value,
                    "FUNCTION_SINGLE_LOOP_TERMINATION_PARTITION",
                    [f"_terminates_part{part} is a proof partition of the function's unique loop"],
                    True, "BOUND_UNIQUE_LOOP_PROOF_PARTITION", part, True,
                )

            ordinals = [self._loop_source_ordinal(loop) for loop in loops]
            source_order_unique = bool(loops) and not any(value is None for value in ordinals) and len(set(ordinals)) == len(ordinals)
            profile = sorted(set(self.termination_parts_by_function.get(function_name, [])))
            one_part_per_loop = source_order_unique and profile == list(range(1, len(loops) + 1))

            # Source-order binding is used only when the *whole function's*
            # authoritative termination profile establishes a complete
            # one-part-per-loop correspondence.  This preserves precise loop
            # identity for generated multi-loop goals without assuming that the
            # suffix always denotes a loop ordinal.
            if one_part_per_loop and 1 <= part <= len(loops):
                loop = loops[part - 1]
                containing = [
                    item for item in loops
                    if original_line is not None
                    and item.get("original_line") is not None
                    and item.get("original_end_line") is not None
                    and int(item["original_line"]) <= original_line <= int(item["original_end_line"])
                ]
                if len(containing) == 1 and containing[0].get("entity_id") != loop.get("entity_id"):
                    return (
                        None, [], Confidence.LOW.value, "AMBIGUOUS_LOOP_TERMINATION",
                        ["goal location contradicts the complete source-order loop profile"],
                        False, "PART_LOCATION_CONFLICT", part, True,
                    )
                return (
                    loop, [loop], Confidence.HIGH.value,
                    "SOURCE_ORDER_LOOP_TERMINATION",
                    [
                        f"complete termination profile {profile} matches {len(loops)} "
                        f"source-order loops; part{part} binds loop {part}"
                    ],
                    True, "BOUND_SOURCE_ORDER_PART_PROFILE", part, True,
                )

            # A unique containing loop is useful even when the function-wide
            # part profile is not ordinal.  This is location evidence, not an
            # interpretation of N.
            containing = [
                item for item in loops
                if original_line is not None
                and item.get("original_line") is not None
                and item.get("original_end_line") is not None
                and int(item["original_line"]) <= original_line <= int(item["original_end_line"])
            ]
            if len(containing) == 1:
                return (
                    containing[0], [containing[0]], Confidence.HIGH.value,
                    "CONTAINING_LOOP_TERMINATION_PARTITION",
                    [f"_terminates_part{part} linked by its unique containing source loop"],
                    True, "BOUND_CONTAINING_LOOP_PROOF_PARTITION", part, True,
                )

            # When no loop identity is established, retain the authoritative
            # proof partition at function scope.  This is complete for Stage B
            # dependency slicing but deliberately does not claim a loop ID.
            if function is not None:
                return (
                    function, [function] + loops, Confidence.HIGH.value,
                    "FUNCTION_TERMINATION_PROOF_PARTITION",
                    [
                        f"_terminates_part{part} is not supported as a loop ordinal by "
                        f"the function profile {profile}; retained at function scope"
                    ],
                    True, "BOUND_FUNCTION_PROOF_PARTITION", part, True,
                )
            return (
                None, [], Confidence.LOW.value, "UNBOUND_FUNCTION_TERMINATION",
                ["no unique containing function could be established"], False,
                "MISSING_FUNCTION", part, True,
            )

        # Unpartitioned goals are function-termination properties, not claims
        # that a specific loop is the N-th generated partition.  Preserve the
        # Stage B.3 behavior for loop-free and multi-loop functions.
        if len(loops) == 1:
            return (
                loops[0], loops, Confidence.HIGH.value,
                "FUNCTION_SINGLE_LOOP_TERMINATION",
                ["unpartitioned function-termination goal linked to its unique loop"],
                True, "BOUND_UNIQUE_LOOP", None, False,
            )
        if function is not None:
            scope = [function] + loops
            return (
                function, scope, Confidence.HIGH.value, "FUNCTION_TERMINATION",
                ["unpartitioned termination goal linked to its kernel function"],
                True, "BOUND_FUNCTION_TERMINATION", None, False,
            )
        return (
            None, [], Confidence.LOW.value, "UNBOUND_FUNCTION_TERMINATION",
            ["no unique containing function could be established"], False,
            "MISSING_FUNCTION", None, False,
        )

    def _unique_function(self, name: str) -> Optional[Mapping[str, Any]]:
        values = self.by_function_name.get(name, [])
        return values[0] if len(values) == 1 else None

    @staticmethod
    def _loop_source_ordinal(loop: Mapping[str, Any]) -> Optional[int]:
        raw = loop.get("raw", {})
        value = raw.get("function_local_significant_token_ordinal", loop.get("function_local_significant_token_ordinal"))
        try:
            return int(value)
        except (TypeError, ValueError):
            return None

    @classmethod
    def _loop_source_order_key(cls, loop: Mapping[str, Any]) -> Tuple[int, int, str]:
        ordinal = cls._loop_source_ordinal(loop)
        return (ordinal if ordinal is not None else 10**12, int(loop.get("original_line") or loop.get("line") or 0), str(loop.get("entity_id", "")))

    @staticmethod
    def _nearest(candidates: Sequence[Mapping[str, Any]], line: Optional[int]) -> Mapping[str, Any]:
        if line is None:
            return sorted(candidates, key=lambda item: str(item.get("entity_id", "")))[0]
        return min(candidates, key=lambda entity: (abs((entity.get("original_line") or line) - line), str(entity.get("entity_id", ""))))

    @staticmethod
    def _prefer_entity(candidates: Sequence[Mapping[str, Any]], kind: str) -> Mapping[str, Any]:
        preferred = "CALL" if kind == "CALL_PRECONDITION" else "LOOP" if kind.startswith("LOOP") else "STATEMENT"
        return next((entity for entity in candidates if entity.get("kind") == preferred), candidates[0])


def _is_function_exits_property(goal: Mapping[str, Any], function_name: str) -> bool:
    """Return True only for the authoritative default/function ``exits`` ID.

    The exact property ID is intentionally required; textual suffix guessing on
    arbitrary OTHER goals would make source/entity linking unsound.
    """
    property_id = str(goal.get("property_id", ""))
    return bool(function_name and property_id == f"{function_name}_exits")


def _termination_part_info(goal: Mapping[str, Any]) -> Tuple[Optional[int], str]:
    fields = (
        goal.get("wp_goal_name"), goal.get("goal_id"), goal.get("property_id"),
        goal.get("name"), goal.get("property_text"),
    )
    values = set()
    for field in fields:
        for match in _TERMINATES_PART.finditer(str(field or "")):
            values.add(int(match.group("part")))
    if not values:
        return None, "ABSENT"
    if len(values) > 1:
        return None, "CONFLICT"
    return next(iter(values)), "UNIQUE"


def _termination_part(goal: Mapping[str, Any]) -> Optional[int]:
    part, status = _termination_part_info(goal)
    return part if status == "UNIQUE" else None

def _as_int(value: Any) -> Optional[int]:
    try:
        result = int(value)
        return result if result > 0 else None
    except (TypeError, ValueError):
        return None


def _unique(values: Iterable[str]) -> List[str]:
    result: List[str] = []
    seen = set()
    for value in values:
        if value and value not in seen:
            seen.add(value); result.append(value)
    return result

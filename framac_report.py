"""Parsers for Frama-C/WP JSON reports and Report-plugin text output.

The JSON report is authoritative for elementary proof goals.  Text output is
always parsed as a separate set of consolidated property statuses and is used as
a conservative fallback only when explicitly permitted.
"""
from __future__ import annotations

from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

from obligations import (
    GoalVerdict,
    ProofGoal,
    VerificationDiagnostic,
    infer_goal_kind,
    normalize_verdict,
    normalize_ws,
)
from source_map import SourceMap, build_property_anchor, normalize_property_text
from stage_a_build import IMPLEMENTATION_REVISION

STAGE_A_IMPLEMENTATION_REVISION = IMPLEMENTATION_REVISION


def _as_int(value: Any) -> Optional[int]:
    try:
        return int(value)
    except (TypeError, ValueError):
        return None


def _string(value: Any) -> str:
    if value is None:
        return ""
    if isinstance(value, str):
        return value
    if isinstance(value, Mapping):
        for key in ("name", "id", "property", "description", "value"):
            if key in value:
                return _string(value[key])
    return str(value)


def _looks_like_goal(item: Mapping[str, Any]) -> bool:
    keys = set(item)
    identity = bool(keys & {"goal", "goal_id", "id"})
    semantics = bool(keys & {"property", "property_id", "function", "passed", "verdict", "smoke"})
    return identity and semantics


def _collect_goal_items(payload: Any) -> List[Mapping[str, Any]]:
    result: List[Mapping[str, Any]] = []

    def visit(value: Any) -> None:
        if isinstance(value, Mapping):
            if _looks_like_goal(value):
                result.append(value)
                return
            for child in value.values():
                visit(child)
        elif isinstance(value, list):
            for child in value:
                visit(child)

    visit(payload)
    return result


def _repair_framac_numeric_literals(text: str) -> Tuple[str, int]:
    """Repair Frama-C/OCaml numeric literals such as ``0.``.

    Frama-C 29 may emit floating-point zero as ``0.`` in ``-wp-report-json``.
    That notation is accepted by OCaml but rejected by RFC 8259 JSON parsers.
    The scanner operates only outside quoted strings and only appends a zero
    when a number token has a decimal point with no fractional digits.  No
    other malformed syntax is rewritten.
    """
    output: List[str] = []
    index = 0
    in_string = False
    escaped = False
    repairs = 0

    while index < len(text):
        char = text[index]
        if in_string:
            output.append(char)
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_string = False
            index += 1
            continue

        if char == '"':
            in_string = True
            output.append(char)
            index += 1
            continue

        if char == "-" or char.isdigit():
            start = index
            if char == "-":
                index += 1
                if index >= len(text) or not text[index].isdigit():
                    output.append("-")
                    continue
            while index < len(text) and text[index].isdigit():
                index += 1
            output.append(text[start:index])

            if index < len(text) and text[index] == ".":
                output.append(".")
                index += 1
                fractional_start = index
                while index < len(text) and text[index].isdigit():
                    index += 1
                if fractional_start == index:
                    output.append("0")
                    repairs += 1
                else:
                    output.append(text[fractional_start:index])

            if index < len(text) and text[index] in "eE":
                output.append(text[index])
                index += 1
                if index < len(text) and text[index] in "+-":
                    output.append(text[index])
                    index += 1
                exponent_start = index
                while index < len(text) and text[index].isdigit():
                    index += 1
                output.append(text[exponent_start:index])
            continue

        output.append(char)
        index += 1

    return "".join(output), repairs


def _candidate_json_values(value: str) -> List[Tuple[str, str]]:
    candidates: List[Tuple[str, str]] = [("JSON", value)]
    for label, left, right in (
        ("EMBEDDED_JSON_ARRAY", "[", "]"),
        ("EMBEDDED_JSON_OBJECT", "{", "}"),
    ):
        start = value.find(left)
        end = value.rfind(right)
        if start >= 0 and end > start:
            candidate = value[start : end + 1]
            if candidate != value:
                candidates.append((label, candidate))
    return candidates


def _decode_json_text(text: str) -> Tuple[Any, str, Dict[str, Any]]:
    value = text.lstrip("\ufeff").strip()
    if not value:
        raise ValueError("empty JSON report")

    candidates = _candidate_json_values(value)
    first_error: Optional[json.JSONDecodeError] = None

    # Strict parsing always has priority.
    for label, candidate in candidates:
        try:
            return json.loads(candidate), label, {
                "strict_json_valid": True,
                "compatibility_mode": None,
                "numeric_literals_repaired": 0,
            }
        except json.JSONDecodeError as error:
            if first_error is None:
                first_error = error

    # Frama-C 29 / OCaml compatibility: only repair trailing decimal points in
    # numeric tokens, e.g. 0. -> 0.0.  This is deliberately narrower than a
    # generic "relaxed JSON" parser.
    for label, candidate in candidates:
        repaired, repair_count = _repair_framac_numeric_literals(candidate)
        if not repair_count:
            continue
        try:
            return json.loads(repaired), f"{label}_FRAMAC_NUMERIC_COMPAT", {
                "strict_json_valid": False,
                "compatibility_mode": "OCAML_TRAILING_DECIMAL_POINT",
                "numeric_literals_repaired": repair_count,
                "repaired_sha256": hashlib.sha256(
                    repaired.encode("utf-8", errors="replace")
                ).hexdigest(),
            }
        except json.JSONDecodeError:
            pass

    # Last resort: newline-delimited JSON.  Apply the same narrowly-scoped
    # numeric compatibility per line.
    objects: List[Any] = []
    repairs = 0
    for raw_line in value.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        try:
            objects.append(json.loads(line))
            continue
        except json.JSONDecodeError:
            repaired, repair_count = _repair_framac_numeric_literals(line)
            if not repair_count:
                objects = []
                break
            try:
                objects.append(json.loads(repaired))
                repairs += repair_count
            except json.JSONDecodeError:
                objects = []
                break
    if objects:
        return objects, "JSON_LINES_FRAMAC_NUMERIC_COMPAT" if repairs else "JSON_LINES", {
            "strict_json_valid": repairs == 0,
            "compatibility_mode": (
                "OCAML_TRAILING_DECIMAL_POINT" if repairs else None
            ),
            "numeric_literals_repaired": repairs,
        }

    assert first_error is not None
    raise ValueError(f"invalid JSON report: {first_error}") from first_error

_CALL_KEYWORDS = {
    "if", "for", "while", "switch", "return", "sizeof", "alignof",
    "_alignof", "typeof", "_generic", "do", "case",
}


def _valid_callee_name(value: str) -> bool:
    name = str(value or "").strip()
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
        return False
    if name.lower() in _CALL_KEYWORDS:
        return False
    # Frama-C statement labels such as s38 are not callees.
    if re.fullmatch(r"s\d+", name, re.IGNORECASE):
        return False
    if re.search(r"_(?:requires|ensures|assigns)(?:_\d+)?$", name, re.IGNORECASE):
        return False
    return True


def _strip_c_strings_and_comments(text: str) -> str:
    # This is only a lexical hint for callee naming; correctness never depends
    # on it.  Remove strings/comments to avoid names appearing in diagnostics.
    text = re.sub(r'/\*.*?\*/', ' ', text, flags=re.DOTALL)
    text = re.sub(r'//[^\n]*', ' ', text)
    text = re.sub(r'"(?:\\.|[^"\\])*"', ' ', text)
    text = re.sub(r"'(?:\\.|[^'\\])*'", ' ', text)
    return text


def _call_names_from_text(text: str) -> List[str]:
    cleaned = _strip_c_strings_and_comments(text)
    result: List[str] = []
    for match in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(", cleaned):
        name = match.group(1)
        if _valid_callee_name(name) and name not in result:
            result.append(name)
    return result


def _source_call_candidates(
    source_map: SourceMap,
    line: Optional[int],
    *,
    allow_window: bool = False,
) -> List[str]:
    if line is None or line < 1:
        return []
    lines = source_map.generated_source.splitlines()
    if not lines:
        return []
    program_line = source_map.generated_program_line(line) or line
    if program_line < 1 or program_line > len(lines):
        return []

    exact_text = lines[program_line - 1]
    exact_candidates = _call_names_from_text(exact_text)
    # A plain function declaration/definition is not a call expression.
    declaration_like = bool(re.match(
        r"^\s*(?:[A-Za-z_][A-Za-z0-9_\s]*\s+)?"
        r"[A-Za-z_][A-Za-z0-9_]*\s*\([^;]*\)\s*(?:\{|$)",
        _strip_c_strings_and_comments(exact_text),
    ))
    if exact_candidates and not declaration_like:
        return exact_candidates
    if not allow_window:
        return []

    lo = max(0, program_line - 3)
    hi = min(len(lines), program_line + 2)
    candidates: List[str] = []
    for candidate_line in range(lo, hi):
        text = lines[candidate_line]
        if re.match(
            r"^\s*(?:[A-Za-z_][A-Za-z0-9_\s]*\s+)?"
            r"[A-Za-z_][A-Za-z0-9_]*\s*\([^;]*\)\s*(?:\{|$)",
            _strip_c_strings_and_comments(text),
        ):
            continue
        for name in _call_names_from_text(text):
            if name not in candidates:
                candidates.append(name)
    return candidates


def _id_callee_candidates(text: str) -> List[str]:
    result: List[str] = []
    for token in str(text or "").split():
        # Ordinary call preconditions have a stable `_call_<callee>...requires`
        # shape.  Strip only the ACSL clause suffix; preserve function-name
        # digits and underscores until source-line evidence disambiguates them.
        match = re.search(r"(?:^|_)call_(?P<tail>[A-Za-z_][A-Za-z0-9_]*)", token)
        if not match:
            continue
        tail = match.group("tail")
        tail = re.sub(r"_requires(?:_\d+)?$", "", tail, flags=re.IGNORECASE)
        if _valid_callee_name(tail) and tail not in result:
            result.append(tail)
    return result


def _parse_callee(text: str, source_map: Optional[SourceMap] = None, line: Optional[int] = None, *, allow_window: bool = False) -> str:
    explicit = re.search(
        r"at\s+call\s+['\"](?P<callee>[A-Za-z_][A-Za-z0-9_]*)['\"]",
        text,
        re.IGNORECASE,
    )
    if explicit and _valid_callee_name(explicit.group("callee")):
        return explicit.group("callee")

    source_candidates = _source_call_candidates(source_map, line, allow_window=allow_window) if source_map is not None else []
    id_candidates = _id_callee_candidates(text)

    # Exact source/identifier agreement has the highest confidence.
    for source_name in source_candidates:
        if source_name in id_candidates:
            return source_name
        if re.search(rf"(?:^|_){re.escape(source_name)}(?:_|$)", text):
            return source_name

    # A single call expression on the goal's source statement is preferable to
    # a synthetic WP suffix such as dead_call_s38.
    if len(source_candidates) == 1:
        return source_candidates[0]

    # Multiple calls on one statement are ambiguous.  Select one only when the
    # WP identifier names it unambiguously; otherwise fail closed with "".
    source_matches = [name for name in source_candidates if name in id_candidates]
    if len(source_matches) == 1:
        return source_matches[0]
    if not source_candidates and len(id_candidates) == 1:
        return id_candidates[0]
    return ""


def goal_from_json(item: Mapping[str, Any], source_map: SourceMap) -> ProofGoal:
    goal_id = _string(item.get("goal") or item.get("goal_id") or item.get("id"))
    property_id = _string(item.get("property") or item.get("property_id"))
    function = _string(item.get("function") or item.get("kf") or item.get("kernel_function"))
    smoke = bool(item.get("smoke", False))
    passed_value = item.get("passed")
    passed = bool(passed_value) if isinstance(passed_value, bool) else False
    verdict_raw = item.get("verdict") or item.get("status") or ""
    verdict = normalize_verdict(verdict_raw, passed_value if isinstance(passed_value, bool) else None)
    if not isinstance(passed_value, bool):
        # Without an explicit smoke-aware `passed` field, fail closed for smoke
        # goals; for ordinary goals a valid verdict remains sufficient.
        passed = (not smoke) and verdict == GoalVerdict.VALID.value

    line = _as_int(item.get("line"))
    description = _string(item.get("description") or item.get("property") or property_id)
    property_text = source_map.generated_property_text(line)
    kind = infer_goal_kind(goal_id, property_id, description, smoke)
    combined_identity = " ".join([goal_id, property_id, description])
    call_related = bool(
        kind == "CALL_PRECONDITION"
        or (
            smoke
            and re.search(r"(?:dead_call|at\s+call)", combined_identity, re.IGNORECASE)
        )
        or re.search(r"at\s+call\s+['\"]", combined_identity, re.IGNORECASE)
    )
    callee = (
        _parse_callee(
            combined_identity,
            source_map,
            line,
            allow_window=False,
        )
        if call_related
        else ""
    )
    return ProofGoal(
        goal_id=goal_id or f"json:{function}:{property_id}:{line}",
        property_id=property_id,
        function=function,
        caller=function,
        callee=callee,
        kind=kind,
        verdict=verdict,
        passed=passed,
        smoke=smoke,
        elementary=True,
        origin="WP_JSON",
        file=_string(item.get("file")),
        line=line,
        column=_as_int(item.get("column")),
        original_line=source_map.semantic_original_line(line),
        property_file=_string(item.get("file")) if property_text else "",
        property_line=line if property_text else None,
        property_text=property_text,
        normalized_property_text=normalize_property_text(property_text),
        source_anchor=source_map.generated_anchor(line),
        original_anchor=source_map.original_anchor(line),
        program_anchor=source_map.generated_program_anchor(line),
        original_program_anchor=source_map.original_program_anchor(line),
        property_anchor=build_property_anchor(property_text),
        local_context=source_map.local_context(line),
        description=description,
        provers=list(item.get("provers") or []),
        proved=_as_int(item.get("proved")),
        raw=dict(item),
    )


def parse_wp_json_report(json_path: Path, source_map: SourceMap) -> Tuple[List[ProofGoal], Dict[str, Any], List[VerificationDiagnostic]]:
    info: Dict[str, Any] = {
        "requested_path": str(json_path),
        "actual_path": None,
        "file_created": False,
        "file_size": 0,
        "sha256": "",
        "parse_status": "NOT_CREATED",
        "encoding": None,
        "top_level_type": None,
        "strict_json_valid": None,
        "compatibility_mode": None,
        "numeric_literals_repaired": 0,
        "repaired_sha256": "",
        "num_raw_wp_goals": 0,
        "num_parsed_wp_goals": 0,
        "num_skipped_wp_goals": 0,
        "errors": [],
    }
    diagnostics: List[VerificationDiagnostic] = []
    candidates = [json_path]
    if json_path.parent.exists():
        candidates.extend(
            path for path in sorted(json_path.parent.glob("*.json")) if path != json_path
        )
    actual = next((path for path in candidates if path.exists() and path.stat().st_size > 0), None)
    if actual is None:
        info["errors"].append("WP JSON report was not created or was empty.")
        return [], info, diagnostics

    info["actual_path"] = str(actual)
    info["file_created"] = True
    try:
        raw_bytes = actual.read_bytes()
    except OSError as error:
        info["parse_status"] = "READ_ERROR"
        info["errors"].append(str(error))
        return [], info, diagnostics
    info["file_size"] = len(raw_bytes)
    info["sha256"] = hashlib.sha256(raw_bytes).hexdigest()
    try:
        text = raw_bytes.decode("utf-8-sig")
    except UnicodeDecodeError:
        text = raw_bytes.decode("utf-8", errors="replace")
    try:
        payload, encoding, decode_info = _decode_json_text(text)
    except ValueError as error:
        info["parse_status"] = "INVALID_JSON"
        info["errors"].append(str(error))
        return [], info, diagnostics

    info["encoding"] = encoding
    info["top_level_type"] = type(payload).__name__
    info.update(decode_info)
    items = _collect_goal_items(payload)
    info["num_raw_wp_goals"] = len(items)
    if not items:
        info["parse_status"] = "UNSUPPORTED_SHAPE"
        info["errors"].append("No proof-goal objects were found in the JSON payload.")
        return [], info, diagnostics

    goals: List[ProofGoal] = []
    for index, item in enumerate(items):
        try:
            goals.append(goal_from_json(item, source_map))
        except Exception as error:  # fail closed but preserve other usable goals
            info["num_skipped_wp_goals"] += 1
            info["errors"].append(f"goal[{index}]: {type(error).__name__}: {error}")
    info["num_parsed_wp_goals"] = len(goals)
    info["parse_status"] = "SUCCESS" if goals and not info["num_skipped_wp_goals"] else "PARTIAL"
    return goals, info, diagnostics


_STATUS_LINE = re.compile(r"^\[\s*(?P<status>[^\]]*?)\s*\]\s*(?P<body>.+?)\s*$")
_FUNCTION_HEADER = re.compile(
    r"^-+\s*Properties\s+of\s+Function\s+['\"](?P<function>[^'\"]+)['\"]",
    re.IGNORECASE,
)
_LOCATION = re.compile(r"\(file\s+(?P<file>.*?),\s*line\s+(?P<line>\d+)\)", re.IGNORECASE)


def _report_passed(status_raw: str, smoke: bool) -> Tuple[str, bool]:
    verdict = normalize_verdict(status_raw)
    normalized = normalize_ws(status_raw).lower()
    if smoke:
        # Report-plugin statuses are consolidated property statuses, not raw WP
        # prover verdicts.  In Frama-C 29, `[Valid] Wp_smoke_*` corresponds to a
        # passed reachability check (as confirmed by `Smoke Tests: n / n`).
        return verdict, normalized in {"valid", "passed", "considered valid"}
    return verdict, verdict == GoalVerdict.VALID.value


def parse_report_text(output: str, source_map: SourceMap) -> Tuple[List[ProofGoal], Dict[str, Any]]:
    properties: List[ProofGoal] = []
    current_function = ""
    in_properties = False
    occurrence: Dict[Tuple[str, str, Optional[int], str], int] = defaultdict(int)

    for raw_line in output.splitlines():
        line = raw_line.strip()
        function_match = _FUNCTION_HEADER.match(line)
        if function_match:
            in_properties = True
            current_function = function_match.group("function").strip()
            continue
        if line.startswith("--- Status Report Summary"):
            break
        if not in_properties:
            continue
        match = _STATUS_LINE.match(line)
        if not match:
            continue
        status_raw = match.group("status").strip()
        body = match.group("body").strip()
        locations = list(_LOCATION.finditer(body))
        target_location = locations[-1] if locations else None
        property_location = locations[0] if len(locations) >= 2 and "instance of" in body.lower() else target_location
        target_line = _as_int(target_location.group("line")) if target_location else None
        target_file = target_location.group("file").strip() if target_location else ""
        property_line = _as_int(property_location.group("line")) if property_location else None
        property_file = property_location.group("file").strip() if property_location else ""
        smoke = "smoke" in body.lower()
        verdict, passed = _report_passed(status_raw, smoke)
        callee = _parse_callee(body)
        property_text = source_map.generated_property_text(property_line)
        kind = infer_goal_kind(body, body, body, smoke)
        program_anchor = source_map.generated_program_anchor(target_line)
        property_anchor = build_property_anchor(property_text)
        key = (current_function, kind, target_line, property_anchor or body)
        occurrence[key] += 1
        goal_id = (
            f"report:{current_function}:{kind}:"
            f"{property_anchor or normalize_ws(body)}:"
            f"{program_anchor}:{occurrence[key]}"
        )
        properties.append(
            ProofGoal(
                goal_id=goal_id,
                property_id=body,
                function=current_function,
                caller=current_function,
                callee=callee,
                kind=kind,
                verdict=verdict,
                passed=passed,
                smoke=smoke,
                elementary=False,
                origin="REPORT_TEXT",
                file=target_file,
                line=target_line,
                original_line=source_map.semantic_original_line(target_line),
                property_file=property_file,
                property_line=property_line,
                property_text=property_text,
                normalized_property_text=normalize_property_text(property_text),
                source_anchor=source_map.generated_anchor(target_line),
                original_anchor=source_map.original_anchor(target_line),
                program_anchor=program_anchor,
                original_program_anchor=source_map.original_program_anchor(target_line),
                property_anchor=property_anchor,
                local_context=source_map.local_context(target_line),
                description=body,
                raw={"report_line": raw_line, "status": status_raw},
            )
        )

    report_summary: Dict[str, int] = {}
    for match in re.finditer(
        r"^\s*(?P<count>\d+)\s+(?P<label>Completely validated|Considered valid|To be validated|Total)\s*$",
        output,
        re.MULTILINE | re.IGNORECASE,
    ):
        key = match.group("label").lower().replace(" ", "_")
        report_summary[key] = int(match.group("count"))

    wp_statistics: Dict[str, Any] = {}
    scheduled = re.search(
        r"^\s*(?:\[wp\]\s*)?(?P<count>\d+)\s+goals?\s+scheduled\s*$",
        output,
        re.MULTILINE | re.IGNORECASE,
    )
    if scheduled:
        # Frama-C's -wp-report-json contains the scheduled elementary goals.
        # The denominator in "Proved goals: x / y" may additionally count
        # kernel/trivial/unreachable goals that are not serialized in this file.
        wp_statistics["scheduled_wp_goals"] = int(scheduled.group("count"))
    proved = re.search(r"Proved goals:\s*(\d+)\s*/\s*(\d+)", output, re.IGNORECASE)
    if proved:
        wp_statistics["proved_goals"] = int(proved.group(1))
        wp_statistics["total_wp_goals"] = int(proved.group(2))
    smoke_stats = re.search(r"Smoke Tests:\s*(\d+)\s*/\s*(\d+)", output, re.IGNORECASE)
    if smoke_stats:
        wp_statistics["passed_smoke_tests"] = int(smoke_stats.group(1))
        wp_statistics["total_smoke_tests"] = int(smoke_stats.group(2))
    for label in ("Timeout", "Unknown", "Failed", "Invalid", "Stepout"):
        match = re.search(rf"^\s*{label}:\s*(\d+)\s*$", output, re.MULTILINE | re.IGNORECASE)
        if match:
            wp_statistics[label.lower()] = int(match.group(1))

    expected_properties = report_summary.get("total")
    property_accounting_complete = (
        expected_properties is not None and expected_properties == len(properties)
    )
    return properties, {
        "report_summary": report_summary,
        "wp_statistics": wp_statistics,
        "num_parsed_report_properties": len(properties),
        "property_accounting_complete": property_accounting_complete,
    }


def _property_keyword(kind: str) -> Optional[str]:
    return {
        "CALL_PRECONDITION": "requires",
        "PRECONDITION": "requires",
        "POSTCONDITION": "ensures",
        "ASSIGNS": "assigns",
        "LOOP_ASSIGNS": "assigns",
        "LOOP_INVARIANT": "invariant",
        "LOOP_INVARIANT_ESTABLISH": "invariant",
        "LOOP_INVARIANT_PRESERVE": "invariant",
    }.get(kind)


def _local_property_ordinal(goal: ProofGoal) -> Optional[int]:
    """Extract the local clause ordinal encoded by a WP elementary-goal ID.

    For example, the third call's clauses are encoded as
    ``call_memcpy_3_requires``, ``..._requires_2``, etc.  The JSON ``property``
    field may instead use a global numbering such as ``memcpy_requires_9``;
    using that global number against a four-clause call group is incorrect.
    """
    keyword = _property_keyword(goal.kind)
    if not keyword:
        return None
    value = goal.goal_id.lower()

    if keyword == "invariant":
        match = re.search(
            r"_invariant(?:_(?P<ordinal>[1-9][0-9]*))?"
            r"_(?:preserved|established|preserve|establish)(?:_part[0-9]+)?$",
            value,
        )
    else:
        match = re.search(
            rf"_{keyword}(?:_(?P<ordinal>[1-9][0-9]*))?"
            r"(?:_(?:part|normal_part|exit_part)[0-9]+)?$",
            value,
        )
    if not match:
        return None
    return int(match.group("ordinal") or "1")


def _copy_report_enrichment(goal: ProofGoal, selected: ProofGoal) -> None:
    if selected.property_text:
        goal.property_text = selected.property_text
        goal.normalized_property_text = selected.normalized_property_text
        goal.property_anchor = selected.property_anchor
        goal.property_file = selected.property_file
        goal.property_line = selected.property_line
    if selected.callee:
        goal.callee = selected.callee
    if selected.program_anchor and not goal.program_anchor:
        goal.program_anchor = selected.program_anchor
    if selected.original_program_anchor and not goal.original_program_anchor:
        goal.original_program_anchor = selected.original_program_anchor
    if selected.original_line is not None and goal.original_line is None:
        goal.original_line = selected.original_line
    if selected.local_context and not goal.local_context:
        goal.local_context = list(selected.local_context)
    goal.raw.setdefault("report_enrichment", selected.to_dict())
    goal.refresh_signatures(force=True)


def enrich_json_goals_from_report(
    goals: Sequence[ProofGoal], properties: Sequence[ProofGoal]
) -> None:
    """Attach concrete Report-property context to authoritative WP goals.

    The relation is not always one-to-one:

    * one ACSL ``assigns`` may be split into many elementary ``partNN`` goals;
    * one loop invariant produces established and preserved goals;
    * one call site may instantiate several distinct ``requires`` clauses.

    This implementation therefore allows deterministic many-to-one enrichment
    and uses the local ordinal in the WP goal ID before any heuristic fallback.
    """
    grouped_goals: Dict[Tuple[str, str, Optional[int]], List[ProofGoal]] = defaultdict(list)
    grouped_props: Dict[Tuple[str, str, Optional[int]], List[ProofGoal]] = defaultdict(list)
    for goal in goals:
        grouped_goals[(goal.function, goal.kind, goal.line)].append(goal)
    for prop in properties:
        grouped_props[(prop.function, prop.kind, prop.line)].append(prop)

    for key, json_group in grouped_goals.items():
        prop_group = grouped_props.get(key, [])
        if not prop_group:
            continue
        ordered_props = sorted(
            prop_group,
            key=lambda item: (
                item.property_line if item.property_line is not None else 10**9,
                item.goal_id,
            ),
        )

        # A single consolidated property may own arbitrarily many elementary
        # split goals. Reuse it for all members of the group.
        if len(ordered_props) == 1:
            for goal in json_group:
                _copy_report_enrichment(goal, ordered_props[0])
            continue

        remaining = list(ordered_props)
        for goal in json_group:
            selected: Optional[ProofGoal] = None

            ordinal = _local_property_ordinal(goal)
            if ordinal is not None and 1 <= ordinal <= len(ordered_props):
                # Do not consume ordinal matches: established/preserved goals of
                # the same invariant legitimately map to the same property.
                selected = ordered_props[ordinal - 1]

            if selected is None and goal.normalized_property_text:
                exact = [
                    prop
                    for prop in ordered_props
                    if prop.normalized_property_text == goal.normalized_property_text
                ]
                if len(exact) == 1:
                    selected = exact[0]

            if selected is None:
                # Conservative deterministic fallback. Prefer same verdict and
                # token overlap, then source order. Consumption is used only in
                # this heuristic branch to avoid mapping every unknown goal to
                # the same first property.
                candidates = remaining or ordered_props
                goal_tokens = set(
                    re.findall(
                        r"[A-Za-z_][A-Za-z0-9_]*",
                        " ".join([goal.goal_id, goal.property_id]).lower(),
                    )
                )
                scored: List[Tuple[int, int, ProofGoal]] = []
                for index, prop in enumerate(candidates):
                    prop_tokens = set(
                        re.findall(
                            r"[A-Za-z_][A-Za-z0-9_]*",
                            " ".join(
                                [
                                    prop.property_id,
                                    prop.normalized_property_text,
                                    prop.description,
                                ]
                            ).lower(),
                        )
                    )
                    score = len(goal_tokens & prop_tokens)
                    if goal.verdict == prop.verdict:
                        score += 3
                    if goal.passed == prop.passed:
                        score += 1
                    scored.append((score, -index, prop))
                if scored:
                    scored.sort(key=lambda item: (item[0], item[1]), reverse=True)
                    selected = scored[0][2]
                    if selected in remaining:
                        remaining.remove(selected)

            if selected is not None:
                _copy_report_enrichment(goal, selected)

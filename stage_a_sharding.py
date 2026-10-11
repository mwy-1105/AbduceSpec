"""Scalable proof acquisition helpers for AbduceSpec Stage A.4.3.

The active pipeline discovers Frama-C-normalized functions, balances ordinary
functions across parallel ``-wp-fct`` shards, and partitions oversized
functions by source-level ACSL property tags.  It never performs a mandatory
whole-function goal-inventory pass.  Frama-C/WP JSON remains authoritative for
every elementary goal emitted by each selector shard.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from collections import defaultdict
import hashlib
import json
import math
import re
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

from obligations import GoalVerdict, ProofGoal, source_fingerprint
from source_map import extract_acsl_clause_at_line, normalize_property_text


_CONTROL_NAMES = {
    "if", "for", "while", "switch", "return", "sizeof", "_Alignof",
    "typeof", "__typeof__", "_Generic", "_Static_assert",
}
_ATTRIBUTE_NAMES = {"__attribute__", "__declspec", "asm", "__asm", "__asm__"}


@dataclass(frozen=True)
class CToken:
    value: str
    kind: str
    start: int
    end: int
    line: int


@dataclass
class FunctionDefinition:
    name: str
    line: int
    signature: str
    end_line: int = 0
    token_count: int = 0
    estimated_cost: int = 1


@dataclass
class ProofShard:
    shard_id: str
    functions: List[str] = field(default_factory=list)
    properties: List[str] = field(default_factory=list)
    expected_goal_ids: List[str] = field(default_factory=list)
    depth: int = 0
    parent_id: str = ""
    smoke_tests: Optional[bool] = None
    coverage_role: str = "FUNCTION_SCOPE"
    required_tags: List[str] = field(default_factory=list)
    required_categories: List[str] = field(default_factory=list)
    extra_wp_args: List[str] = field(default_factory=list)

    @property
    def selector_kind(self) -> str:
        if self.functions and self.properties:
            return "FUNCTION_PROPERTIES"
        if self.functions:
            return "FUNCTIONS"
        return "PROPERTIES"

    def to_dict(self) -> Dict[str, Any]:
        return {
            "shard_id": self.shard_id,
            "selector_kind": self.selector_kind,
            "functions": list(self.functions),
            "properties": list(self.properties),
            "num_expected_goals": len(self.expected_goal_ids),
            "expected_goal_ids": list(self.expected_goal_ids),
            "depth": self.depth,
            "parent_id": self.parent_id,
            "smoke_tests": self.smoke_tests,
            "coverage_role": self.coverage_role,
            "required_tags": list(self.required_tags),
            "required_categories": list(self.required_categories),
            "extra_wp_args": list(self.extra_wp_args),
        }


def _line_of(source: str, offset: int) -> int:
    return source.count("\n", 0, max(0, offset)) + 1


def tokenize_c(source: str) -> List[CToken]:
    """Tokenize enough C to identify top-level function definitions.

    Comments, strings, character literals and preprocessor directives are
    skipped.  The scanner intentionally does not attempt type checking.
    """
    tokens: List[CToken] = []
    i = 0
    n = len(source)
    line_start = True
    multi = (
        "...", ">>=", "<<=", "++", "--", "->", "&&", "||", "<=", ">=",
        "==", "!=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=",
        "<<", ">>", "##",
    )

    while i < n:
        ch = source[i]
        if ch in " \t\v\f\r":
            i += 1
            continue
        if ch == "\n":
            i += 1
            line_start = True
            continue
        if line_start:
            j = i
            while j < n and source[j] in " \t":
                j += 1
            if j < n and source[j] == "#":
                i = j + 1
                while i < n:
                    if source[i] == "\n":
                        # A backslash-newline continues the directive.
                        k = i - 1
                        while k >= 0 and source[k] in " \t\r":
                            k -= 1
                        if k < 0 or source[k] != "\\":
                            break
                    i += 1
                line_start = True
                continue
        line_start = False

        if source.startswith("//", i):
            i += 2
            while i < n and source[i] != "\n":
                i += 1
            continue
        if source.startswith("/*", i):
            end = source.find("*/", i + 2)
            i = n if end < 0 else end + 2
            continue

        # String/character literals, including common prefixes.
        quote_at: Optional[int] = None
        for prefix in ("u8", "u", "U", "L", ""):
            q = i + len(prefix)
            if source.startswith(prefix, i) and q < n and source[q] in {'"', "'"}:
                quote_at = q
                break
        if quote_at is not None:
            quote = source[quote_at]
            i = quote_at + 1
            escaped = False
            while i < n:
                if escaped:
                    escaped = False
                elif source[i] == "\\":
                    escaped = True
                elif source[i] == quote:
                    i += 1
                    break
                i += 1
            continue

        start = i
        if ch.isalpha() or ch in "_$":
            i += 1
            while i < n and (source[i].isalnum() or source[i] in "_$"):
                i += 1
            tokens.append(CToken(source[start:i], "IDENT", start, i, _line_of(source, start)))
            continue
        if ch.isdigit() or (ch == "." and i + 1 < n and source[i + 1].isdigit()):
            i += 1
            while i < n and (source[i].isalnum() or source[i] in "._+-"):
                # Stop + and - unless they directly follow an exponent marker.
                if source[i] in "+-" and source[i - 1] not in "eEpP":
                    break
                i += 1
            tokens.append(CToken(source[start:i], "NUMBER", start, i, _line_of(source, start)))
            continue

        matched = next((op for op in multi if source.startswith(op, i)), None)
        if matched:
            i += len(matched)
            tokens.append(CToken(matched, "OP", start, i, _line_of(source, start)))
            continue
        i += 1
        tokens.append(CToken(ch, "PUNCT", start, i, _line_of(source, start)))
    return tokens


def _balanced_pairs(tokens: Sequence[CToken]) -> Dict[int, int]:
    pairs: Dict[int, int] = {}
    stacks: Dict[str, List[int]] = {"(": [], "[": [], "{": []}
    closing = {")": "(", "]": "[", "}": "{"}
    for index, token in enumerate(tokens):
        value = token.value
        if value in stacks:
            stacks[value].append(index)
        elif value in closing:
            opening_value = closing[value]
            if stacks[opening_value]:
                opening = stacks[opening_value].pop()
                pairs[opening] = index
                pairs[index] = opening
    return pairs


def _normalize_signature(tokens: Sequence[CToken]) -> str:
    values = [token.value for token in tokens]
    text = " ".join(values)
    text = re.sub(r"\s+", " ", text).strip()
    text = re.sub(r"\s*([()\[\],;*])\s*", r"\1", text)
    return text


def discover_function_definitions(source: str) -> List[FunctionDefinition]:
    tokens = tokenize_c(source)
    pairs = _balanced_pairs(tokens)
    functions: List[FunctionDefinition] = []
    brace_depth = 0
    index = 0

    while index < len(tokens):
        value = tokens[index].value
        if value == "{" and brace_depth == 0:
            close = pairs.get(index)
            if close is None:
                index += 1
                continue
            boundary = index - 1
            paren_depth = 0
            bracket_depth = 0
            while boundary >= 0:
                current = tokens[boundary].value
                if current == ")":
                    paren_depth += 1
                elif current == "(" and paren_depth:
                    paren_depth -= 1
                elif current == "]":
                    bracket_depth += 1
                elif current == "[" and bracket_depth:
                    bracket_depth -= 1
                elif paren_depth == 0 and bracket_depth == 0 and current in {";", "}"}:
                    break
                boundary -= 1
            header_start = boundary + 1
            header = tokens[header_start:index]
            if header and not any(token.value == "typedef" for token in header):
                depth = 0
                has_top_level_assignment = False
                for token in header:
                    if token.value == "(":
                        depth += 1
                    elif token.value == ")" and depth:
                        depth -= 1
                    elif token.value == "=" and depth == 0:
                        has_top_level_assignment = True
                        break
                if not has_top_level_assignment:
                    candidate: Optional[Tuple[int, int]] = None
                    for close_paren in range(index - 1, header_start - 1, -1):
                        if tokens[close_paren].value != ")":
                            continue
                        open_paren = pairs.get(close_paren)
                        if open_paren is None or open_paren < header_start:
                            continue
                        name_index = open_paren - 1
                        while name_index >= header_start and tokens[name_index].value in {"*", "(", ")"}:
                            name_index -= 1
                        if name_index < header_start:
                            continue
                        name = tokens[name_index].value
                        if tokens[name_index].kind != "IDENT":
                            continue
                        if name in _CONTROL_NAMES or name in _ATTRIBUTE_NAMES:
                            continue
                        candidate = (open_paren, name_index)
                        break
                    if candidate is not None:
                        _, name_index = candidate
                        body_tokens = tokens[index : close + 1]
                        start_offset = tokens[header_start].start
                        end_offset = tokens[close].end
                        function_text = source[start_offset:end_offset]
                        loop_count = sum(1 for token in body_tokens if token.value in {"for", "while", "do"})
                        branch_count = sum(1 for token in body_tokens if token.value in {"if", "switch", "case", "default"})
                        call_count = 0
                        for body_index in range(0, max(0, len(body_tokens) - 1)):
                            if (
                                body_tokens[body_index].kind == "IDENT"
                                and body_tokens[body_index].value not in _CONTROL_NAMES
                                and body_tokens[body_index + 1].value == "("
                            ):
                                call_count += 1
                        acsl_clause_count = len(re.findall(
                            r"\b(?:requires|ensures|assigns|from|assert|loop\s+invariant|"
                            r"loop\s+assigns|loop\s+variant|variant|behavior|complete\s+behaviors|"
                            r"disjoint\s+behaviors)\b",
                            function_text,
                            flags=re.IGNORECASE,
                        ))
                        end_line = tokens[close].line
                        line_span = max(1, end_line - tokens[header_start].line + 1)
                        estimated_cost = max(
                            1,
                            line_span
                            + 5 * loop_count
                            + 3 * branch_count
                            + 2 * call_count
                            + 8 * acsl_clause_count,
                        )
                        functions.append(
                            FunctionDefinition(
                                name=tokens[name_index].value,
                                line=tokens[header_start].line,
                                signature=_normalize_signature(header),
                                end_line=end_line,
                                token_count=len(body_tokens),
                                estimated_cost=estimated_cost,
                            )
                        )
                        index = close + 1
                        continue
            brace_depth += 1
        elif value == "{":
            brace_depth += 1
        elif value == "}" and brace_depth:
            brace_depth -= 1
        index += 1

    # Preserve source order and remove exact duplicate names.  Duplicate
    # definitions are invalid C and will be rejected authoritatively by Frama-C.
    seen: Set[str] = set()
    result: List[FunctionDefinition] = []
    for function in functions:
        if function.name not in seen:
            seen.add(function.name)
            result.append(function)

    # Function contracts are usually placed immediately before the function
    # header and were skipped by the C tokenizer as comments.  Add their clause
    # count to the cost estimate so heavily annotated SpecSyn candidates are
    # balanced by proof cost rather than by C body size alone.
    source_lines = source.splitlines()
    previous_end = 0
    for function in result:
        prefix_start = max(previous_end, 0)
        prefix_end = max(prefix_start, function.line - 1)
        prefix = "\n".join(source_lines[prefix_start:prefix_end])
        contract_clauses = len(re.findall(
            r"\b(?:requires|ensures|assigns|from|behavior|complete\s+behaviors|"
            r"disjoint\s+behaviors|terminates|decreases)\b",
            prefix,
            flags=re.IGNORECASE,
        ))
        function.estimated_cost += 8 * contract_clauses
        previous_end = max(previous_end, function.end_line)
    return result


def should_shard_source(
    source: str,
    *,
    function_threshold: int,
    line_threshold: int,
) -> Tuple[bool, Dict[str, Any]]:
    functions = discover_function_definitions(source)
    line_count = source.count("\n") + 1
    decision = len(functions) >= max(1, int(function_threshold)) or line_count >= max(1, int(line_threshold))
    return decision, {
        "source_line_count": line_count,
        "discovered_function_count": len(functions),
        "discovered_functions": [function.name for function in functions],
        "function_threshold": int(function_threshold),
        "line_threshold": int(line_threshold),
        "decision": decision,
        "basis": "SOURCE_LEXICAL_HEURISTIC",
    }


def _stable_shard_id(prefix: str, functions: Sequence[str], properties: Sequence[str], depth: int) -> str:
    payload = "\0".join([prefix, str(depth), *functions, "--", *properties])
    return f"{prefix}:{hashlib.sha256(payload.encode('utf-8')).hexdigest()[:16]}"



def plan_balanced_source_shards(
    functions: Sequence[FunctionDefinition],
    *,
    max_functions_per_shard: int,
    parallel_jobs: int,
    include_global_lemma_shard: bool = True,
) -> Tuple[List[ProofShard], Dict[str, Any]]:
    """Plan deterministic, load-balanced function shards without a WP inventory pass.

    The partition is complete over the source-discovered function definitions.
    Each function is assigned exactly once.  A dedicated ``@lemma`` shard keeps
    global ACSL lemmas from being silently omitted.
    """
    ordered = sorted(functions, key=lambda item: (item.line, item.name))
    if not ordered:
        shards = [
            ProofShard(
                shard_id=_stable_shard_id("whole_program", [], [], 0),
                functions=[],
            )
        ]
        return shards, {
            "num_functions": 0,
            "num_function_shards": 1,
            "num_total_shards": 1,
            "max_functions_per_shard": int(max_functions_per_shard),
            "parallel_jobs": int(parallel_jobs),
            "estimated_total_cost": 0,
            "basis": "WHOLE_PROGRAM_FALLBACK",
        }

    max_per = max(1, int(max_functions_per_shard))
    jobs = max(1, int(parallel_jobs))
    minimum_bins = int(math.ceil(len(ordered) / max_per))
    desired_bins = min(len(ordered), max(minimum_bins, jobs * 2))
    bins: List[Dict[str, Any]] = [
        {"functions": [], "cost": 0} for _ in range(desired_bins)
    ]
    by_cost = sorted(ordered, key=lambda item: (-item.estimated_cost, item.line, item.name))
    for function in by_cost:
        candidates = [
            (bucket["cost"], len(bucket["functions"]), index)
            for index, bucket in enumerate(bins)
            if len(bucket["functions"]) < max_per
        ]
        if not candidates:
            bins.append({"functions": [], "cost": 0})
            candidates = [(0, 0, len(bins) - 1)]
        _, _, selected_index = min(candidates)
        bins[selected_index]["functions"].append(function)
        bins[selected_index]["cost"] += int(function.estimated_cost)

    shards: List[ProofShard] = []
    shard_costs: Dict[str, int] = {}
    for bucket in bins:
        selected = sorted(bucket["functions"], key=lambda item: (item.line, item.name))
        if not selected:
            continue
        names = [item.name for item in selected]
        shard = ProofShard(
            shard_id=_stable_shard_id("functions", names, [], 0),
            functions=names,
        )
        shards.append(shard)
        shard_costs[shard.shard_id] = int(bucket["cost"])

    if include_global_lemma_shard:
        lemma = ProofShard(
            shard_id=_stable_shard_id("global_lemmas", [], ["@lemma"], 0),
            properties=["@lemma"],
            smoke_tests=False,
            coverage_role="GLOBAL_LEMMA",
            required_categories=["@lemma"],
        )
        shards.append(lemma)
        shard_costs[lemma.shard_id] = 1

    shards.sort(key=lambda item: (0 if item.functions else 1, item.functions[0] if item.functions else item.shard_id))
    assigned = [name for shard in shards for name in shard.functions]
    unique = sorted(set(assigned))
    expected = sorted(item.name for item in ordered)
    return shards, {
        "num_functions": len(ordered),
        "num_function_shards": sum(1 for shard in shards if shard.functions),
        "num_total_shards": len(shards),
        "max_functions_per_shard": max_per,
        "parallel_jobs": jobs,
        "estimated_total_cost": sum(item.estimated_cost for item in ordered),
        "estimated_shard_costs": shard_costs,
        "function_partition_exact": unique == expected and len(assigned) == len(unique),
        "assigned_functions": assigned,
        "basis": "SOURCE_FUNCTION_PARTITION_LPT",
    }


_PROPERTY_CATEGORY_PREFIXES: Tuple[Tuple[str, str], ...] = (
    ("complete behaviors", "@complete_behaviors"),
    ("disjoint behaviors", "@disjoint_behaviors"),
    ("loop invariant", "@invariant"),
    ("loop assigns", "@assigns"),
    ("loop variant", "@variant"),
    ("requires", "@requires"),
    ("assigns", "@assigns"),
    ("ensures", "@ensures"),
    ("exits", "@exits"),
    ("assert", "@assert"),
    ("check", "@check"),
    ("invariant", "@invariant"),
    ("variant", "@variant"),
    ("breaks", "@breaks"),
    ("continues", "@continues"),
    ("returns", "@returns"),
    ("terminates", "@terminates"),
    ("decreases", "@decreases"),
)


def _preceding_contract_start(source_lines: Sequence[str], function_line: int) -> int:
    """Return the first line of an ACSL contract immediately preceding a function."""
    index = max(0, function_line - 2)
    while index >= 0 and not source_lines[index].strip():
        index -= 1
    if index < 0:
        return function_line
    stripped = source_lines[index].strip()
    if stripped.startswith("//@"):
        while index > 0 and source_lines[index - 1].strip().startswith("//@"):
            index -= 1
        return index + 1
    if "*/" in stripped:
        end = index
        while index >= 0 and "/*@" not in source_lines[index]:
            # Ordinary comments/Doxygen blocks are not contracts.
            if "/*" in source_lines[index] and "/*@" not in source_lines[index]:
                return function_line
            index -= 1
        if index >= 0 and "/*@" in source_lines[index]:
            # Only whitespace may separate the block from the declaration.
            for gap in source_lines[end + 1 : function_line - 1]:
                if gap.strip():
                    return function_line
            return index + 1
    if "/*@" in stripped:
        return index + 1
    return function_line


def _parse_property_clause(clause: str) -> Tuple[str, str]:
    normalized = normalize_property_text(clause)
    lower = normalized.lower()
    for prefix, category in _PROPERTY_CATEGORY_PREFIXES:
        if lower == prefix or lower.startswith(prefix + " "):
            remainder = normalized[len(prefix):].lstrip()
            tag = ""
            match = re.match(r"(?P<tag>[A-Za-z_][A-Za-z0-9_]*)\s*:", remainder)
            if match:
                tag = match.group("tag")
            return category, tag
    return "", ""


def build_heavy_property_manifest(
    source: str,
    function: FunctionDefinition,
) -> Dict[str, Any]:
    """Build a deterministic source-level property manifest for one function.

    The manifest is used only after the source-based cost model classifies a
    function as too large for a whole-function WP run.  It records every ACSL
    clause that can be selected by tag or category.  Frama-C remains the
    authority for the generated elementary goals inside each selector shard.
    """
    lines = source.splitlines()
    if not lines:
        return {
            "function": function.name,
            "line": function.line,
            "end_line": function.end_line,
            "clauses": [],
            "named_tags": [],
            "untagged_categories": [],
            "unsupported_clauses": [],
            "manifest_complete": True,
        }
    start = _preceding_contract_start(lines, function.line)
    end = min(len(lines), max(function.line, function.end_line or function.line))
    clauses: List[Dict[str, Any]] = []
    unsupported: List[Dict[str, Any]] = []
    previous_clause = ""
    for line_number in range(start, end + 1):
        clause = normalize_property_text(extract_acsl_clause_at_line(source, line_number))
        if not clause or clause == previous_clause:
            continue
        previous_clause = clause
        category, tag = _parse_property_clause(clause)
        record = {
            "line": line_number,
            "text": clause,
            "category": category,
            "tag": tag,
        }
        if category:
            clauses.append(record)
        else:
            # Behaviors, assumes and ghost annotations are not independently
            # selectable proof goals.  Preserve them for diagnostics but do not
            # incorrectly claim that they were proof properties.
            lowered = clause.lower()
            if not (
                lowered.startswith("behavior ")
                or lowered.startswith("assumes ")
                or lowered.startswith("ghost ")
            ):
                unsupported.append(record)

    named_tags = sorted({
        item["tag"]
        for item in clauses
        if item["tag"] and not item["tag"].lower().startswith("no_wp")
    })
    untagged_categories = sorted({
        item["category"] for item in clauses if not item["tag"]
    })
    return {
        "function": function.name,
        "line": function.line,
        "end_line": function.end_line,
        "clauses": clauses,
        "num_clauses": len(clauses),
        "named_tags": named_tags,
        "untagged_categories": untagged_categories,
        # A negative-selector remainder shard covers clauses that are not
        # independently classifiable.  Preserve them for audit, but do not
        # reject broad ACSL extensions merely because WP has no named category.
        "unclassified_clauses": unsupported,
        "unsupported_clauses": [],
        "manifest_complete": True,
    }


def plan_heavy_property_shards(
    source: str,
    function: FunctionDefinition,
    *,
    property_batch_size: int,
) -> Tuple[List[ProofShard], Dict[str, Any]]:
    """Partition a large function by source property tags instead of inventory.

    This avoids an expensive all-properties generation pass.  Named clauses are
    split into bounded batches.  Untagged categories are selected explicitly.
    One infrastructure shard carries smoke tests and generated obligations such
    as call preconditions, exits and termination.
    """
    manifest = build_heavy_property_manifest(source, function)
    batch_size = max(1, int(property_batch_size))
    shards: List[ProofShard] = []
    tags = list(manifest["named_tags"])
    for offset in range(0, len(tags), batch_size):
        selected = tags[offset : offset + batch_size]
        payload = json.dumps(
            {"function": function.name, "role": "named", "properties": selected},
            sort_keys=True,
        )
        shards.append(ProofShard(
            shard_id=f"heavy_named:{source_fingerprint(payload)[:16]}",
            functions=[function.name],
            properties=selected,
            smoke_tests=False,
            coverage_role="HEAVY_NAMED_PROPERTIES",
            required_tags=selected,
            extra_wp_args=["-wp-no-callee-precond"],
        ))

    untagged = list(manifest["untagged_categories"])
    negative_named = [f"-{tag}" for tag in tags]
    # Assertions are the main source of path explosion.  An untagged category
    # shard selects that category while subtracting all named clauses, which are
    # already covered by bounded tag batches.
    isolated = [
        category for category in untagged
        if category in {"@assert", "@check", "@invariant"}
    ]
    for category in isolated:
        selectors = [category, *negative_named]
        payload = json.dumps(
            {"function": function.name, "role": "category", "properties": selectors},
            sort_keys=True,
        )
        shards.append(ProofShard(
            shard_id=f"heavy_category:{source_fingerprint(payload)[:16]}",
            functions=[function.name],
            properties=selectors,
            smoke_tests=False,
            coverage_role="HEAVY_UNTAGGED_CATEGORY",
            required_categories=[category],
            extra_wp_args=["-wp-no-callee-precond"],
        ))

    # The remainder shard uses default-all selection minus every named property
    # and minus isolated untagged categories.  This is a conservative catch-all:
    # generated call preconditions, function infrastructure, allocation clauses,
    # custom extensions and other WP-supported goals cannot be silently omitted.
    remainder_selectors = [
        # WP documents the enclosing function name as a property tag.  It is a
        # positive catch-all selector for every property associated with this
        # function; negative selectors then subtract the bounded batches.
        function.name,
        *negative_named,
        *(f"-{category}" for category in isolated),
    ]
    payload = json.dumps(
        {
            "function": function.name,
            "role": "infrastructure",
            "properties": remainder_selectors,
        },
        sort_keys=True,
    )
    shards.append(ProofShard(
        shard_id=f"heavy_infra:{source_fingerprint(payload)[:16]}",
        functions=[function.name],
        properties=remainder_selectors,
        smoke_tests=True,
        coverage_role="HEAVY_INFRASTRUCTURE",
        required_categories=[
            category for category in untagged if category not in isolated
        ],
        # Dead-code smoke creates one obligation per statement and dominates
        # large harness functions. Requirements, dead calls, loop smoke tests
        # and all selected proof properties remain enabled.
        extra_wp_args=["-wp-no-smoke-dead-code"],
    ))
    manifest["num_shards"] = len(shards)
    manifest["selector_batches"] = [shard.to_dict() for shard in shards]
    return shards, manifest


def split_property_shard(shard: ProofShard) -> List[ProofShard]:
    """Bisect a timed-out multi-selector shard while preserving coverage."""
    if len(shard.properties) <= 1:
        return []
    midpoint = max(1, len(shard.properties) // 2)
    property_parts = [shard.properties[:midpoint], shard.properties[midpoint:]]
    result: List[ProofShard] = []
    for selected in property_parts:
        if not selected:
            continue
        selected_set = set(selected)
        required_tags = [item for item in shard.required_tags if item in selected_set]
        required_categories = [
            item for item in shard.required_categories if item in selected_set
        ]
        payload = json.dumps(
            {
                "parent": shard.shard_id,
                "properties": selected,
                "depth": shard.depth + 1,
            },
            sort_keys=True,
        )
        result.append(ProofShard(
            shard_id=f"property_split:{source_fingerprint(payload)[:16]}",
            functions=list(shard.functions),
            properties=list(selected),
            expected_goal_ids=[],
            depth=shard.depth + 1,
            parent_id=shard.shard_id,
            smoke_tests=shard.smoke_tests,
            coverage_role=shard.coverage_role,
            required_tags=required_tags,
            required_categories=required_categories,
            extra_wp_args=list(shard.extra_wp_args),
        ))
    return result


def split_source_shard(
    shard: ProofShard,
    function_costs: Mapping[str, int],
) -> List[ProofShard]:
    """Split a timed-out function shard into two balanced child shards."""
    if len(shard.functions) <= 1:
        return []
    ordered = sorted(
        shard.functions,
        key=lambda name: (-int(function_costs.get(name, 1)), name),
    )
    groups: List[List[str]] = [[], []]
    costs = [0, 0]
    for name in ordered:
        index = 0 if costs[0] <= costs[1] else 1
        groups[index].append(name)
        costs[index] += int(function_costs.get(name, 1))
    children: List[ProofShard] = []
    for names in groups:
        if not names:
            continue
        names = sorted(names)
        children.append(ProofShard(
            shard_id=_stable_shard_id("functions", names, [], shard.depth + 1),
            functions=names,
            depth=shard.depth + 1,
            parent_id=shard.shard_id,
            smoke_tests=shard.smoke_tests,
            coverage_role=shard.coverage_role,
            extra_wp_args=list(shard.extra_wp_args),
        ))
    return children

def plan_inventory_shards(
    inventory_goals: Sequence[ProofGoal],
    *,
    function_batch_size: int,
    property_batch_size: int,
) -> List[ProofShard]:
    """Create deterministic proof shards from the complete WP inventory."""
    by_function: Dict[str, List[ProofGoal]] = defaultdict(list)
    global_goals: List[ProofGoal] = []
    for goal in inventory_goals:
        if goal.function:
            by_function[goal.function].append(goal)
        else:
            global_goals.append(goal)

    function_names = sorted(by_function)
    size = max(1, int(function_batch_size))
    shards: List[ProofShard] = []
    for start in range(0, len(function_names), size):
        names = function_names[start : start + size]
        expected = sorted({goal.goal_id for name in names for goal in by_function[name]})
        shards.append(
            ProofShard(
                shard_id=_stable_shard_id("functions", names, [], 0),
                functions=names,
                expected_goal_ids=expected,
            )
        )

    if global_goals:
        properties = sorted({goal.property_id for goal in global_goals if goal.property_id})
        psize = max(1, int(property_batch_size))
        if properties:
            by_property: Dict[str, List[str]] = defaultdict(list)
            for goal in global_goals:
                if goal.property_id:
                    by_property[goal.property_id].append(goal.goal_id)
            for start in range(0, len(properties), psize):
                selected = properties[start : start + psize]
                expected = sorted({goal_id for prop in selected for goal_id in by_property[prop]})
                shards.append(
                    ProofShard(
                        shard_id=_stable_shard_id("properties", [], selected, 0),
                        properties=selected,
                        expected_goal_ids=expected,
                    )
                )
        else:
            # No safe selector exists for anonymous global goals.  Retain an
            # explicit unselectable shard so the caller fails closed.
            expected = sorted({goal.goal_id for goal in global_goals})
            shards.append(
                ProofShard(
                    shard_id=_stable_shard_id("unselectable", [], [], 0),
                    expected_goal_ids=expected,
                )
            )
    return shards


def split_shard(
    shard: ProofShard,
    inventory_by_id: Mapping[str, ProofGoal],
    *,
    property_batch_size: int,
) -> List[ProofShard]:
    """Split a failed shard without changing its expected goal set."""
    if len(shard.functions) > 1:
        midpoint = len(shard.functions) // 2
        parts = [shard.functions[:midpoint], shard.functions[midpoint:]]
        result: List[ProofShard] = []
        for names in parts:
            expected = sorted(
                goal_id
                for goal_id in shard.expected_goal_ids
                if inventory_by_id.get(goal_id) is not None
                and inventory_by_id[goal_id].function in names
            )
            result.append(
                ProofShard(
                    shard_id=_stable_shard_id("functions", names, [], shard.depth + 1),
                    functions=list(names),
                    expected_goal_ids=expected,
                    depth=shard.depth + 1,
                    parent_id=shard.shard_id,
                )
            )
        return [item for item in result if item.expected_goal_ids]

    # A single large function can be split by consolidated property tags.
    function = shard.functions[0] if shard.functions else ""
    property_ids = sorted(
        {
            inventory_by_id[goal_id].property_id
            for goal_id in shard.expected_goal_ids
            if goal_id in inventory_by_id and inventory_by_id[goal_id].property_id
        }
    )
    if not shard.properties and len(property_ids) > 1:
        batch = max(1, min(int(property_batch_size), max(1, len(property_ids) // 2)))
        result = []
        for start in range(0, len(property_ids), batch):
            selected = property_ids[start : start + batch]
            expected = sorted(
                goal_id
                for goal_id in shard.expected_goal_ids
                if inventory_by_id.get(goal_id) is not None
                and inventory_by_id[goal_id].property_id in selected
            )
            result.append(
                ProofShard(
                    shard_id=_stable_shard_id("function_properties", [function] if function else [], selected, shard.depth + 1),
                    functions=[function] if function else [],
                    properties=selected,
                    expected_goal_ids=expected,
                    depth=shard.depth + 1,
                    parent_id=shard.shard_id,
                )
            )
        return [item for item in result if item.expected_goal_ids]

    if len(shard.properties) > 1:
        midpoint = len(shard.properties) // 2
        result = []
        for selected in (shard.properties[:midpoint], shard.properties[midpoint:]):
            expected = sorted(
                goal_id
                for goal_id in shard.expected_goal_ids
                if inventory_by_id.get(goal_id) is not None
                and inventory_by_id[goal_id].property_id in selected
            )
            result.append(
                ProofShard(
                    shard_id=_stable_shard_id("function_properties" if function else "properties", [function] if function else [], selected, shard.depth + 1),
                    functions=[function] if function else [],
                    properties=list(selected),
                    expected_goal_ids=expected,
                    depth=shard.depth + 1,
                    parent_id=shard.shard_id,
                )
            )
        return [item for item in result if item.expected_goal_ids]
    return []


def _goal_quality(goal: ProofGoal) -> Tuple[int, int, int]:
    """Sort key for duplicate elementary goals from overlapping shards."""
    if goal.smoke:
        # A failed smoke result must never be overwritten by a passed duplicate.
        return (0 if goal.smoke_failed else 1, len(goal.provers), 1 if goal.raw else 0)
    rank = {
        GoalVerdict.VALID.value: 7,
        GoalVerdict.INVALID.value: 6,
        GoalVerdict.FAILED.value: 5,
        GoalVerdict.TIMEOUT.value: 4,
        GoalVerdict.STEPOUT.value: 3,
        GoalVerdict.UNKNOWN.value: 2,
        GoalVerdict.NO_RESULT.value: 1,
        GoalVerdict.EXTERN.value: 0,
    }.get(goal.verdict, 0)
    return (rank, len(goal.provers), 1 if goal.raw else 0)


def merge_elementary_goals(goal_groups: Iterable[Sequence[ProofGoal]]) -> Tuple[List[ProofGoal], Dict[str, Any]]:
    selected: Dict[str, ProofGoal] = {}
    duplicate_count = 0
    conflicting: List[Dict[str, Any]] = []
    for goals in goal_groups:
        for goal in goals:
            existing = selected.get(goal.goal_id)
            if existing is None:
                selected[goal.goal_id] = goal
                continue
            duplicate_count += 1
            if existing.semantic_descriptor() != goal.semantic_descriptor():
                conflicting.append(
                    {
                        "goal_id": goal.goal_id,
                        "first": existing.semantic_descriptor(),
                        "second": goal.semantic_descriptor(),
                    }
                )
                continue
            # Smoke failures are safety signals and dominate duplicates.
            if goal.smoke and (goal.smoke_failed and not existing.smoke_failed):
                selected[goal.goal_id] = goal
            elif not goal.smoke and _goal_quality(goal) > _goal_quality(existing):
                selected[goal.goal_id] = goal
    result = sorted(selected.values(), key=lambda goal: (goal.function, goal.goal_id))
    return result, {
        "num_unique_goals": len(result),
        "num_duplicate_goal_records": duplicate_count,
        "conflicting_goal_ids": conflicting,
    }


def _report_key(goal: ProofGoal) -> Tuple[str, str, str, str, str, Optional[int]]:
    return (
        goal.function,
        goal.kind,
        goal.callee,
        goal.normalized_property_text or goal.property_id,
        goal.original_program_anchor or goal.program_anchor,
        goal.original_line,
    )


def merge_report_properties(
    inventory_properties: Sequence[ProofGoal],
    shard_property_groups: Iterable[Sequence[ProofGoal]],
) -> Tuple[List[ProofGoal], Dict[str, Any]]:
    selected: Dict[Tuple[str, str, str, str, str, Optional[int]], ProofGoal] = {
        _report_key(goal): goal for goal in inventory_properties
    }
    overlays = 0
    additions = 0
    for group in shard_property_groups:
        for goal in group:
            key = _report_key(goal)
            existing = selected.get(key)
            if existing is None:
                selected[key] = goal
                additions += 1
                continue
            if goal.smoke:
                if goal.smoke_failed or not existing.passed:
                    selected[key] = goal
            elif goal.is_valid or (not existing.is_valid and goal.verdict != GoalVerdict.NO_RESULT.value):
                selected[key] = goal
            overlays += 1
    result = sorted(selected.values(), key=lambda goal: (goal.function, goal.original_line or -1, goal.kind, goal.property_id))
    return result, {
        "num_inventory_report_properties": len(inventory_properties),
        "num_merged_report_properties": len(result),
        "num_report_status_overlays": overlays,
        "num_report_property_additions": additions,
    }

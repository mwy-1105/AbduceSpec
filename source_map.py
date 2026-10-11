"""Source-location and semantic-anchor utilities for AbduceSpec Stage A.

The mapping is deliberately conservative.  Exact C lines are aligned by a
sequence matcher; inserted ACSL clauses are anchored by their normalized clause
text and by the nearest surrounding C statement.  Later synthesis stages should
use these semantic anchors instead of raw generated line numbers.
"""
from __future__ import annotations

from dataclasses import dataclass
from difflib import SequenceMatcher
from functools import lru_cache
import hashlib
import re
from typing import Dict, List, Optional, Tuple


_ACSL_KEYWORDS = (
    "requires",
    "ensures",
    "assigns",
    "assumes",
    "assert",
    "check",
    "loop invariant",
    "loop assigns",
    "loop variant",
    "invariant",
    "decreases",
    "variant",
    "complete behaviors",
    "disjoint behaviors",
)


def _strip_inline_comments(line: str) -> str:
    # Preserve ACSL line annotations; remove ordinary C++ comments only.
    marker = line.find("//")
    if marker >= 0 and not line[marker:].startswith("//@"):
        return line[:marker]
    return line


def normalize_source_line(line: str) -> str:
    text = _strip_inline_comments(line).strip()
    return re.sub(r"\s+", " ", text)


def _canonical_source_text(source: str) -> str:
    """Normalize only transport-level differences for identity mapping.

    This deliberately does not normalize C tokens or comments.  Two sources are
    considered identical only when they differ by UTF-8 BOM or newline style.
    """
    return source.lstrip("\ufeff").replace("\r\n", "\n").replace("\r", "\n")


def normalize_property_text(text: str) -> str:
    value = text.replace("/*@", " ").replace("*/", " ").replace("//@", " ")
    value = re.sub(r"^\s*\*", "", value, flags=re.MULTILINE)
    value = re.sub(r"\s+", " ", value).strip()
    if value.endswith(";"):
        value = value[:-1].rstrip()
    return value


def anchor_core(anchor: str) -> str:
    return str(anchor or "").rsplit("#", 1)[0].strip()


def is_acsl_or_comment_line(line: str, in_block: bool = False) -> Tuple[bool, bool]:
    stripped = line.strip()
    if in_block:
        return True, "*/" not in stripped
    if stripped.startswith("/*@"):
        return True, "*/" not in stripped
    if stripped.startswith("//@"):
        return True, False
    if stripped.startswith("/*") or stripped.startswith("*") or stripped.startswith("//"):
        return True, "*/" not in stripped and stripped.startswith("/*")
    return False, False


def build_local_context(source: str, line: Optional[int], radius: int = 2) -> List[str]:
    if line is None or line < 1:
        return []
    lines = source.splitlines()
    if line > len(lines):
        return []
    start = max(1, line - radius)
    end = min(len(lines), line + radius)
    return [f"{index}: {lines[index - 1]}" for index in range(start, end + 1)]


def build_line_anchor(source: str, line: Optional[int], radius: int = 2) -> str:
    if line is None or line < 1:
        return ""
    lines = source.splitlines()
    if line > len(lines):
        return ""
    normalized: List[str] = []
    for index in range(max(0, line - 1 - radius), min(len(lines), line + radius)):
        text = normalize_source_line(lines[index])
        if text:
            normalized.append(text)
    if not normalized:
        return ""
    digest = hashlib.sha256("\n".join(normalized).encode("utf-8")).hexdigest()[:16]
    target = normalize_source_line(lines[line - 1])
    return f"{target}#{digest}" if target else digest


@lru_cache(maxsize=16)
def _acsl_clause_line_map(source: str) -> Dict[int, str]:
    """Build a source-line to containing ACSL clause map in one pass."""
    lines = source.splitlines()
    result: Dict[int, str] = {}
    index = 1
    while index <= len(lines):
        raw = lines[index - 1]
        stripped = raw.strip()
        if stripped.startswith("//@"):
            clause = normalize_property_text(stripped)
            if clause:
                result[index] = clause
            index += 1
            continue
        marker = raw.find("/*@")
        if marker < 0:
            index += 1
            continue
        start_line = index
        block_lines: List[Tuple[int, str]] = []
        current = index
        while current <= len(lines):
            text = lines[current - 1]
            if current == start_line:
                text = text[text.find("/*@") + 3 :]
            if "*/" in text:
                text = text[: text.find("*/")]
                block_lines.append((current, re.sub(r"^\s*\*\s?", "", text)))
                break
            block_lines.append((current, re.sub(r"^\s*\*\s?", "", text)))
            current += 1
        if not block_lines:
            index += 1
            continue

        statements: List[Tuple[int, int, str]] = []
        buffer: List[str] = []
        statement_start = block_lines[0][0]
        paren = bracket = brace = 0
        quote: Optional[str] = None
        escaped = False
        for source_line, text in block_lines:
            if not buffer:
                statement_start = source_line
            for char in text:
                buffer.append(char)
                if quote:
                    if escaped:
                        escaped = False
                    elif char == "\\":
                        escaped = True
                    elif char == quote:
                        quote = None
                    continue
                if char in {'"', "'"}:
                    quote = char
                elif char == "(":
                    paren += 1
                elif char == ")" and paren:
                    paren -= 1
                elif char == "[":
                    bracket += 1
                elif char == "]" and bracket:
                    bracket -= 1
                elif char == "{":
                    brace += 1
                elif char == "}" and brace:
                    brace -= 1
                elif char == ";" and paren == bracket == brace == 0:
                    statements.append((statement_start, source_line, "".join(buffer)))
                    buffer = []
            buffer.append("\n")
        if buffer and "".join(buffer).strip():
            statements.append((statement_start, block_lines[-1][0], "".join(buffer)))

        for statement_start, statement_end, text in statements:
            normalized = normalize_property_text(text)
            keyword_positions = [
                normalized.lower().find(keyword)
                for keyword in _ACSL_KEYWORDS
                if normalized.lower().find(keyword) >= 0
            ]
            if keyword_positions:
                normalized = normalized[min(keyword_positions) :]
            if normalized:
                for source_line in range(statement_start, statement_end + 1):
                    result.setdefault(source_line, normalized)
        index = max(index + 1, block_lines[-1][0] + 1)
    return result


def _line_is_inside_acsl(lines: List[str], line: int) -> bool:
    """Return whether *line* is physically inside an ACSL annotation.

    This is deliberately independent of whether the line contains a complete
    semicolon-terminated clause.  Behavior labels and continuation lines are
    still annotation lines and must never be treated as C program statements.
    """
    if line < 1 or line > len(lines):
        return False
    in_block = False
    for index, raw in enumerate(lines, start=1):
        stripped = raw.strip()
        if in_block:
            if index == line:
                return True
            if "*/" in stripped:
                in_block = False
            continue
        if "/*@" in stripped:
            if index == line:
                return True
            suffix = stripped[stripped.find("/*@") + 3 :]
            if "*/" not in suffix:
                in_block = True
            continue
        if index == line:
            return stripped.startswith("//@")
    return False


def extract_acsl_clause_at_line(source: str, line: Optional[int]) -> str:
    if line is None or line < 1:
        return ""
    return _acsl_clause_line_map(source).get(int(line), "")


def _previous_usable_program_line(
    source: str, line: int, max_distance: int = 80
) -> Optional[int]:
    lines = source.splitlines()
    lower = max(1, line - max_distance)
    for candidate in range(min(line - 1, len(lines)), lower - 1, -1):
        raw = lines[candidate - 1]
        stripped = raw.strip()
        if not stripped or stripped.startswith("#"):
            continue
        ignored, _ = is_acsl_or_comment_line(raw, False)
        if not ignored and not _line_is_inside_acsl(lines, candidate):
            return candidate
    return None


def _next_usable_program_line(
    source: str, line: int, max_distance: int = 120
) -> Optional[int]:
    lines = source.splitlines()
    upper = min(len(lines), line + max_distance)
    for candidate in range(max(1, line + 1), upper + 1):
        raw = lines[candidate - 1]
        stripped = raw.strip()
        if not stripped or stripped.startswith("#"):
            continue
        ignored, _ = is_acsl_or_comment_line(raw, False)
        if not ignored and not _line_is_inside_acsl(lines, candidate):
            return candidate
    return None


def _enclosing_acsl_end(source: str, line: int) -> int:
    lines = source.splitlines()
    if line < 1 or line > len(lines):
        return line
    stripped = lines[line - 1].strip()
    if stripped.startswith("//@"):
        return line
    if not _line_is_inside_acsl(lines, line):
        return line
    for candidate in range(line, len(lines) + 1):
        if "*/" in lines[candidate - 1]:
            return candidate
    return len(lines)


def associated_program_line(
    source: str, line: Optional[int]
) -> Optional[int]:
    """Resolve an ACSL property line to the C construct it specifies.

    Function/statement contracts and loop annotations precede their associated
    C construct.  Statement assertions denote the program point after the
    preceding statement, so they preferentially anchor backwards.  Unknown
    annotation forms fall back to the nearest non-annotation C line.
    """
    if line is None or line < 1:
        return None
    clause = normalize_property_text(extract_acsl_clause_at_line(source, line))
    if not clause:
        return nearest_program_line(source, line)
    lower = clause.lower()
    if lower.startswith(("assert ", "check ")):
        previous = _previous_usable_program_line(source, line)
        return previous if previous is not None else _next_usable_program_line(source, line)
    if lower.startswith(("loop invariant ", "loop assigns ", "loop variant ")):
        end = _enclosing_acsl_end(source, line)
        following = _next_usable_program_line(source, end)
        return following if following is not None else _previous_usable_program_line(source, line)
    if lower.startswith((
        "requires ", "ensures ", "assigns ", "terminates ", "decreases ",
        "complete behaviors", "disjoint behaviors", "behavior ", "assumes ",
        "exits ", "breaks ", "continues ", "returns ",
    )):
        end = _enclosing_acsl_end(source, line)
        following = _next_usable_program_line(source, end)
        return following if following is not None else _previous_usable_program_line(source, line)
    return nearest_program_line(source, line)


def nearest_program_line(source: str, line: Optional[int], max_distance: int = 40) -> Optional[int]:
    if line is None or line < 1:
        return None
    lines = source.splitlines()
    if not lines:
        return None
    line = min(line, len(lines))

    def usable(candidate: int) -> bool:
        if candidate < 1 or candidate > len(lines):
            return False
        raw = lines[candidate - 1]
        stripped = raw.strip()
        if not stripped or stripped.startswith("#"):
            return False
        ignored, _ = is_acsl_or_comment_line(raw, False)
        return not ignored and not _line_is_inside_acsl(lines, candidate)

    if usable(line):
        return line
    # Contracts normally precede their C construct, so prefer following lines at
    # equal distance.  Assertions inside a body still resolve to the nearest
    # preceding/following C statement.
    for distance in range(1, max_distance + 1):
        after = line + distance
        before = line - distance
        if usable(after):
            return after
        if usable(before):
            return before
    return None


def build_property_anchor(property_text: str) -> str:
    normalized = normalize_property_text(property_text)
    if not normalized:
        return ""
    digest = hashlib.sha256(normalized.encode("utf-8")).hexdigest()[:16]
    return f"{normalized}#{digest}"


@dataclass
class SourceMap:
    """Map generated C/ACSL lines back to a supplied original C source."""

    original_source: str
    generated_source: str
    generated_to_original: Dict[int, int]

    @classmethod
    def identity(cls, source: str) -> "SourceMap":
        count = len(source.splitlines())
        return cls(source, source, {line: line for line in range(1, count + 1)})

    @classmethod
    def from_sources(cls, original_source: str, generated_source: str) -> "SourceMap":
        # Avoid heuristic drift when the validated input is itself the original
        # source.  This fixes assertion lines being mapped to neighbouring C
        # statements merely because ACSL/comment lines are ignored by the LCS.
        if _canonical_source_text(original_source) == _canonical_source_text(generated_source):
            count = len(generated_source.splitlines())
            return cls(
                original_source,
                generated_source,
                {line: line for line in range(1, count + 1)},
            )

        original_lines = original_source.splitlines()
        generated_lines = generated_source.splitlines()

        original_tokens: List[str] = []
        original_positions: List[int] = []
        block = False
        for index, line in enumerate(original_lines, start=1):
            ignored, block = is_acsl_or_comment_line(line, block)
            token = normalize_source_line(line)
            if ignored or not token:
                continue
            original_tokens.append(token)
            original_positions.append(index)

        generated_tokens: List[str] = []
        generated_positions: List[int] = []
        block = False
        for index, line in enumerate(generated_lines, start=1):
            ignored, block = is_acsl_or_comment_line(line, block)
            token = normalize_source_line(line)
            if ignored or not token:
                continue
            generated_tokens.append(token)
            generated_positions.append(index)

        mapping: Dict[int, int] = {}
        matcher = SequenceMatcher(a=original_tokens, b=generated_tokens, autojunk=False)
        for match in matcher.get_matching_blocks():
            for offset in range(match.size):
                mapping[generated_positions[match.b + offset]] = original_positions[match.a + offset]

        # Annotation lines inherit only a nearby program location by default.
        mapped_generated = sorted(mapping)
        for generated_line in range(1, len(generated_lines) + 1):
            if generated_line in mapping:
                continue
            nearest: Optional[Tuple[int, int]] = None
            for candidate in mapped_generated:
                distance = abs(candidate - generated_line)
                if nearest is None or distance < nearest[0]:
                    nearest = (distance, candidate)
            if nearest is not None and nearest[0] <= 12:
                mapping[generated_line] = mapping[nearest[1]]

        # Preserve pre-existing assertions/contracts when their normalized clause
        # text is unique in both sources. Inserted clauses remain anchored to the
        # corresponding C construct. This avoids mapping an unchanged assertion
        # to the preceding assignment or following brace.
        def property_occurrences(source: str) -> Dict[str, List[int]]:
            occurrences: Dict[str, List[int]] = {}
            previous = ""
            for source_line, clause_text in sorted(_acsl_clause_line_map(source).items()):
                clause = normalize_property_text(clause_text)
                if not clause:
                    previous = ""
                    continue
                if clause == previous:
                    continue
                occurrences.setdefault(clause, []).append(source_line)
                previous = clause
            return occurrences

        original_properties = property_occurrences(original_source)
        generated_properties = property_occurrences(generated_source)
        for clause, generated_property_lines in generated_properties.items():
            original_property_lines = original_properties.get(clause, [])
            if len(original_property_lines) == 1 and len(generated_property_lines) == 1:
                mapping[generated_property_lines[0]] = original_property_lines[0]

        return cls(original_source, generated_source, mapping)

    def to_original_line(self, generated_line: Optional[int]) -> Optional[int]:
        if generated_line is None:
            return None
        return self.generated_to_original.get(int(generated_line))

    def is_generated_property_line(self, line: Optional[int]) -> bool:
        return bool(line is not None and extract_acsl_clause_at_line(self.generated_source, line))

    def semantic_original_line(self, generated_line: Optional[int]) -> Optional[int]:
        """Return the original program location represented by a generated line.

        For inserted ACSL clauses, the useful location is the associated C
        construct rather than an arbitrary nearest annotation line.
        """
        if generated_line is None:
            return None
        mapped_line = self.to_original_line(generated_line)
        generated_property = normalize_property_text(
            extract_acsl_clause_at_line(self.generated_source, generated_line)
        )
        if generated_property:
            # When the same annotation already exists in the original source,
            # retain its exact source line. Otherwise represent an inserted
            # clause by the original C construct it specifies.
            original_property = normalize_property_text(
                extract_acsl_clause_at_line(self.original_source, mapped_line)
            )
            if mapped_line is not None and original_property == generated_property:
                return mapped_line
            program_line = self.generated_program_line(generated_line)
            return self.to_original_line(program_line)
        return mapped_line

    def generated_anchor(self, line: Optional[int]) -> str:
        return build_line_anchor(self.generated_source, line)

    def original_anchor(self, generated_line: Optional[int]) -> str:
        return build_line_anchor(self.original_source, self.semantic_original_line(generated_line))

    def generated_property_text(self, line: Optional[int]) -> str:
        return extract_acsl_clause_at_line(self.generated_source, line)

    def generated_property_anchor(self, line: Optional[int]) -> str:
        return build_property_anchor(self.generated_property_text(line))

    def generated_program_line(self, line: Optional[int]) -> Optional[int]:
        return associated_program_line(self.generated_source, line)

    def generated_program_anchor(self, line: Optional[int]) -> str:
        return build_line_anchor(self.generated_source, self.generated_program_line(line))

    def original_program_anchor(self, generated_line: Optional[int]) -> str:
        generated_program_line = self.generated_program_line(generated_line)
        original_line = self.to_original_line(generated_program_line)
        return build_line_anchor(self.original_source, original_line)

    def local_context(self, generated_line: Optional[int], radius: int = 2) -> List[str]:
        original_line = self.semantic_original_line(generated_line)
        if original_line is not None:
            return build_local_context(self.original_source, original_line, radius)
        return build_local_context(self.generated_source, generated_line, radius)

    def to_dict(self) -> Dict[str, object]:
        return {
            "generated_to_original": {
                str(key): value for key, value in sorted(self.generated_to_original.items())
            }
        }

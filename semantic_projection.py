"""General, fail-closed source semantic normalization for Stage D.

This module deliberately contains no benchmark names and no oracle knowledge.
It only refines Stage-B/C evidence when the original C source proves that a
previously opaque construct is semantically transparent at Stage-D's contract
boundary.

The two responsibilities are:

* conservative expansion of side-effect-free function-like C macros inside
  expressions used by Typed ACSL synthesis; and
* recursive reclassification of Stage-B unknown-call/control summaries when
  every opaque call is either one of those transparent macros or an internal
  function whose own effects/control are closed under the same rule.

Anything ambiguous remains opaque.  The caller must still pass the resulting
expression through Typed ACSL static admission and, later, Stage E/WP.
"""
from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple


_IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_CONTROL_WORDS = {
    "if", "for", "while", "switch", "return", "goto", "break", "continue",
    "case", "default", "do", "else", "sizeof", "_Generic",
}


def _strip_comments(text: str) -> str:
    value = re.sub(r"/\*.*?\*/", " ", str(text or ""), flags=re.S)
    value = re.sub(r"//[^\n]*", " ", value)
    return value


def _logical_lines(source_text: str) -> List[str]:
    """Join preprocessor continuation lines without preprocessing the source."""
    result: List[str] = []
    buffer = ""
    for raw in str(source_text or "").splitlines():
        line = raw.rstrip()
        if buffer:
            buffer += line
        else:
            buffer = line
        if buffer.endswith("\\"):
            buffer = buffer[:-1] + " "
            continue
        result.append(buffer)
        buffer = ""
    if buffer:
        result.append(buffer)
    return result


def _split_top_level(text: str, delimiter: str = ",") -> List[str]:
    result: List[str] = []
    start = 0
    depth = 0
    in_string = ""
    escape = False
    for index, ch in enumerate(str(text or "")):
        if in_string:
            if escape:
                escape = False
            elif ch == "\\":
                escape = True
            elif ch == in_string:
                in_string = ""
            continue
        if ch in {'"', "'"}:
            in_string = ch
            continue
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == delimiter and depth == 0:
            result.append(text[start:index].strip())
            start = index + 1
    result.append(text[start:].strip())
    return result


def _has_top_level_comma(text: str) -> bool:
    return len(_split_top_level(text, ",")) > 1


def _has_assignment_or_update(text: str) -> bool:
    value = str(text or "")
    if "++" in value or "--" in value:
        return True
    if re.search(r"(?:<<|>>|[+\-*/%&|^])\s*=", value):
        return True
    # Plain assignment, excluding comparison operators.
    return bool(re.search(r"(?<![=!<>])=(?!=)", value))


def _side_effect_free_argument(text: str) -> bool:
    value = str(text or "").strip()
    if not value or _has_assignment_or_update(value) or _has_top_level_comma(value):
        return False
    # A nested function call may have effects.  A cast such as (uint32_t)x does
    # not match this pattern because the identifier precedes ')' rather than '('.
    return re.search(r"\b[A-Za-z_][A-Za-z0-9_]*\s*\(", value) is None


def _identifier_calls(text: str) -> List[str]:
    return [
        match.group(1)
        for match in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(", str(text or ""))
        if match.group(1) not in _CONTROL_WORDS
    ]


def _narrow_c_string_size(token: str) -> Optional[int]:
    """Return ``sizeof`` for one ordinary narrow C string literal.

    This intentionally handles only the representation guaranteed to occupy one
    ``char`` per source character/escape plus the terminating NUL.  Wide/UTF
    prefixed literals and universal-character escapes remain unfurled because
    their object representation is implementation dependent.
    """
    value = str(token or "").strip()
    if not (len(value) >= 2 and value[0] == '"' and value[-1] == '"'):
        return None
    body = value[1:-1]
    count = 0
    i = 0
    while i < len(body):
        if body[i] != "\\":
            count += 1
            i += 1
            continue
        i += 1
        if i >= len(body):
            return None
        ch = body[i]
        if ch in "'\\\"?abfnrtv":
            count += 1
            i += 1
            continue
        if ch in "01234567":
            j = i + 1
            while j < len(body) and j < i + 3 and body[j] in "01234567":
                j += 1
            count += 1
            i = j
            continue
        if ch == "x":
            j = i + 1
            while j < len(body) and body[j] in "0123456789abcdefABCDEF":
                j += 1
            if j == i + 1:
                return None
            count += 1
            i = j
            continue
        # Universal escapes and implementation extensions are deliberately not
        # folded; leaving ``sizeof`` intact is the fail-closed behavior.
        return None
    return count + 1


def _fold_narrow_string_sizeof(text: str) -> str:
    """Fold ordinary narrow-string ``sizeof`` without a machine data model.

    Both ``sizeof("x")`` and the legal C spelling ``sizeof "x"`` are
    accepted.  Only string-literal operands are folded; all other ``sizeof``
    forms remain in the source expression and therefore fail closed at the
    existing Typed-ACSL admission gate if they cannot be projected.
    """
    value = str(text or "")
    patterns = (
        re.compile(r'\bsizeof\s*\(\s*("(?:\\.|[^"\\])*")\s*\)'),
        re.compile(r'\bsizeof\s+("(?:\\.|[^"\\])*")'),
    )

    def repl(match: re.Match[str]) -> str:
        size = _narrow_c_string_size(match.group(1))
        return str(size) if size is not None else match.group(0)

    for pattern in patterns:
        value = pattern.sub(repl, value)
    return value


@dataclass(frozen=True)
class MacroDefinition:
    name: str
    parameters: Tuple[str, ...]
    body: str
    parameter_occurrences: Tuple[int, ...]
    syntax_safe: bool

    @property
    def single_use_parameters(self) -> bool:
        return all(count <= 1 for count in self.parameter_occurrences)


class SourceExpressionNormalizer:
    """Conservatively expand expression-like C macros.

    Expansion is intentionally narrower than a C preprocessor.  A definition is
    considered only when it is a function-like macro with identifier parameters
    and one expression body.  Statement expressions, token pasting/stringizing,
    assignments, increments, control transfer and top-level comma operators are
    rejected.  Unknown function calls inside the macro body keep it opaque.
    """

    def __init__(self, source_text: str):
        self.source_text = str(source_text or "")
        self.macros: Dict[str, MacroDefinition] = self._parse_macros()
        self._effect_transparent_cache: Dict[str, bool] = {}

    def _parse_macros(self) -> Dict[str, MacroDefinition]:
        result: Dict[str, MacroDefinition] = {}
        for raw in _logical_lines(self.source_text):
            # Function-like C macros require no whitespace between name and '('.
            match = re.match(
                r"^\s*#\s*define\s+([A-Za-z_][A-Za-z0-9_]*)\(([^)]*)\)\s*(.*?)\s*$",
                raw,
            )
            if not match:
                continue
            name, params_text, body = match.groups()
            params = tuple(x.strip() for x in params_text.split(",") if x.strip())
            if any(not _IDENTIFIER.fullmatch(x) for x in params):
                continue
            if "..." in params_text:
                continue
            clean_body = _strip_comments(body).strip()
            counts = tuple(len(re.findall(rf"\b{re.escape(param)}\b", clean_body)) for param in params)
            syntax_safe = self._macro_body_syntax_safe(clean_body)
            result[name] = MacroDefinition(
                name=name,
                parameters=params,
                body=clean_body,
                parameter_occurrences=counts,
                syntax_safe=syntax_safe,
            )
        return result

    @staticmethod
    def _macro_body_syntax_safe(body: str) -> bool:
        if not body:
            return False
        if any(token in body for token in ("#", "{", "}", ";")):
            return False
        if _has_assignment_or_update(body) or _has_top_level_comma(body):
            return False
        if re.search(r"\b(?:return|goto|break|continue|case|default)\b", body):
            return False
        return True

    def is_effect_transparent(self, name: str, _stack: Optional[set[str]] = None) -> bool:
        """True only when invoking this macro adds no hidden side effects.

        Single-use parameters are required for effect refinement so argument
        evaluation multiplicity cannot change.  Calls in the body are accepted
        only when they are themselves effect-transparent macros.
        """
        name = str(name or "")
        if name in self._effect_transparent_cache:
            return self._effect_transparent_cache[name]
        macro = self.macros.get(name)
        if macro is None or not macro.syntax_safe or not macro.single_use_parameters:
            self._effect_transparent_cache[name] = False
            return False
        stack = set(_stack or set())
        if name in stack:
            self._effect_transparent_cache[name] = False
            return False
        stack.add(name)
        for called in _identifier_calls(macro.body):
            if called == name or not self.is_effect_transparent(called, stack):
                self._effect_transparent_cache[name] = False
                return False
        self._effect_transparent_cache[name] = True
        return True

    def transparent_macro_names(self) -> List[str]:
        return sorted(name for name in self.macros if self.is_effect_transparent(name))

    @staticmethod
    def _find_matching_paren(text: str, open_index: int) -> int:
        depth = 0
        in_string = ""
        escape = False
        for index in range(open_index, len(text)):
            ch = text[index]
            if in_string:
                if escape:
                    escape = False
                elif ch == "\\":
                    escape = True
                elif ch == in_string:
                    in_string = ""
                continue
            if ch in {'"', "'"}:
                in_string = ch
                continue
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    return index
        return -1

    def _expand_one(self, text: str, name: str, macro: MacroDefinition) -> Tuple[str, bool]:
        pattern = re.compile(rf"\b{re.escape(name)}\s*\(")
        cursor = 0
        pieces: List[str] = []
        changed = False
        while True:
            match = pattern.search(text, cursor)
            if not match:
                pieces.append(text[cursor:])
                break
            open_index = text.find("(", match.start())
            close_index = self._find_matching_paren(text, open_index)
            if close_index < 0:
                pieces.append(text[cursor:])
                break
            args_text = text[open_index + 1:close_index]
            args = _split_top_level(args_text, ",") if args_text.strip() else []
            if len(args) != len(macro.parameters):
                pieces.append(text[cursor:close_index + 1])
                cursor = close_index + 1
                continue
            normalized_args = [self.normalize_expression(arg, max_passes=4) for arg in args]
            safe = macro.syntax_safe
            if safe:
                for count, arg in zip(macro.parameter_occurrences, normalized_args):
                    if count > 1 and not _side_effect_free_argument(arg):
                        safe = False
                        break
            if not safe:
                pieces.append(text[cursor:close_index + 1])
                cursor = close_index + 1
                continue
            replacement = macro.body
            for param, arg in zip(macro.parameters, normalized_args):
                replacement = re.sub(rf"\b{re.escape(param)}\b", f"({arg})", replacement)
            pieces.append(text[cursor:match.start()])
            pieces.append(f"({replacement})")
            cursor = close_index + 1
            changed = True
        return "".join(pieces), changed

    def normalize_expression(self, text: Any, *, max_passes: int = 8) -> str:
        value = _fold_narrow_string_sizeof(str(text or "").strip())
        if not value or not self.macros:
            return value
        # Expand only syntax-safe macros.  If a body still contains a real C
        # call, Typed ACSL admission will reject it; effect refinement below is
        # stricter and will not hide that call from frame/control accounting.
        for _ in range(max(1, max_passes)):
            changed_any = False
            for name, macro in sorted(self.macros.items(), key=lambda item: (-len(item[0]), item[0])):
                if not macro.syntax_safe:
                    continue
                value, changed = self._expand_one(value, name, macro)
                changed_any = changed_any or changed
            if not changed_any:
                break
        return value


class SemanticRefinement:
    """Stage-D-only effect/control closure proven from source transparency."""

    def __init__(self, inputs: Any):
        self.inputs = inputs
        self.normalizer = SourceExpressionNormalizer(getattr(inputs, "source_text", ""))
        self._name_to_function_id: Dict[str, str] = {}
        for function_id, function in getattr(inputs, "functions", {}).items():
            name = str(function.get("name") or function.get("function") or "")
            if name:
                self._name_to_function_id[name] = str(function_id)
        self._effect_cache: Dict[str, bool] = {}
        self._control_cache: Dict[str, bool] = {}

    def normalize_expression(self, text: Any) -> str:
        return self.normalizer.normalize_expression(text)

    def normalize_with_metadata(self, text: Any) -> Tuple[str, Dict[str, Any]]:
        original = str(text or "").strip()
        normalized = self.normalizer.normalize_expression(original)
        remaining = [
            name for name in self.normalizer.macros
            if re.search(rf"\b{re.escape(name)}\s*\(", normalized)
        ]
        return normalized, {
            "changed": normalized != original,
            "transparent_macros": self.transparent_macro_names(),
            "unexpanded_macros": sorted(set(remaining)),
        }

    def transparent_macro_names(self) -> List[str]:
        return self.normalizer.transparent_macro_names()

    def external_calls_after_refinement(self, function_id: str) -> List[str]:
        summary = getattr(self.inputs, "function_summaries", {}).get(str(function_id), {})
        result: List[str] = []
        for name in summary.get("external_or_indirect_calls", []) or []:
            value = str(name or "")
            if value and not self.normalizer.is_effect_transparent(value):
                result.append(value)
        return sorted(set(result))

    def _internal_callee_ids(self, summary: Mapping[str, Any]) -> List[str]:
        result: List[str] = []
        for name in summary.get("direct_internal_callees", []) or []:
            function_id = self._name_to_function_id.get(str(name or ""))
            if function_id:
                result.append(function_id)
            else:
                # Stage B called it internal but Stage D cannot bind the entity.
                result.append("")
        return result

    def effect_closed(self, function_id: str, _stack: Optional[set[str]] = None) -> bool:
        function_id = str(function_id or "")
        if function_id in self._effect_cache:
            return self._effect_cache[function_id]
        summary = getattr(self.inputs, "function_summaries", {}).get(function_id, {})
        if not summary:
            self._effect_cache[function_id] = False
            return False
        stack = set(_stack or set())
        if function_id in stack:
            self._effect_cache[function_id] = False
            return False
        stack.add(function_id)
        if self.external_calls_after_refinement(function_id):
            self._effect_cache[function_id] = False
            return False
        for callee_id in self._internal_callee_ids(summary):
            if not callee_id or not self.effect_closed(callee_id, stack):
                self._effect_cache[function_id] = False
                return False
        self._effect_cache[function_id] = True
        return True

    def control_closed(self, function_id: str, _stack: Optional[set[str]] = None) -> bool:
        function_id = str(function_id or "")
        if function_id in self._control_cache:
            return self._control_cache[function_id]
        summary = getattr(self.inputs, "function_summaries", {}).get(function_id, {})
        if not summary or not bool(summary.get("local_control_model_complete", True)):
            self._control_cache[function_id] = False
            return False
        stack = set(_stack or set())
        if function_id in stack:
            self._control_cache[function_id] = False
            return False
        stack.add(function_id)
        if self.external_calls_after_refinement(function_id):
            self._control_cache[function_id] = False
            return False
        for callee_id in self._internal_callee_ids(summary):
            if not callee_id or not self.control_closed(callee_id, stack):
                self._control_cache[function_id] = False
                return False
        self._control_cache[function_id] = True
        return True

    def refinement_metadata(self, function_id: str) -> Dict[str, Any]:
        function_id = str(function_id or "")
        summary = getattr(self.inputs, "function_summaries", {}).get(function_id, {})
        original_external = [str(x) for x in summary.get("external_or_indirect_calls", []) or []]
        remaining_external = self.external_calls_after_refinement(function_id)
        removed = sorted(set(original_external) - set(remaining_external))
        return {
            "effect_closed": self.effect_closed(function_id),
            "control_closed": self.control_closed(function_id),
            "transparent_macro_calls": removed,
            "remaining_external_or_indirect_calls": remaining_external,
            "policy": "SOURCE_PROVEN_TRANSPARENT_MACRO_AND_INTERNAL_CLOSURE_V1",
        }

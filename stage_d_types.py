"""Best-effort but fail-closed C type environment for Typed ACSL IR.

Frama-C remains the authoritative checker in Stage E.  Stage D uses source
and Stage-B declarations to reject obvious scope/type mistakes before any WP
run.  Unknown types are represented explicitly and never silently coerced.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import re
from typing import Any, Dict, Iterable, List, Mapping, MutableMapping, Optional, Sequence, Tuple

from stage_d_utils import stable_hash, unique_preserve

_QUALIFIERS = {"const", "volatile", "restrict", "static", "extern", "register", "auto", "inline"}
_SIGNEDNESS = {"signed", "unsigned"}
_BUILTIN_TYPES = {
    "void", "char", "short", "int", "long", "float", "double", "_Bool", "bool",
    "size_t", "ptrdiff_t", "intptr_t", "uintptr_t",
    "int8_t", "uint8_t", "int16_t", "uint16_t", "int32_t", "uint32_t", "int64_t", "uint64_t",
    "int_least8_t", "uint_least8_t", "int_least16_t", "uint_least16_t",
    "int_least32_t", "uint_least32_t", "int_least64_t", "uint_least64_t",
    "int_fast8_t", "uint_fast8_t", "int_fast16_t", "uint_fast16_t",
    "int_fast32_t", "uint_fast32_t", "int_fast64_t", "uint_fast64_t",
}
_NUMERIC_KINDS = {"INTEGER", "FLOAT", "BOOLEAN", "ENUM_OR_MACRO"}


@dataclass(frozen=True)
class CType:
    kind: str
    spelling: str
    base: str = ""
    pointer_depth: int = 0
    array_dimensions: Tuple[str, ...] = ()
    qualifiers: Tuple[str, ...] = ()
    signedness: str = ""
    width: str = ""
    aggregate_name: str = ""
    confidence: str = "UNKNOWN"
    const: bool = False

    def to_dict(self) -> Dict[str, Any]:
        return {
            "kind": self.kind,
            "spelling": self.spelling,
            "base": self.base,
            "pointer_depth": self.pointer_depth,
            "array_dimensions": list(self.array_dimensions),
            "qualifiers": list(self.qualifiers),
            "signedness": self.signedness,
            "width": self.width,
            "aggregate_name": self.aggregate_name,
            "confidence": self.confidence,
            "const": self.const,
        }

    @property
    def known(self) -> bool:
        return self.kind != "UNKNOWN"

    @property
    def is_pointer(self) -> bool:
        return self.pointer_depth > 0 or self.kind == "POINTER"

    @property
    def is_array(self) -> bool:
        return bool(self.array_dimensions) or self.kind == "ARRAY"

    @property
    def is_numeric(self) -> bool:
        return self.kind in _NUMERIC_KINDS

    @property
    def is_boolean(self) -> bool:
        return self.kind == "BOOLEAN"

    @property
    def is_void(self) -> bool:
        return self.kind == "VOID"

    def dereference(self) -> "CType":
        if self.pointer_depth <= 0 and not self.array_dimensions:
            return unknown_type(f"deref({self.spelling})")
        if self.array_dimensions:
            remaining = self.array_dimensions[1:]
            kind = "ARRAY" if remaining else _base_kind(self.base)
            return CType(
                kind=kind,
                spelling=self.base + "".join(f"[{x}]" for x in remaining),
                base=self.base,
                pointer_depth=self.pointer_depth,
                array_dimensions=remaining,
                qualifiers=self.qualifiers,
                signedness=self.signedness,
                width=self.width,
                aggregate_name=self.aggregate_name,
                confidence=self.confidence,
                const=self.const,
            )
        depth = max(0, self.pointer_depth - 1)
        kind = "POINTER" if depth else _base_kind(self.base)
        return CType(
            kind=kind,
            spelling=self.base + ("*" * depth),
            base=self.base,
            pointer_depth=depth,
            array_dimensions=(),
            qualifiers=self.qualifiers,
            signedness=self.signedness,
            width=self.width,
            aggregate_name=self.aggregate_name,
            confidence=self.confidence,
            const=self.const,
        )

    def address_of(self) -> "CType":
        return CType(
            kind="POINTER",
            spelling=f"{self.spelling}*",
            base=self.base or self.spelling,
            pointer_depth=self.pointer_depth + 1,
            array_dimensions=self.array_dimensions,
            qualifiers=self.qualifiers,
            signedness=self.signedness,
            width=self.width,
            aggregate_name=self.aggregate_name,
            confidence=self.confidence,
            const=self.const,
        )


def unknown_type(spelling: str = "<unknown>") -> CType:
    return CType(kind="UNKNOWN", spelling=spelling, base=spelling, confidence="UNKNOWN")


def bool_type(confidence: str = "HIGH") -> CType:
    return CType(kind="BOOLEAN", spelling="boolean", base="boolean", confidence=confidence)


def integer_type(spelling: str = "int", confidence: str = "HIGH") -> CType:
    signedness = "unsigned" if "unsigned" in spelling else "signed"
    return CType(kind="INTEGER", spelling=spelling, base=spelling, signedness=signedness, confidence=confidence)


def float_type(spelling: str = "double", confidence: str = "HIGH") -> CType:
    return CType(kind="FLOAT", spelling=spelling, base=spelling, width=spelling, confidence=confidence)


def _base_kind(base: str) -> str:
    text = re.sub(r"\s+", " ", base.strip())
    if text == "void": return "VOID"
    if text.startswith("struct ") or text.startswith("union "): return "AGGREGATE"
    if text.startswith("enum "): return "INTEGER"
    if any(token in text.split() for token in ("float", "double")): return "FLOAT"
    if text in {"bool", "_Bool", "boolean"}: return "BOOLEAN"
    if text in _BUILTIN_TYPES or re.fullmatch(r"u?int(?:8|16|32|64)_t", text) or any(token in text.split() for token in ("char", "short", "int", "long", "signed", "unsigned", "size_t", "ptrdiff_t", "intptr_t", "uintptr_t")):
        return "INTEGER"
    return "NAMED"


def _strip_initializer(text: str) -> str:
    depth = 0
    for index, char in enumerate(text):
        if char in "([{": depth += 1
        elif char in ")]}": depth = max(0, depth - 1)
        elif char == "=" and depth == 0:
            return text[:index]
    return text


def _normalize_decl(text: str) -> str:
    value = _strip_initializer(str(text or "")).strip().rstrip(";")
    value = re.sub(r"\s+", " ", value)
    value = re.sub(r"\s*\*\s*", "*", value)
    value = re.sub(r"\s*\[\s*", "[", value)
    value = re.sub(r"\s*\]\s*", "]", value)
    return value.strip()


def _remove_declarator_name(declaration: str, name: str) -> Tuple[str, Tuple[str, ...]]:
    value = _normalize_decl(declaration)
    dims = tuple(re.findall(r"\[([^\]]*)\]", value))
    value = re.sub(r"\[[^\]]*\]", "", value)
    if name:
        value = re.sub(rf"(?<![A-Za-z0-9_]){re.escape(name)}(?![A-Za-z0-9_])", "", value, count=1)
    return value.strip(), dims




def _leaf_declaration_segments(text: str) -> List[str]:
    """Return semicolon-terminated declarations that contain no nested braces.

    This deliberately models names and types, not aggregate layout. Anonymous
    struct/union members are therefore visible to the enclosing aggregate.
    """
    segments: List[str] = []
    current: List[str] = []
    for char in str(text or ""):
        if char in "{}":
            current = []
            continue
        if char == ";":
            value = "".join(current).strip()
            current = []
            if value:
                segments.append(value)
            continue
        current.append(char)
    return segments


def _split_declarator_segment(segment: str) -> Tuple[str, List[Tuple[str, str]]]:
    """Split a common type specifier from comma-separated declarators."""
    value = re.sub(r"\s+", " ", str(segment or "").strip())
    if not value or ":" in value or "(" in value:
        return "", []
    parts = [x.strip() for x in value.split(",") if x.strip()]
    if not parts:
        return "", []
    first = parts[0]
    match = re.search(r"([A-Za-z_][A-Za-z0-9_]*)\s*((?:\[[^\]]*\])*)$", first)
    if not match:
        return "", []
    first_name = match.group(1)
    first_dims = match.group(2) or ""
    prefix = first[:match.start()].rstrip()
    pointer_match = re.search(r"(\*+(?:\s*(?:const|volatile|restrict)\s*)*)$", prefix)
    first_pointer = pointer_match.group(1).strip() if pointer_match else ""
    common = prefix[:pointer_match.start()].strip() if pointer_match else prefix.strip()
    if not common:
        return "", []
    declarators: List[Tuple[str, str]] = [(first_name, f"{first_pointer}{first_name}{first_dims}")]
    for part in parts[1:]:
        dm = re.fullmatch(r"(\*+(?:\s*(?:const|volatile|restrict)\s*)*)?\s*([A-Za-z_][A-Za-z0-9_]*)\s*((?:\[[^\]]*\])*)", part)
        if not dm:
            return "", []
        ptr = (dm.group(1) or "").strip()
        name = dm.group(2)
        dims = dm.group(3) or ""
        declarators.append((name, f"{ptr}{name}{dims}"))
    return common, declarators


class TypeEnvironment:
    def __init__(self) -> None:
        self.aliases: Dict[str, str] = {}
        self.aggregates: Dict[str, Dict[str, CType]] = {}
        self.symbols: Dict[str, CType] = {}
        self.functions: Dict[str, Dict[str, Any]] = {}
        self.function_local_symbols: Dict[str, Dict[str, CType]] = {}
        self.macro_values: Dict[str, str] = {}
        self.enum_constants: set[str] = set()
        self.diagnostics: List[Dict[str, Any]] = []

    @classmethod
    def build(cls, stage_b: Mapping[str, Any], source_text: str) -> "TypeEnvironment":
        env = cls()
        program_index = stage_b.get("program_index", {})
        for name, value in dict(program_index.get("preprocessor_aliases", {})).items():
            env.aliases[str(name)] = str(value)
        env._parse_source_macros(source_text)
        env._parse_enums(source_text)
        env._parse_type_declarations(program_index.get("type_declarations", []))
        env._parse_globals(program_index.get("globals", []))
        for function in program_index.get("functions", []):
            env._add_function(function)
        env._parse_function_locals(source_text)
        return env

    def clone_for_function(
        self, function_id: str, *, include_locals: bool = True
    ) -> "FunctionTypeContext":
        function = self.functions.get(function_id, {})
        symbols = dict(self.symbols)
        for parameter in function.get("parameters", []):
            symbols[parameter["name"]] = parameter["type"]
        if include_locals:
            symbols.update(self.function_local_symbols.get(function_id, {}))
        return FunctionTypeContext(env=self, function=function, symbols=symbols)

    def resolve_alias(self, spelling: str, max_depth: int = 12) -> str:
        value = re.sub(r"\s+", " ", spelling.strip())
        for _ in range(max_depth):
            tokens = value.split()
            changed = False
            for index, token in enumerate(tokens):
                if index > 0 and tokens[index - 1] in {"struct", "union", "enum"}:
                    continue
                replacement = self.aliases.get(token)
                if replacement and replacement != token and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\s+[A-Za-z_][A-Za-z0-9_]*)*", replacement):
                    tokens[index] = replacement
                    changed = True
            value = " ".join(tokens)
            if not changed:
                break
        return value

    def parse_type(self, declaration: str, *, name: str = "") -> CType:
        raw, dimensions = _remove_declarator_name(declaration, name)
        pointer_depth = raw.count("*")
        raw_no_ptr = raw.replace("*", " ")
        words = [x for x in re.split(r"\s+", raw_no_ptr.strip()) if x]
        qualifiers = tuple(x for x in words if x in _QUALIFIERS)
        words = [x for x in words if x not in _QUALIFIERS]
        signedness = next((x for x in words if x in _SIGNEDNESS), "")
        base_words = [x for x in words]
        base = " ".join(base_words).strip() or "<unknown>"
        base = self.resolve_alias(base)
        if base in self.aliases:
            base = self.resolve_alias(self.aliases[base])
        aggregate_name = ""
        if base.startswith("struct ") or base.startswith("union "):
            aggregate_name = base.split(None, 1)[1]
        elif base in self.aggregates:
            aggregate_name = base
            base = f"struct {base}"
        kind = "ARRAY" if dimensions else "POINTER" if pointer_depth else _base_kind(base)
        confidence = "HIGH" if kind not in {"UNKNOWN", "NAMED"} else "MEDIUM" if base != "<unknown>" else "UNKNOWN"
        spelling = (" ".join(qualifiers) + " " if qualifiers else "") + base + ("*" * pointer_depth) + "".join(f"[{x}]" for x in dimensions)
        return CType(
            kind=kind,
            spelling=spelling.strip(),
            base=base,
            pointer_depth=pointer_depth,
            array_dimensions=dimensions,
            qualifiers=qualifiers,
            signedness=signedness,
            width="double" if "double" in base else "float" if "float" in base else "",
            aggregate_name=aggregate_name,
            confidence=confidence,
            const="const" in qualifiers,
        )

    def type_of_symbol(self, name: str) -> CType:
        if name in self.symbols:
            return self.symbols[name]
        if name in self.enum_constants:
            return CType(kind="ENUM_OR_MACRO", spelling="enum-constant", base="int", confidence="MEDIUM")
        if name in self.macro_values:
            return self.infer_literal_or_macro(self.macro_values[name])
        if name in self.aliases and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", self.aliases[name]):
            return self.type_of_symbol(self.aliases[name])
        return unknown_type(name)

    def infer_literal_or_macro(self, value: str) -> CType:
        text = str(value or "").strip()
        if re.fullmatch(r"(?:0[xX][0-9A-Fa-f]+|0[bB][01]+|\d+)[uUlL]*", text):
            return integer_type("unsigned int" if re.search(r"[uU]", text) else "int", "HIGH")
        if re.fullmatch(r"(?:(?:\d+\.\d*)|(?:\.\d+)|(?:\d+[eE][+\-]?\d+))(?:[eE][+\-]?\d+)?[fFlL]?", text):
            return float_type("float" if text.lower().endswith("f") else "double", "HIGH")
        if text.startswith("'"):
            return integer_type("int", "HIGH")
        if text.startswith('"'):
            return CType(kind="POINTER", spelling="const char*", base="char", pointer_depth=1, qualifiers=("const",), confidence="HIGH", const=True)
        return CType(kind="ENUM_OR_MACRO", spelling=f"macro({text})", base="int", confidence="LOW")

    def field_type(self, aggregate: CType, field_name: str) -> CType:
        current = aggregate
        if current.is_pointer:
            current = current.dereference()
        aggregate_name = current.aggregate_name
        if not aggregate_name and current.base.startswith("struct "):
            aggregate_name = current.base.split(None, 1)[1]
        fields = self.aggregates.get(aggregate_name, {})
        if field_name in fields:
            return fields[field_name]
        return unknown_type(f"{aggregate_name or current.spelling}.{field_name}")

    def function_return_type(self, name: str) -> CType:
        for function in self.functions.values():
            if function.get("name") == name:
                return function.get("return_type", unknown_type(f"return({name})"))
        return unknown_type(f"return({name})")

    def is_type_name(self, tokens: Sequence[str]) -> bool:
        words = [x for x in tokens if x not in {"*", "const", "volatile", "restrict"}]
        if not words:
            return False
        text = " ".join(words)
        if any(x in _BUILTIN_TYPES or x in _SIGNEDNESS for x in words):
            return True
        if words[0] in {"struct", "union", "enum"} and len(words) >= 2:
            return True
        return text in self.aliases or text in self.aggregates or (len(words) == 1 and words[0] in self.aliases)

    def _parse_function_locals(self, source_text: str) -> None:
        """Conservatively recover ordinary local declarations from source.

        This is a Stage-D typing aid only; it is never used as proof evidence.
        Declarations that cannot be parsed unambiguously are skipped, leaving
        the symbol type UNKNOWN rather than guessing.
        """
        lines = source_text.splitlines()
        for function_id, function in self.functions.items():
            start = int(function.get("original_line", 0) or 0)
            end = int(function.get("original_end_line", 0) or function.get("end_line", 0) or 0)
            if start < 1 or end < start or end > len(lines):
                continue
            body = "\n".join(lines[start - 1:end])
            # Remove comments while preserving declaration separators.  This
            # parser is deliberately conservative around literals/macros.
            body = re.sub(r"/\*.*?\*/", " ", body, flags=re.S)
            body = re.sub(r"//[^\n]*", " ", body)
            segments = re.findall(r"(?:^|[;{}])\s*([^;{}]+);", body, flags=re.M)
            segments += re.findall(r"\bfor\s*\(\s*([^;]+);", body)
            locals_: Dict[str, CType] = {}
            for raw in segments:
                value = re.sub(r"\s+", " ", raw.strip())
                if not value or value.startswith(("return ", "if ", "while ", "switch ", "case ", "goto ")):
                    continue
                # Initializers do not affect declaration typing.
                declaration = _strip_initializer(value).strip()
                common, declarators = _split_declarator_segment(declaration)
                if not common or not declarators:
                    continue
                common_tokens = [x for x in re.split(r"\s+", common.replace("*", " ").strip()) if x]
                if not self.is_type_name(common_tokens):
                    continue
                for name, declarator in declarators:
                    if not name or name in {str(p.get("name", "")) for p in function.get("parameters", [])}:
                        continue
                    ctype = self.parse_type(f"{common} {declarator}", name=name)
                    if ctype.known:
                        locals_[name] = ctype
            if locals_:
                self.function_local_symbols[function_id] = locals_

    def _parse_source_macros(self, source_text: str) -> None:
        logical_lines: List[str] = []
        current = ""
        for line in source_text.splitlines():
            stripped = line.rstrip()
            current += stripped[:-1] if stripped.endswith("\\") else stripped
            if stripped.endswith("\\"):
                continue
            logical_lines.append(current)
            current = ""
        for line in logical_lines:
            match = re.match(r"\s*#\s*define\s+([A-Za-z_][A-Za-z0-9_]*)\s+(.+?)\s*$", line)
            if not match:
                continue
            name, value = match.groups()
            if "(" in name:
                continue
            value = re.sub(r"/\*.*?\*/", "", value).strip()
            if value:
                self.macro_values[name] = value

    def _parse_enums(self, source_text: str) -> None:
        for body in re.findall(r"\benum(?:\s+[A-Za-z_][A-Za-z0-9_]*)?\s*\{([^}]*)\}", source_text, re.S):
            for item in body.split(","):
                name = item.split("=", 1)[0].strip()
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
                    self.enum_constants.add(name)

    def _parse_type_declarations(self, declarations: Iterable[Mapping[str, Any]]) -> None:
        typedefs: List[Tuple[str, str]] = []
        structs: List[Mapping[str, Any]] = []
        for declaration in declarations:
            kind = str(declaration.get("kind", ""))
            text = str(declaration.get("normalized_text", ""))
            names = [str(x) for x in declaration.get("names", [])]
            if kind == "TYPEDEF":
                match = re.match(r"typedef\s+(.+?)\s+([A-Za-z_][A-Za-z0-9_]*)$", text.rstrip(";"))
                if match:
                    typedefs.append((match.group(2), match.group(1)))
                elif names:
                    self.aliases[names[-1]] = text
            elif kind in {"STRUCT", "UNION"}:
                structs.append(declaration)
        for alias, target in typedefs:
            self.aliases[alias] = target
        for declaration in structs:
            text = str(declaration.get("normalized_text", ""))
            names = [str(x) for x in declaration.get("names", [])]
            aggregate_name = names[0] if names else ""
            match = re.match(r"(?:struct|union)\s+([A-Za-z_][A-Za-z0-9_]*)", text)
            if match:
                aggregate_name = match.group(1)
            if not aggregate_name:
                continue
            fields: Dict[str, CType] = {}
            for segment in _leaf_declaration_segments(text):
                stripped = segment.strip()
                if not stripped or stripped.startswith(("typedef", "enum ")):
                    continue
                common, declarators = _split_declarator_segment(stripped)
                if not common or not declarators:
                    continue
                for field_name, declarator in declarators:
                    declaration_text = f"{common} {declarator}".strip()
                    fields[field_name] = self.parse_type(declaration_text, name=field_name)
            self.aggregates[aggregate_name] = fields
            self.aliases.setdefault(aggregate_name, f"struct {aggregate_name}")

    def _parse_globals(self, globals_: Iterable[Mapping[str, Any]]) -> None:
        for item in globals_:
            name = str(item.get("name", ""))
            text = str(item.get("normalized_text", ""))
            if not name or not text:
                continue
            prefix = text.split("=", 1)[0].strip()
            ctype = self.parse_type(prefix, name=name)
            self.symbols[name] = ctype

    def _add_function(self, function: Mapping[str, Any]) -> None:
        function_id = str(function.get("function_id") or function.get("entity_id") or "")
        name = str(function.get("name") or function.get("function") or "")
        signature = str(function.get("signature") or function.get("normalized_text") or "")
        return_decl = signature
        if name and name in signature:
            return_decl = signature.split(name, 1)[0].strip()
        return_type = self.parse_type(return_decl)
        parameters: List[Dict[str, Any]] = []
        for parameter in function.get("parameters", []):
            pname = str(parameter.get("name", ""))
            pdecl = str(parameter.get("declaration", pname))
            parameters.append({**dict(parameter), "type": self.parse_type(pdecl, name=pname)})
        self.functions[function_id] = {
            **dict(function),
            "name": name,
            "return_type": return_type,
            "parameters": parameters,
        }


@dataclass
class FunctionTypeContext:
    env: TypeEnvironment
    function: Mapping[str, Any]
    symbols: MutableMapping[str, CType] = field(default_factory=dict)

    @property
    def function_id(self) -> str:
        return str(self.function.get("function_id") or self.function.get("entity_id") or "")

    @property
    def name(self) -> str:
        return str(self.function.get("name") or self.function.get("function") or "")

    @property
    def return_type(self) -> CType:
        return self.function.get("return_type", unknown_type(f"return({self.name})"))

    @property
    def parameter_names(self) -> List[str]:
        return [str(x.get("name", "")) for x in self.function.get("parameters", []) if x.get("name")]

    def type_of(self, name: str) -> CType:
        return self.symbols.get(name, self.env.type_of_symbol(name))

    def add_local(self, name: str, ctype: CType) -> None:
        if name:
            self.symbols[name] = ctype

    def allowed_interface_symbols(self) -> set[str]:
        return set(self.parameter_names) | set(self.env.symbols) | set(self.env.macro_values) | set(self.env.enum_constants)

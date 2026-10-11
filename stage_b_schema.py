"""JSON-friendly schemas shared by AbduceSpec Stage B.3.1-r9 modules.

The public schema remains ``abducespec.stageB.v1.3``.  r9 freezes the additive
loop-analysis and goal-binding fields so a mixed collection of older Stage-B
modules cannot silently omit ``progress_dimensions`` or termination-binding
metadata.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
from enum import Enum
from typing import Any, Dict, List, Optional

SCHEMA_VERSION = "abducespec.stageB.v1.3"


class StageBStatus(str, Enum):
    COMPLETED = "COMPLETED"
    PARTIAL = "PARTIAL"
    FRONTEND_ERROR = "FRONTEND_ERROR"
    INDEX_ERROR = "INDEX_ERROR"
    INPUT_ERROR = "INPUT_ERROR"


class Confidence(str, Enum):
    EXACT = "EXACT"
    HIGH = "HIGH"
    MEDIUM = "MEDIUM"
    LOW = "LOW"
    UNKNOWN = "UNKNOWN"


@dataclass
class Diagnostic:
    category: str
    message: str
    severity: str = "warning"
    file: str = ""
    line: Optional[int] = None
    entity_id: str = ""
    raw: str = ""

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass
class ParameterInfo:
    name: str
    declaration: str
    position: int
    variadic: bool = False
    pointer_depth: int = 0
    array: bool = False
    function_pointer: bool = False

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass
class EntityBase:
    entity_id: str
    kind: str
    function_id: str = ""
    function: str = ""
    line: Optional[int] = None
    end_line: Optional[int] = None
    original_line: Optional[int] = None
    original_end_line: Optional[int] = None
    source_anchor: str = ""
    original_anchor: str = ""
    normalized_text: str = ""
    origin: str = "SOURCE"
    confidence: str = Confidence.HIGH.value
    raw: Dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass
class FunctionInfo(EntityBase):
    name: str = ""
    signature: str = ""
    storage: List[str] = field(default_factory=list)
    qualifiers: List[str] = field(default_factory=list)
    parameters: List[ParameterInfo] = field(default_factory=list)
    variadic: bool = False
    body_start_line: Optional[int] = None
    body_end_line: Optional[int] = None
    original_body_start_line: Optional[int] = None
    original_body_end_line: Optional[int] = None
    recursive: bool = False
    address_taken: bool = False

    def to_dict(self) -> Dict[str, Any]:
        value = asdict(self)
        value["parameters"] = [
            parameter.to_dict() if hasattr(parameter, "to_dict") else dict(parameter)
            for parameter in self.parameters
        ]
        return value


@dataclass
class LoopInfo(EntityBase):
    loop_type: str = ""
    condition: str = ""
    initializer: str = ""
    step: str = ""
    parent_loop_id: str = ""
    body_start_line: Optional[int] = None
    body_end_line: Optional[int] = None
    induction_variable: str = ""
    bound_expression: str = ""
    relation: str = ""
    step_expression: str = ""
    condition_ast: Dict[str, Any] = field(default_factory=dict)
    condition_ast_complete: bool = True
    condition_relations: List[Dict[str, Any]] = field(default_factory=list)
    progress_dimensions: List[Dict[str, Any]] = field(default_factory=list)
    function_local_significant_token_ordinal: int = 0
    progress_analysis: Dict[str, Any] = field(default_factory=dict)


@dataclass
class CallSite(EntityBase):
    callee: str = ""
    callee_expression: str = ""
    call_kind: str = "DIRECT"
    arguments: List[str] = field(default_factory=list)
    resolved_function_id: str = ""
    resolved_declaration_id: str = ""
    ordinal_in_function: int = 0


@dataclass
class StatementInfo(EntityBase):
    statement_type: str = "EXPRESSION"
    control_parent_ids: List[str] = field(default_factory=list)


@dataclass
class EvidenceFact(EntityBase):
    fact_type: str = ""
    expression: str = ""
    target: str = ""
    value: str = ""
    operator: str = ""
    type_category: str = "UNKNOWN"
    memory_region: Dict[str, Any] = field(default_factory=dict)
    guard_ids: List[str] = field(default_factory=list)
    branch: str = ""
    control_context: List[Dict[str, Any]] = field(default_factory=list)
    provenance: List[str] = field(default_factory=list)
    eligible_for_certification: bool = True


@dataclass
class GoalLink:
    goal_id: str
    property_id: str
    function: str
    goal_kind: str
    is_open: bool
    smoke: bool
    entity_ids: List[str] = field(default_factory=list)
    primary_entity_id: str = ""
    link_kind: str = ""
    confidence: str = Confidence.UNKNOWN.value
    reasons: List[str] = field(default_factory=list)
    original_line: Optional[int] = None
    property_text: str = ""
    binding_complete: bool = True
    binding_status: str = "BOUND"
    termination_part: Optional[int] = None
    termination_loop_id: str = ""
    termination_partitioned: bool = False

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)

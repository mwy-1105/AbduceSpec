"""Immutable build identity for AbduceSpec Stage D.3.8.

D3.8 preserves D3.7 path-partitioned candidate synthesis and adds a degradable
execution contract: hard provenance/source-identity failures stop the stage,
while upstream proof-demand incompleteness or explicitly deferred semantics are
carried forward as constraints/omissions.  ``stage_d_eligible`` remains the
strict complete-readiness gate; ``stage_d_continuation_eligible`` means the
partial result is safe to materialize/analyse further.
"""
from __future__ import annotations

IMPLEMENTATION_REVISION = "StageD.3.8"
SCHEMA_VERSION = "abducespec.stageD.v1.4"
PIPELINE_ID = "GENERALIZED_DEGRADABLE_PATH_PARTITIONED_INTERFACE_CLOSURE_TYPED_ACSL_V9"
VALIDATION_SCHEMA_VERSION = "abducespec.stageD.validation.v1.4"

SOURCE_IDENTITY_POLICY_VERSION = "STAGE_B_DUAL_VIEW_TRANSITIVE_BINDING_V1"
LLM_TRIGGER_POLICY_VERSION = "NORMALIZED_UNCOVERED_RESIDUAL_FALLBACK_V6"
PREVIEW_MATERIALIZATION_VERSION = "SAFE_SUBSET_UNCERTIFIED_ACSL_PREVIEW_V6"
SEMANTIC_COMPLETION_POLICY_VERSION = "CONTRACT_SLOT_COVERAGE_FROM_STAGE_B_V6"
QUANTIFIED_LOOP_SUMMARY_VERSION = "INDUCTIVE_PREFIX_EXIT_AND_SCAN_HISTORY_V4"
SEMANTIC_PROJECTION_POLICY_VERSION = "SOURCE_PROVEN_PATH_PARTITIONED_INTERFACE_CLOSURE_V4"
CONTINUATION_GATE_VERSION = "HARD_PROVENANCE_SOFT_QUALITY_DEGRADATION_V1"

SUPPORTED_STAGE_B_SCHEMAS = ("abducespec.stageB.v1.3",)
SUPPORTED_STAGE_B_PIPELINES = ("DEPENDENCY_SLICED_FORWARD_EVIDENCE_V3",)
SUPPORTED_STAGE_C_SCHEMAS = ("abducespec.stageC.v1.2",)
SUPPORTED_STAGE_C_PIPELINES = ("CONTEXTUAL_PROOF_DEMAND_IR_V3",)
# Additive first-round interface-closure/admission policies.  Public revision,
# schema and pipeline remain frozen for B/C/E compatibility.
INTERFACE_CLOSURE_POLICY_VERSION = "PATH_IMPLIED_LOCAL_SSA_AND_PURE_HELPER_LOWERING_V1"
PATH_FACET_POLICY_VERSION = "BOUNDED_EXACT_CONDITIONAL_FACETS_V1"
SELECTION_POLICY_VERSION = "OBJECTIVE_COMPLETE_FIRST_SLOT_COMPATIBLE_V3"
# Additive second-round generalized semantic-closure policies.  Public
# revision/schema/pipeline stay frozen so current Stage B/C/E compatibility
# gates and user commands remain unchanged.
SAFETY_LOOP_REGION_POLICY_VERSION = "SOURCE_GROUNDED_SAFETY_LOOP_REGION_CLOSURE_V1"
RETURN_SUMMARY_POLICY_VERSION = "LOOP_CARRIED_BOUNDED_AND_FINITE_RETURN_SUMMARY_V1"
AGGREGATE_RESULT_POLICY_VERSION = "BY_VALUE_AGGREGATE_RESULT_PROJECTION_V1"
LOOP_FRAME_POLICY_VERSION = "REGION_AND_TRANSITIVE_LOOP_FRAME_V3"


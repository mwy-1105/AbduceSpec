"""Build identity shared by all AbduceSpec Stage A runtime modules.

StageA.4.4 is a proof-service enhancement release over the frozen V4 acquisition
pipeline.  It keeps the public Stage-A schema and pipeline identifiers stable so
Stage B/C/D handoffs remain compatible, while adding additive proof-service
metadata, stable goal identities, scoped certification, structured annotation
diagnostics and bounded adaptive retry.
"""
from __future__ import annotations

IMPLEMENTATION_REVISION = "StageA.4.4"
SCHEMA_VERSION = "abducespec.stageA.v2.6"
PIPELINE_ID = "FAST_FUNCTION_PARTITIONED_V4"
VALIDATION_SCHEMA_VERSION = "abducespec.stageA.validation.v1.6"

PROOF_SERVICE_POLICY_VERSION = "SCOPED_CERTIFICATION_ADAPTIVE_RETRY_V1"
GOAL_IDENTITY_POLICY_VERSION = "PROPERTY_ANCHORED_STABLE_GOAL_SIGNATURE_V1"
PROOF_BUDGET_POLICY_VERSION = "BOUNDED_ADAPTIVE_RETRY_BUDGET_V1"
DIAGNOSTIC_POLICY_VERSION = "STRUCTURED_ANNOTATION_DIAGNOSTICS_V1"
PROOF_DEMAND_COVERAGE_POLICY_VERSION = "FUNCTION_GOAL_COVERAGE_DIAGNOSTIC_V1"

# Runtime modules that must agree on IMPLEMENTATION_REVISION.  The entry point
# imports and checks these before invoking Frama-C.
RUNTIME_MODULES = (
    "stage_a",
    "verifier",
    "framac_report",
    "obligations",
)

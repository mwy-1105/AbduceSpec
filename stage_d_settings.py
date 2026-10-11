"""Stage-D-local settings.

Stage D.3 remains independent of the shared ``settings.py`` used by frozen
Stages A/B.  The limits below bound both proof-demand synthesis and semantic
completion; no whole-program prompt is constructed.
"""
from __future__ import annotations

MAX_GROUPS_PER_TARGET = 16
MAX_CLAUSES_PER_GROUP = 96
MAX_CANDIDATES_PER_TARGET = 128
MAX_ABDUCTION_ATOMS = 4
MAX_ABDUCTION_GROUPS = 6
MAX_INLINE_DEPTH = 4
MAX_AST_NODES = 768
MAX_TARGET_PACK_TRANSITIONS = 384
MAX_DIAGNOSTICS = 800
DEFAULT_BATCH_JOBS = 4

# Semantic completion. ``full`` is the research/default route. ``off`` is an
# explicit ablation/compatibility route that reproduces demand-only behavior.
DEFAULT_SEMANTIC_COMPLETION = "full"  # full | off
MAX_COMPLETION_SOURCE_CHARS = 12000
MAX_COMPLETION_FACTS_PER_FUNCTION = 512
MAX_PREFIX_INVARIANTS_PER_LOOP = 8
MAX_STRUCTURAL_INVARIANTS_PER_LOOP = 4

# Hybrid LLM fallback. No provider package is imported unless an uncovered
# demand or required completion slot actually requires fallback.
DEFAULT_GENERATION_MODE = "hybrid"  # deterministic | hybrid | llm
DEFAULT_LLM_BACKEND = "project_api"       # none | project_api | subprocess
DEFAULT_LLM_API_FUNCTION = "api:gpt_request_wrapper"
DEFAULT_LLM_TIMEOUT_SECONDS = 600
DEFAULT_LLM_MAX_REQUESTS = 32
DEFAULT_LLM_MAX_CONSECUTIVE_BACKEND_FAILURES = 2
DEFAULT_LLM_CACHE_DIR = ".abducespec_cache/stageD_llm"
MAX_LLM_RESPONSE_BYTES = 2 * 1024 * 1024
MAX_LLM_GROUPS_PER_REQUEST = 4
MAX_LLM_CLAUSES_PER_GROUP = 32

# A candidate is fully typed only when every expression node has a known type.
FULL_TYPE_COMPLETENESS = 1.0

# Ranking weights. Scores are deterministic; they are not acceptance claims.
WEIGHT_SEMANTIC_SUPPORT = 4.0
WEIGHT_DEMAND_COVERAGE = 3.0
WEIGHT_COMPLETION_COVERAGE = 3.5
WEIGHT_OBJECTIVE_COMPLETENESS = 5.0
WEIGHT_TYPE_COMPLETENESS = 2.0
WEIGHT_MULTI_OBSERVATION = 1.0
WEIGHT_COMPLEXITY = 0.08
WEIGHT_RISK = 1.5

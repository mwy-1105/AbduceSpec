"""Central configuration for SpecSyn and AbduceSpec.

Stage A.4.4 preserves the optimized V4 verification pipeline and adds bounded adaptive retry.  Normal runs only need
``--file``, ``--out`` and, for an annotated candidate, ``--original-file``.
Performance can be tuned through environment variables without changing the
benchmark command line.
"""
from __future__ import annotations

import os
import shlex
from typing import List

module_name = ""
input_file_path = ""
output_file_path = ""

FRAMA_C_BIN = os.environ.get("FRAMA_C_BIN", "frama-c")
WP_MODEL = os.environ.get("WP_MODEL", "Typed+var+int+real")
WP_PROVERS: List[str] = [
    item.strip() for item in os.environ.get("WP_PROVERS", "").split(",") if item.strip()
]

# Per-goal and per-shard limits.  A timeout is reported fail-closed and the
# timed-out multi-function shard is recursively split into smaller shards.
WP_TIMEOUT = int(os.environ.get("WP_TIMEOUT", "15"))
WP_SHARD_TIMEOUT = int(os.environ.get("WP_SHARD_TIMEOUT", "240"))
WP_PROCESS_TIMEOUT = WP_SHARD_TIMEOUT  # backward-compatible alias
WP_SHARD_JOBS = max(1, int(os.environ.get("WP_SHARD_JOBS", "2")))
WP_MAX_FUNCTIONS_PER_SHARD = max(
    1, int(os.environ.get("WP_MAX_FUNCTIONS_PER_SHARD", "6"))
)
WP_MAX_SHARD_DEPTH = max(0, int(os.environ.get("WP_MAX_SHARD_DEPTH", "6")))

# Stage A.4.4 bounded proof-rescue policy.  These retries are deterministic WP
# reruns, never alternative specification synthesis.  The defaults deliberately
# enlarge difficult-candidate proof opportunity without allowing unbounded runs.
WP_ADAPTIVE_RETRY_ENABLED = os.environ.get("WP_ADAPTIVE_RETRY_ENABLED", "1").lower() not in {
    "0", "false", "no"
}
WP_ADAPTIVE_RETRY_MAX_SHARDS = max(0, int(os.environ.get("WP_ADAPTIVE_RETRY_MAX_SHARDS", "4")))
WP_ADAPTIVE_RETRY_MAX_ROUNDS = max(0, int(os.environ.get("WP_ADAPTIVE_RETRY_MAX_ROUNDS", "1")))
WP_ADAPTIVE_RETRY_TIMEOUT_MULTIPLIER = max(1.0, float(os.environ.get("WP_ADAPTIVE_RETRY_TIMEOUT_MULTIPLIER", "2.0")))
WP_ADAPTIVE_RETRY_PROCESS_MULTIPLIER = max(1.0, float(os.environ.get("WP_ADAPTIVE_RETRY_PROCESS_MULTIPLIER", "1.5")))
WP_ADAPTIVE_RETRY_MAX_WP_TIMEOUT = max(WP_TIMEOUT, int(os.environ.get("WP_ADAPTIVE_RETRY_MAX_WP_TIMEOUT", "45")))
WP_ADAPTIVE_RETRY_MAX_SHARD_TIMEOUT = max(WP_SHARD_TIMEOUT, int(os.environ.get("WP_ADAPTIVE_RETRY_MAX_SHARD_TIMEOUT", "420")))
WP_ADAPTIVE_RETRY_RUN_BUDGET_SECONDS = max(0, int(os.environ.get("WP_ADAPTIVE_RETRY_RUN_BUDGET_SECONDS", "120")))
WP_ADAPTIVE_RETRY_MAX_INCONCLUSIVE_GOALS = max(1, int(os.environ.get("WP_ADAPTIVE_RETRY_MAX_INCONCLUSIVE_GOALS", "6")))
WP_ADAPTIVE_RETRY_VERDICTS = tuple(
    item.strip().upper()
    for item in os.environ.get(
        "WP_ADAPTIVE_RETRY_VERDICTS", "TIMEOUT,UNKNOWN,STEPOUT,NO_RESULT,FAILED"
    ).split(",")
    if item.strip()
)

WP_SMOKE_TESTS = os.environ.get("WP_SMOKE_TESTS", "1").lower() not in {
    "0", "false", "no"
}
WP_EXTRA_ARGS = shlex.split(os.environ.get("WP_EXTRA_ARGS", ""))
WP_REQUIRE_JSON_REPORT = os.environ.get("WP_REQUIRE_JSON_REPORT", "1").lower() not in {
    "0", "false", "no"
}
WP_CAPTURE_TAIL_CHARS = int(os.environ.get("WP_CAPTURE_TAIL_CHARS", "8000"))
WP_CAPTURE_TOTAL_CHARS = int(os.environ.get("WP_CAPTURE_TOTAL_CHARS", "180000"))

# Soundness profile.  Union-model and undefined-logic-builtin warnings block
# certification but not before/after comparison.  RTE proof is optional.
WP_ENABLE_RTE = os.environ.get("WP_ENABLE_RTE", "0").lower() in {
    "1", "true", "yes"
}
WP_REQUIRE_RTE_GUARDS = os.environ.get("WP_REQUIRE_RTE_GUARDS", "0").lower() in {
    "1", "true", "yes"
}

LLM_PROVIDER = os.environ.get("LLM_PROVIDER", "ollama").strip().lower()
LLM_MODEL = os.environ.get("LLM_MODEL", "gpt-oss:20b")
LLM_MAX_RETRIES = int(os.environ.get("LLM_MAX_RETRIES", "3"))
LLM_RETRY_BASE_SECONDS = float(os.environ.get("LLM_RETRY_BASE_SECONDS", "2"))
LLM_RAISE_ON_ERROR = os.environ.get("LLM_RAISE_ON_ERROR", "0").lower() in {
    "1", "true", "yes"
}
OPENAI_API_KEY = os.environ.get("OPENAI_API_KEY", "")
OPENAI_API_BASE = os.environ.get("OPENAI_API_BASE", "")
OLLAMA_HOST = os.environ.get("OLLAMA_HOST", "https://ollama.com")
OLLAMA_API_KEY = os.environ.get("OLLAMA_API_KEY", "")


def init() -> None:
    global module_name, input_file_path, output_file_path
    module_name = ""
    input_file_path = ""
    output_file_path = ""

# Backward-compatible Stage A option retained for older callers. Stage A.4
# remains fail-closed and does not use text fallback for authoritative reports.
WP_ALLOW_TEXT_FALLBACK = os.environ.get("WP_ALLOW_TEXT_FALLBACK", "0").lower() in {
    "1", "true", "yes"
}
WP_FRONTEND_TIMEOUT = int(os.environ.get("WP_FRONTEND_TIMEOUT", "120"))

# Stage B.1 settings are preserved because Stage A and Stage B share this file.
STAGE_B_PROCESS_TIMEOUT = int(os.environ.get("STAGE_B_PROCESS_TIMEOUT", "120"))
STAGE_B_CACHE_DIR = os.environ.get("STAGE_B_CACHE_DIR", ".abducespec_cache/stageB")
STAGE_B_REQUIRE_FRAMAC_NORMALIZATION = os.environ.get(
    "STAGE_B_REQUIRE_FRAMAC_NORMALIZATION", "1"
).lower() not in {"0", "false", "no"}
STAGE_B_CONTEXT_RADIUS = int(os.environ.get("STAGE_B_CONTEXT_RADIUS", "2"))
STAGE_B_MAX_EVIDENCE_PER_FUNCTION = int(
    os.environ.get("STAGE_B_MAX_EVIDENCE_PER_FUNCTION", "20000")
)
STAGE_B_FRAMAC_ARGS = shlex.split(os.environ.get("STAGE_B_FRAMAC_ARGS", ""))
STAGE_B_MAX_FACTS_PER_GOAL = int(os.environ.get("STAGE_B_MAX_FACTS_PER_GOAL", "48"))
STAGE_B_MAX_INTERPROCEDURAL_ITERATIONS = int(
    os.environ.get("STAGE_B_MAX_INTERPROCEDURAL_ITERATIONS", "64")
)
STAGE_A_CACHE_DIR = os.environ.get("STAGE_A_CACHE_DIR", ".abducespec_cache/stageA")
# Very large functions are partitioned directly by source-level ACSL tags.
# No whole-function WP inventory pass is executed.
WP_PROPERTY_SHARD_COST_THRESHOLD = int(
    os.environ.get("WP_PROPERTY_SHARD_COST_THRESHOLD", "700")
)
WP_PROPERTY_BATCH_SIZE = max(1, int(os.environ.get("WP_PROPERTY_BATCH_SIZE", "12")))

"""Stage C settings kept separate from the frozen Stage A/B settings module.

Environment variables are intentionally optional.  Stage C is a deterministic
JSON transformation and never invokes Frama-C, a prover, an LLM, or mutation.
"""
from __future__ import annotations

import os


def _positive_int(name: str, default: int) -> int:
    raw = os.environ.get(name, "").strip()
    if not raw:
        return default
    try:
        value = int(raw)
    except ValueError as exc:  # fail early on a mistyped experiment setting
        raise RuntimeError(f"{name} must be an integer, got {raw!r}") from exc
    if value <= 0:
        raise RuntimeError(f"{name} must be positive, got {value}")
    return value


MAX_ATOMS_PER_GOAL = _positive_int("ABDUCESPEC_STAGE_C_MAX_ATOMS", 64)
MAX_INTERFACE_CANDIDATES = _positive_int("ABDUCESPEC_STAGE_C_MAX_INTERFACE_CANDIDATES", 12)
MAX_FAMILY_OBSERVATIONS = _positive_int("ABDUCESPEC_STAGE_C_MAX_FAMILY_OBSERVATIONS", 256)
BATCH_JOBS = _positive_int("ABDUCESPEC_STAGE_C_JOBS", max(1, min(8, os.cpu_count() or 1)))

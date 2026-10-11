"""Small deterministic utilities shared by Stage D."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Sequence


def canonical_json(value: Any) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def stable_hash(*parts: Any, prefix: str = "") -> str:
    payload = "\x1f".join(canonical_json(part) if isinstance(part, (dict, list, tuple)) else str(part) for part in parts)
    digest = hashlib.sha256(payload.encode("utf-8", errors="replace")).hexdigest()[:20]
    return f"{prefix}{digest}"


def sha256_file(path: str | os.PathLike[str]) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def load_json(path: str | os.PathLike[str]) -> Dict[str, Any]:
    with open(path, "r", encoding="utf-8") as handle:
        value = json.load(handle)
    if not isinstance(value, dict):
        raise ValueError(f"expected JSON object: {path}")
    return value


def dump_json(path: str | os.PathLike[str], value: Mapping[str, Any], *, compact: bool = False) -> None:
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("w", encoding="utf-8", newline="\n") as handle:
        if compact:
            json.dump(value, handle, sort_keys=False, separators=(",", ":"), ensure_ascii=False)
        else:
            json.dump(value, handle, sort_keys=False, indent=2, ensure_ascii=False)
            handle.write("\n")


def unique_preserve(values: Iterable[Any]) -> List[Any]:
    result: List[Any] = []
    seen = set()
    for value in values:
        marker = canonical_json(value) if isinstance(value, (dict, list, tuple)) else value
        if marker in seen:
            continue
        seen.add(marker)
        result.append(value)
    return result


def index_by(items: Iterable[Mapping[str, Any]], key: str) -> Dict[str, Mapping[str, Any]]:
    result: Dict[str, Mapping[str, Any]] = {}
    for item in items:
        value = str(item.get(key, ""))
        if value:
            result[value] = item
    return result


def safe_ratio(numerator: int, denominator: int) -> float:
    return 1.0 if denominator == 0 else numerator / denominator


def clamp(value: float, low: float, high: float) -> float:
    return max(low, min(high, value))

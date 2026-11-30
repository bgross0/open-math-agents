#!/usr/bin/env python3
"""Remove unrelated finite searches from a copied insertion certificate.

This is a source transformation, not verification. Every output requires a fresh
unmodified official checker run before it can be submitted.
"""

import hashlib
import json
import sys
from pathlib import Path


def prune(source: str) -> str:
    start = source.index("section -- TernaryRoots\n")
    end = source.index("section -- SharpBridge\n", start)
    result = source[:start] + source[end:]
    start = result.index("theorem H1_of_remaining {b3 b4 : ℕ}")
    end = result.index("\nend BalanceProfile\n", start)
    result = result[:start] + result[end:]
    for name in ("root_k1", "root_k2", "finite_k1", "finite_k2", "H1_of_remaining"):
        if name in result:
            raise ValueError(f"Removed declaration still referenced: {name}")
    if source.count("\n") - result.count("\n") != 43:
        raise ValueError("Unexpected source layout; expected exactly 43 removed lines")
    return result


if __name__ == "__main__":
    original = Path(sys.argv[1]).read_bytes()
    result = prune(original.decode()).encode()
    with Path(sys.argv[2]).open("xb") as output:
        output.write(result)
    print(json.dumps({
        "original_sha256": hashlib.sha256(original).hexdigest(),
        "pruned_sha256": hashlib.sha256(result).hexdigest(),
        "original_bytes": len(original),
        "pruned_bytes": len(result),
        "removed_lines": 43,
        "status": "candidate; full official verification required",
    }))

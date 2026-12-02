"""Fail if the type completeness of pysmt, as computed by pyright, is under FLOOR.

The score is the percentage of exported symbols whose type is fully known to a
type checker (`pyright --verifytypes`). Raise FLOOR when the score improves, so
that it never goes back down.
"""

from __future__ import annotations

import json
import subprocess
import sys

# Percentage: the score measured when the floor was last raised, rounded down
FLOOR = 28.6

# pyright exits with 1 whenever the score is under 100%, so only the JSON matters
proc = subprocess.run(
    ["pyright", "--verifytypes", "pysmt", "--ignoreexternal", "--outputjson"],
    capture_output=True,
    text=True,
    check=False,
)
try:
    report = json.loads(proc.stdout)
except json.JSONDecodeError:
    sys.exit(f"pyright did not produce a JSON report:\n{proc.stdout}{proc.stderr}")

completeness = report["typeCompleteness"]
score = 100 * completeness["completenessScore"]
counts = completeness["exportedSymbolCounts"]
print(
    f"Type completeness: {score:.1f}% (floor {FLOOR}%), exported symbols: "
    f"{counts['withKnownType']} known, {counts['withAmbiguousType']} ambiguous, "
    f"{counts['withUnknownType']} unknown"
)
if score < FLOOR:
    sys.exit(f"The type completeness dropped under the floor of {FLOOR}%")

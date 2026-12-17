"""Run the native-nodes benchmark: a filter pass, then the timed pass.

Usage: run.py OUTDIR [--reps N] [--core C] [--families A,B,...]

Each run is a fresh `bench.py` process pinned to one core with taskset. The
filter pass runs every instance once per mode with answer checks and decides
which instances are timed; the timed pass interleaves plain and native runs.
Results: OUTDIR/filter.json and OUTDIR/timings.csv, read by report.py.
With --families, only those families run (E covers E-value, E-core, E-itp);
report.py can then merge the directory over a full run.
"""

from __future__ import annotations

import argparse
import csv
import glob
import json
import os
import subprocess
import sys
from typing import Any

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
SMALL_SET = os.path.join(ROOT, "tests", "smtlib", "small_set")
OMT_DIR = os.path.join(ROOT, "tests", "smtlib", "omt")
# Quantified, string and model-checking sets are not representable natively
LOGIC_DIRS = sorted(d for d in os.listdir(SMALL_SET) if d.startswith("QF_"))

SLOW = 30.0  # seconds of plain end-to-end time
TRIVIAL = 0.010
TIMEOUT = 60

Key = tuple[str, str, str]


def run_one(key: Key, mode: str, core: int, check: bool) -> list[dict[str, Any]]:
    family, backend, inp = key
    cmd = ["taskset", "-c", str(core), sys.executable, os.path.join(HERE, "bench.py")]
    cmd += [mode, family, backend, inp] + (["--check"] if check else [])
    try:
        out = subprocess.run(
            cmd, capture_output=True, text=True, timeout=TIMEOUT, cwd=ROOT
        )
    except subprocess.TimeoutExpired:
        return [{"error": "Timeout"}]
    try:
        return json.loads(out.stdout)
    except json.JSONDecodeError:
        last = (out.stderr.strip().splitlines() or [f"exit code {out.returncode}"])[-1]
        return [{"error": "Crash: " + last[:200]}]


def e2e(rec: dict[str, Any]) -> float:
    return rec["build"] + rec["work"] + rec["results"]


def classify(plain: dict[str, Any], native: dict[str, Any]) -> str:
    """Decides whether an instance (or D sub-instance) is timed."""
    if "error" in plain:
        return "plain-error: " + plain["error"].split(":")[0]
    if e2e(plain) > SLOW:
        return "slow"
    if "error" in native:
        return "native-error: " + native["error"].split(":")[0]
    if plain["answer"] != native["answer"] or False in (
        plain["valid"],
        native["valid"],
    ):
        return "mismatch"
    if e2e(plain) < TRIVIAL:
        return "trivial"
    return "timed"


def files(dirs: list[str]) -> list[str]:
    out: list[str] = []
    for d in dirs:
        out += sorted(glob.glob(os.path.join(SMALL_SET, d, "*.smt2*")))
    return [os.path.relpath(f, ROOT) for f in out]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("outdir")
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--core", type=int, default=11)
    ap.add_argument("--families", default="A,B,C,D,E,F1,F2")
    args = ap.parse_args()
    os.makedirs(args.outdir, exist_ok=True)
    smt = files(LOGIC_DIRS)
    omt = [
        os.path.relpath(f, ROOT)
        for f in sorted(glob.glob(os.path.join(OMT_DIR, "*.smt2*")))
    ]
    bmcs = ["bmc-int", "bmc-bv"]
    omt += ["omt-int-4", "omt-int-8"]
    families = args.families.split(",")

    keys: list[Key] = [("A", "msat", f) for f in smt]
    keys += [("B", "msat", b) for b in bmcs]
    keys += [("C", s, f) for s in ("z3", "yices") for f in smt + bmcs]
    keys += [("D", "-", f) for f in smt + bmcs]
    keys += [("E-itp", "msat", "bmc-int")]
    keys += [("F1", "optimsat", f) for f in omt]
    keys += [("F2", o, f) for o in ("msat_incr", "msat_sua") for f in omt]
    keys = [k for k in keys if k[0].split("-")[0] in families]

    filt: dict[str, Any] = {}
    a_only: dict[str, Any] = {}  # A's filter results when only E needs them

    def filter_key(key: Key, filt: dict[str, Any] = filt) -> None:
        p = run_one(key, "plain", args.core, True)
        n = run_one(key, "native", args.core, True)
        if len(p) != len(n):  # one side failed before the per-rewriting records
            n = n * len(p) if len(n) == 1 else n
            p = p * len(n) if len(p) == 1 else p
        for pr, nr in zip(p, n, strict=True):
            sub = pr.get("sub") or nr.get("sub") or ""
            filt["|".join((*key, sub))] = {
                "status": classify(pr, nr),
                "plain": pr,
                "native": nr,
            }
        print(
            "filter",
            key,
            [v["status"] for k, v in filt.items() if k.startswith("|".join(key))],
            file=sys.stderr,
            flush=True,
        )

    for key in keys:
        filter_key(key)
    # E needs A's answers: values on sat files, cores on unsat files
    for f in smt if "E" in families else []:
        if "A" not in families:
            filter_key(("A", "msat", f), a_only)
        a = (filt if "A" in families else a_only)["|".join(("A", "msat", f, ""))]
        if a["status"] in ("timed", "trivial"):
            fam = "E-value" if a["plain"]["answer"] == "sat" else "E-core"
            keys.append((fam, "msat", f))
            filter_key((fam, "msat", f))
    with open(os.path.join(args.outdir, "filter.json"), "w") as fh:
        json.dump(filt, fh, indent=1)

    timed = [
        k
        for k in keys
        if any(
            v["status"] == "timed"
            for kk, v in filt.items()
            if kk.startswith("|".join(k) + "|")
        )
    ]
    print(
        f"timed pass: {len(timed)} instances x {args.reps} reps x 2 modes",
        file=sys.stderr,
    )
    with open(os.path.join(args.outdir, "timings.csv"), "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(
            [
                "family",
                "backend",
                "input",
                "sub",
                "mode",
                "rep",
                "build",
                "work",
                "results",
            ]
        )
        for i, key in enumerate(timed):
            for rep in range(args.reps):
                for mode in (
                    ("plain", "native") if rep % 2 == 0 else ("native", "plain")
                ):
                    for r in run_one(key, mode, args.core, False):
                        if "error" not in r:
                            w.writerow(
                                [
                                    *key,
                                    r.get("sub", ""),
                                    mode,
                                    rep,
                                    r["build"],
                                    r["work"],
                                    r["results"],
                                ]
                            )
            fh.flush()
            print(f"timed {i + 1}/{len(timed)} {key}", file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()

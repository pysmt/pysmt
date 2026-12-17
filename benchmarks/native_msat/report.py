"""Summarize a benchmark run as Markdown: per-family ratios and the verdict.

Usage: report.py OUTDIR [OUTDIR...]

A later OUTDIR replaces the families it contains (a run.py --families rerun).

Ratio = native median / plain median of the end-to-end time (build + work +
results) per instance; below 1 means native is faster. Families aggregate
instance ratios with the geometric mean.
"""

from __future__ import annotations

import csv
import json
import os
import sys
from collections import Counter, defaultdict
from statistics import geometric_mean, median

GAIN = {
    "A": "MathSAT, one query per file",
    "B": "MathSAT, incremental BMC",
    "E": "MathSAT results (values, cores, interpolants)",
    "F2": "Generic optimizers on MathSAT",
}
COST = {"C": "z3 and yices", "D": "pysmt rewritings", "F1": "OptiMathSAT"}
GAIN_MAX, COST_MAX, NOISE_MAX = 0.90, 1.50, 0.10
PHASES = ("build", "work", "results")


def family(f: str) -> str:
    return "E" if f.startswith("E-") else f


def spread(xs: list[float]) -> float:
    m = median(xs)
    return median(abs(x - m) for x in xs) / m if m else 0.0


def short(key: str) -> str:
    fam, backend, inp, sub = key.split("|")
    name = os.path.basename(inp).replace(".smt2", "").replace(".bz2", "")
    return " ".join(x for x in (fam, backend if backend != "-" else "", name, sub) if x)


def main(outdirs: list[str]) -> None:
    filt: dict[str, dict] = {}
    runs: dict[tuple[str, str], list[dict[str, float]]] = defaultdict(list)
    for outdir in outdirs:
        with open(os.path.join(outdir, "filter.json")) as fh:
            new = json.load(fh)
        fams = {k.split("|")[0] for k in new}
        filt = {k: v for k, v in filt.items() if k.split("|")[0] not in fams} | new
        runs = defaultdict(
            list, {k: v for k, v in runs.items() if k[0].split("|")[0] not in fams}
        )
        with open(os.path.join(outdir, "timings.csv")) as fh:
            for r in csv.DictReader(fh):
                key = "|".join((r["family"], r["backend"], r["input"], r["sub"]))
                runs[key, r["mode"]].append({p: float(r[p]) for p in PHASES})

    inst: dict[str, list[dict]] = defaultdict(list)
    for key, v in filt.items():
        if (
            v["status"] != "timed"
            or (key, "plain") not in runs
            or (key, "native") not in runs
        ):
            continue
        p, n = runs[key, "plain"], runs[key, "native"]
        pe, ne = [sum(r.values()) for r in p], [sum(r.values()) for r in n]
        ph = {}
        for phase in PHASES:
            pm, nm = median(r[phase] for r in p), median(r[phase] for r in n)
            ph[phase] = (pm, nm)
        inst[family(key.split("|")[0])].append(
            {
                "key": key,
                "plain": median(pe),
                "native": median(ne),
                "ratio": median(ne) / median(pe),
                "spread": max(spread(pe), spread(ne)),
                "phases": ph,
            }
        )

    fams: dict[str, dict] = {}
    for fam, xs in inst.items():
        phase_ratio = {}
        for phase in PHASES:
            rs = [
                x["phases"][phase][1] / x["phases"][phase][0]
                for x in xs
                if x["phases"][phase][0] > 1e-3 and x["phases"][phase][1] > 0
            ]
            phase_ratio[phase] = geometric_mean(rs) if rs else None
        fams[fam] = {
            "n": len(xs),
            "geomean": geometric_mean([x["ratio"] for x in xs]),
            "spread": median(x["spread"] for x in xs),
            "phases": phase_ratio,
            "best": min(xs, key=lambda x: x["ratio"]),
            "worst": max(xs, key=lambda x: x["ratio"]),
        }

    out = ["## Native MathSAT nodes: benchmark results", ""]
    out += [
        "| Family | Side | Instances | Geomean ratio | Build | Work | Results | Spread | Best | Worst |",
        "|---|---|---|---|---|---|---|---|---|---|",
    ]

    def fmt(x: float | None) -> str:
        return "n/a" if x is None else f"{x:.2f}"

    for fam, label in list(GAIN.items()) + list(COST.items()):
        side = "gain" if fam in GAIN else "cost"
        if fam not in fams:
            out.append(f"| {fam}: {label} | {side} | 0 | n/a | | | | | | |")
            continue
        s = fams[fam]
        ph = s["phases"]
        out.append(
            f"| {fam}: {label} | {side} | {s['n']} | **{s['geomean']:.2f}** | {fmt(ph['build'])} | "
            f"{fmt(ph['work'])} | {fmt(ph['results'])} | {100 * s['spread']:.1f}% | "
            f"{short(s['best']['key'])} ({s['best']['ratio']:.2f}) | "
            f"{short(s['worst']['key'])} ({s['worst']['ratio']:.2f}) |"
        )

    gain_fams = [f for f in GAIN if f in fams]
    gain = (
        geometric_mean([fams[f]["geomean"] for f in gain_fams]) if gain_fams else None
    )
    noisy = [f for f in fams if fams[f]["spread"] > NOISE_MAX]
    mism = sorted(k for k, v in filt.items() if v["status"] == "mismatch")
    cost_fail = [f for f in COST if f in fams and fams[f]["geomean"] > COST_MAX]
    out += ["", "### Verdict", ""]
    out.append(
        f"- Gain figure (geomean of {', '.join(gain_fams)}): **{fmt(gain)}** "
        f"(go needs at most {GAIN_MAX}, i.e. at least 10% faster)."
    )
    out.append(
        "- Cost families over 1.50: "
        + (", ".join(cost_fail) if cost_fail else "none")
        + "."
    )
    if noisy:
        out.append(
            f"- Families with spread over 10% (no reliable verdict): {', '.join(noisy)}."
        )
    go = gain is not None and gain <= GAIN_MAX and not cost_fail
    verdict = "GO" if go else "NO-GO"
    if mism:
        verdict += f", conditional on fixing {len(mism)} answer mismatch(es)"
    if noisy and any(f in noisy for f in list(GAIN) + cost_fail):
        verdict += " (affected by noise, see spread)"
    out.append(f"- **Verdict: {verdict}.**")

    out += ["", "### Instances", ""]
    counts: dict[str, Counter] = defaultdict(Counter)
    for k, v in filt.items():
        counts[family(k.split("|")[0])][v["status"].split(":")[0]] += 1
    out += [
        "| Family | "
        + " | ".join(
            ("timed", "trivial", "slow", "native-error", "plain-error", "mismatch")
        )
        + " |",
        "|---" * 7 + "|",
    ]
    for fam in list(GAIN) + list(COST):
        c = counts[fam]
        out.append(
            f"| {fam} | "
            + " | ".join(
                str(c[s])
                for s in (
                    "timed",
                    "trivial",
                    "slow",
                    "native-error",
                    "plain-error",
                    "mismatch",
                )
            )
            + " |"
        )
    errs = Counter(
        v["status"]
        for v in filt.values()
        if v["status"].startswith(("native-error", "plain-error"))
    )
    if errs:
        out += [
            "",
            "Errors by class: "
            + ", ".join(f"{k} ({n})" for k, n in errs.most_common())
            + ".",
        ]
    if mism:
        out += ["", "### Answer mismatches (bugs)", ""]
        for k in mism:
            v = filt[k]
            out.append(
                f"- {short(k)}: plain {v['plain'].get('answer')!s:.60} "
                f"(valid {v['plain'].get('valid')}), native {v['native'].get('answer')!s:.60} "
                f"(valid {v['native'].get('valid')})"
            )
    print("\n".join(out))


if __name__ == "__main__":
    main(sys.argv[1:])

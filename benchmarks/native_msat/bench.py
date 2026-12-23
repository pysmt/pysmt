"""Run one benchmark instance in one mode and print its timings as JSON.

Usage: bench.py MODE FAMILY BACKEND INPUT [--check]

MODE is plain (pysmt nodes) or native (NativeEnvironment("msat")). INPUT is an
SMT-LIB file or bmc-int/bmc-bv. With --check, answers are validated after the
timed phases. The output is a list of records (D yields one per rewriting).
"""

from __future__ import annotations

import json
import os
import sys
import time
from typing import TYPE_CHECKING, Any

from pysmt.environment import NativeEnvironment, pop_env, push_env
from pysmt.exceptions import PysmtInfinitesimalError, PysmtUnboundedOptimizationError
from pysmt.logics import QF_BV, QF_LIA, convert_logic_from_string
from pysmt.optimization.goal import MaximizationGoal, MinimizationGoal
from pysmt.rewritings import cnf, nnf
from pysmt.shortcuts import (
    BV,
    BVUGT,
    BVULT,
    GT,
    LT,
    And,
    BVAdd,
    BVSub,
    Equals,
    Iff,
    Implies,
    Int,
    Interpolator,
    Ite,
    Minus,
    Not,
    Optimizer,
    Plus,
    Solver,
    Symbol,
    UnsatCoreSolver,
    is_sat,
    is_valid,
    to_smtlib,
)
from pysmt.smtlib.parser import SmtLibParser
from pysmt.typing import INT, BVType

if TYPE_CHECKING:
    from collections.abc import Callable

    from pysmt.fnode import FNode

BMC_DEPTH = 60
BMC_FAIL_DEPTH = 40
BMC_VARS = 8


class Timer:
    """Accumulates wall time per phase."""

    def __init__(self) -> None:
        self.t = {"build": 0.0, "work": 0.0, "results": 0.0}

    def run(self, phase: str, fn: Callable[[], Any]) -> Any:
        start = time.perf_counter()
        res = fn()
        self.t[phase] += time.perf_counter() - start
        return res


# --- Inputs ---------------------------------------------------------------


def parse(path: str) -> tuple[list[FNode], list[FNode], Any]:
    """Returns the assertions, the declared constants and the goals of a file."""
    script = SmtLibParser().get_script_fname(path)
    asserts = [c.args[0] for c in script.commands if c.name == "assert"]
    decls = [
        c.args[0]
        for c in script.commands
        if c.name in ("declare-fun", "declare-const")
        and not c.args[0].symbol_type().is_function_type()
    ]
    _, goals = script.get_last_formula(return_optimizations=True)
    return asserts, decls, goals


def file_logic(path: str) -> Any:
    return convert_logic_from_string(os.path.basename(os.path.dirname(path)))


class BMC:
    """A counter and BMC_VARS accumulators; the property fails first at depth 40.

    Each step is a substitute() of the step-0 template, as BMC code usually does.
    """

    def __init__(self, kind: str) -> None:
        self.kind = kind
        if kind == "int":
            self.ty: Any = INT
            self.c, self.lt, self.gt = Int, LT, GT
            self.add, self.sub = Plus, Minus
        else:
            self.ty = BVType(16)
            self.c = lambda v: BV(v, 16)
            self.lt, self.gt, self.add, self.sub = BVULT, BVUGT, BVAdd, BVSub
        self.names = ["cnt"] + [f"x{i}" for i in range(BMC_VARS)]
        cur = [Symbol(n, self.ty) for n in self.names]
        nxt = [Symbol(n + "'", self.ty) for n in self.names]
        self.cur, self.nxt = cur, nxt
        c, xs = cur[0], cur[1:]
        trans = [Equals(nxt[0], self.add(c, self.c(1)))]
        for i, x in enumerate(xs):
            prev = xs[i - 1]
            upd = Ite(
                self.gt(prev, x), self.add(x, self.c(i + 1)), self.sub(x, self.c(1))
            )
            trans.append(Equals(nxt[i + 1], Ite(self.lt(c, self.c(100)), upd, x)))
        self.trans = And(trans)
        self.init = And([Equals(v, self.c(5 * i)) for i, v in enumerate(cur)])
        self.prop = self.lt(c, self.c(BMC_FAIL_DEPTH))

    def at(self, k: int) -> dict[FNode, FNode]:
        return {
            **{
                v: Symbol(f"{n}@{k}", self.ty)
                for v, n in zip(self.cur, self.names, strict=True)
            },
            **{
                v: Symbol(f"{n}@{k + 1}", self.ty)
                for v, n in zip(self.nxt, self.names, strict=True)
            },
        }

    def init_at0(self) -> FNode:
        return self.init.substitute(self.at(0))

    def trans_at(self, k: int) -> FNode:
        return self.trans.substitute(self.at(k))

    def bad_at(self, k: int) -> FNode:
        return Not(self.prop).substitute(self.at(k))

    def free_init_at0(self) -> FNode:
        bounds = [
            And(self.lt(self.c(-1), v), self.lt(v, self.c(10 * (i + 1))))
            for i, v in enumerate(self.cur)
        ]
        return And(bounds).substitute(self.at(0))

    def logic(self) -> Any:
        return QF_LIA if self.kind == "int" else QF_BV


# --- Families -------------------------------------------------------------


def model_ok(model: Any, f: FNode) -> bool:
    return model.get_value(f).is_true()


def one_query(backend: str, path: str, check: bool) -> list[dict]:
    """A and C on files: parse, solve, read the model."""
    t = Timer()
    asserts, _, _ = t.run("build", lambda: parse(path))
    f = t.run("build", lambda: And(asserts))
    with Solver(name=backend, logic=file_logic(path)) as s:
        res = t.run("work", lambda: (s.add_assertion(f), s.solve())[1])
        model = t.run("results", s.get_model) if res else None
    valid = model_ok(model, f) if check and model is not None else None
    return [dict(t.t, answer="sat" if res else "unsat", valid=valid)]


def bmc(backend: str, kind: str, check: bool) -> list[dict]:
    """B and C on the BMC unrolling: one incremental solver, depths 0..60."""
    t = Timer()
    m = t.run("build", lambda: BMC(kind))
    answers, models = [], []
    with Solver(name=backend, logic=m.logic()) as s:
        init = t.run("build", m.init_at0)
        t.run("work", lambda: s.add_assertion(init))
        for k in range(BMC_DEPTH + 1):
            bad = t.run("build", lambda k=k: m.bad_at(k))
            t.run("work", s.push)
            t.run("work", lambda bad=bad: s.add_assertion(bad))
            res = t.run("work", s.solve)
            answers.append("s" if res else "u")
            if res:
                models.append(t.run("results", lambda: dict(s.get_model())))
            t.run("work", lambda: s.pop())
            tr = t.run("build", lambda k=k: m.trans_at(k))
            t.run("work", lambda tr=tr: s.add_assertion(tr))
    answer = "".join(answers)
    valid = answer.index("s") == BMC_FAIL_DEPTH if check and "s" in answer else None
    return [dict(t.t, answer=answer, valid=valid)]


def rewritings(path: str, check: bool) -> list[dict]:
    """D: pysmt rewritings with no solver. One record per rewriting."""
    t0 = Timer()
    if path.startswith("bmc-"):
        m = t0.run("build", lambda: BMC(path[4:]))
        f = t0.run(
            "build",
            lambda: And([m.init_at0()] + [m.trans_at(k) for k in range(BMC_DEPTH)]),
        )
        decls = [
            Symbol(f"{n}@{k}", m.ty) for n in m.names for k in range(BMC_DEPTH + 1)
        ]
    else:
        asserts, decls, _ = t0.run("build", lambda: parse(path))
        f = t0.run("build", lambda: And(asserts))
    ren = {v: Symbol(v.symbol_name() + "_r", v.symbol_type()) for v in decls}
    steps: list[tuple[str, Callable[[], Any]]] = [
        ("fv", lambda: len(f.get_free_variables())),
        ("simplify", lambda: f.simplify()),
        ("substitute", lambda: f.substitute(ren)),
        ("nnf", lambda: nnf(f)),
        ("cnf", lambda: cnf(f)),
        ("smtlib", lambda: len(to_smtlib(f, daggify=True))),
    ]
    out = []
    for name, fn in steps:
        t = Timer()
        t.t["build"] = t0.t["build"]
        try:
            res = t.run("work", fn)
        except Exception as ex:
            out.append(dict(t.t, sub=name, error=type(ex).__name__))
            continue
        answer = res if name == "fv" else None
        valid = None
        if check and name in ("simplify", "nnf"):
            valid = is_valid(Iff(f, res), solver_name="msat")
        out.append(dict(t.t, sub=name, answer=answer, valid=valid))
    return out


def get_values(path: str, check: bool) -> list[dict]:
    """E: get_value on every declared constant of a sat file."""
    t = Timer()
    asserts, decls, _ = t.run("build", lambda: parse(path))
    f = t.run("build", lambda: And(asserts))
    with Solver(name="msat", logic=file_logic(path)) as s:
        res = t.run("work", lambda: (s.add_assertion(f), s.solve())[1])
        vals = (
            t.run("results", lambda: {v: s.get_value(v) for v in decls}) if res else {}
        )
    valid = None
    if check and res:
        eqs = And(
            [
                Iff(v, c) if v.symbol_type().is_bool_type() else Equals(v, c)
                for v, c in vals.items()
            ]
        )
        valid = is_sat(And(eqs, f), solver_name="msat") if vals else None
    return [dict(t.t, answer="sat" if res else "unsat", valid=valid)]


def unsat_core(path: str, check: bool) -> list[dict]:
    """E: unsat core over the assertions of an unsat file."""
    t = Timer()
    asserts, _, _ = t.run("build", lambda: parse(path))
    with UnsatCoreSolver(name="msat", logic=file_logic(path)) as s:
        res = t.run(
            "work", lambda: ([s.add_assertion(a) for a in asserts], s.solve())[1]
        )
        core = t.run("results", s.get_unsat_core) if not res else None
    valid = (
        (not is_sat(And(core), solver_name="msat"))
        if check and core is not None
        else None
    )
    return [dict(t.t, answer="sat" if res else "unsat", valid=valid)]


def interpolants(check: bool) -> list[dict]:
    """E: interpolants of unsat BMC steps, split in the middle."""
    t = Timer()
    m = t.run("build", lambda: BMC("int"))
    valid: bool | None = True if check else None
    with Interpolator(name="msat", logic=QF_LIA) as itp:
        for k in (10, 20, 30):
            h = k // 2
            a = t.run(
                "build",
                lambda h=h: And([m.init_at0()] + [m.trans_at(i) for i in range(h)]),
            )
            b = t.run(
                "build",
                lambda h=h, k=k: And(
                    [m.trans_at(i) for i in range(h, k)] + [m.bad_at(k)]
                ),
            )
            i = t.run("work", lambda a=a, b=b: itp.binary_interpolant(a, b))
            if check:
                valid = (
                    valid
                    and is_valid(Implies(a, i), solver_name="msat")
                    and not is_sat(And(i, b), solver_name="msat")
                )
    return [dict(t.t, answer="unsat", valid=valid)]


def optimize(backend: str, path: str, check: bool) -> list[dict]:
    """F1 and F2: optimize the goals of an OMT file (boxed when there are several).

    omt-int-N is the int BMC unrolled to depth N from a free initial state,
    maximizing the last accumulator and minimizing the first one at depth N.
    """
    t = Timer()
    if path.startswith("omt-"):
        depth = int(path.split("-")[2])
        m = t.run("build", lambda: BMC("int"))
        f = t.run(
            "build",
            lambda: And([m.free_init_at0()] + [m.trans_at(k) for k in range(depth)]),
        )
        last = m.at(depth - 1)
        goals = t.run(
            "build",
            lambda: (
                MaximizationGoal(last[m.nxt[-1]]),
                MinimizationGoal(last[m.nxt[1]]),
            ),
        )
    else:
        asserts, _, goals = t.run("build", lambda: parse(path))
        f = t.run("build", lambda: And(asserts))
    with Optimizer(name=backend) as opt:
        t.run("work", lambda: opt.add_assertion(f))
        try:
            if len(goals) == 1:
                r = t.run("work", lambda: opt.optimize(goals[0]))
                vals = None if r is None else [r[1]]
            else:
                r = t.run("work", lambda: opt.boxed_optimize(list(goals)))
                vals = None if r is None else [r[g][1] for g in goals]
            answer: Any = (
                "unsat" if vals is None else [str(v.constant_value()) for v in vals]
            )
        except (PysmtUnboundedOptimizationError, PysmtInfinitesimalError) as ex:
            answer = type(ex).__name__
    return [dict(t.t, answer=answer, valid=None)]


def main(argv: list[str]) -> None:
    mode, family, backend, inp = argv[:4]
    check = "--check" in argv
    if mode == "native":
        env = NativeEnvironment("msat")
        pop_env()
        push_env(env)
    try:
        if family in ("A", "C") and inp.startswith("bmc-"):
            recs = bmc(backend, inp[4:], check)
        elif family in ("A", "C"):
            recs = one_query(backend, inp, check)
        elif family == "B":
            recs = bmc(backend, inp[4:], check)
        elif family == "D":
            recs = rewritings(inp, check)
        elif family == "E-value":
            recs = get_values(inp, check)
        elif family == "E-core":
            recs = unsat_core(inp, check)
        elif family == "E-itp":
            recs = interpolants(check)
        elif family in ("F1", "F2"):
            recs = optimize(backend, inp, check)
        else:
            raise ValueError(family)
    except Exception as ex:
        recs = [{"error": f"{type(ex).__name__}: {str(ex)[:200]}"}]
    json.dump(recs, sys.stdout)


if __name__ == "__main__":
    main(sys.argv[1:])

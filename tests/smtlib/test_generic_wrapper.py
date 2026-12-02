#
# This file is part of pySMT.
#
#   Copyright 2014 Andrea Micheli and Marco Gario
#
#   Licensed under the Apache License, Version 2.0 (the "License");
#   you may not use this file except in compliance with the License.
#   You may obtain a copy of the License at
#
#       http://www.apache.org/licenses/LICENSE-2.0
#
#   Unless required by applicable law or agreed to in writing, software
#   distributed under the License is distributed on an "AS IS" BASIS,
#   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
#   See the License for the specific language governing permissions and
#   limitations under the License.
#
from __future__ import annotations

import os
from fractions import Fraction
from unittest import skipIf

from pysmt.exceptions import (
    NoSolverAvailableError,
    SolverRedefinitionError,
    UnknownSolverAnswerError,
)
from pysmt.logics import LIA, QF_BOOL, QF_LRA, QF_UFBV, QF_UFLIA, QF_UFLIRA, QF_UFLRA
from pysmt.shortcuts import (
    GT,
    LE,
    LT,
    TRUE,
    And,
    Equals,
    ForAll,
    Function,
    FunctionType,
    Implies,
    Int,
    Not,
    Plus,
    Real,
    Solver,
    Symbol,
    Type,
    get_env,
    is_sat,
    is_valid,
)
from pysmt.smtlib.solver import SmtLibSolver
from pysmt.typing import BOOL, INT, REAL
from tests import TestCase, main
from tests.examples import get_example_formulae

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
ALL_WRAPPERS = []

fnames: list[str]
for _1, _2, fnames in os.walk(BASE_DIR):
    for f in fnames:
        if f.endswith(".solver.sh"):
            name = os.path.basename(f)
            path = os.path.join(BASE_DIR, "bin/" + f)
            ALL_WRAPPERS.append((name, path))


class TestGenericWrapper(TestCase):
    def setUp(self):
        TestCase.setUp(self)

        self.all_solvers = []
        for name, path in ALL_WRAPPERS:
            self.env.factory.add_generic_solver(
                name, [path], [QF_UFLRA, QF_UFLIA, QF_UFBV]
            )
            self.all_solvers.append(name)

    @skipIf(len(ALL_WRAPPERS) == 0, "No wrapper available")
    def test_generic_wrapper_basic(self):
        a = Symbol("A", BOOL)
        f = And(a, Not(a))

        for n in self.all_solvers:
            with Solver(name=n, logic=QF_BOOL) as s:
                s.add_assertion(f)
                res = s.solve()
                self.assertFalse(res)

    @skipIf(len(ALL_WRAPPERS) == 0, "No wrapper available")
    def test_generic_wrapper_enable_debug(self):
        a = Symbol("A", BOOL)
        f = And(a, Not(a))

        for n in self.all_solvers:
            with Solver(
                name=n, logic=QF_BOOL, solver_options={"debug_interaction": True}
            ) as s:
                s.add_assertion(f)
                res = s.solve()
                self.assertFalse(res)

    @skipIf(len(ALL_WRAPPERS) == 0, "No wrapper available")
    def test_generic_wrapper_model(self):
        a = Symbol("A", BOOL)
        b = Symbol("B", BOOL)
        f = And(a, Not(b))

        for n in self.all_solvers:
            with Solver(name=n, logic=QF_BOOL) as s:
                s.add_assertion(f)
                res = s.solve()
                self.assertTrue(res)

                self.assertFalse(s.get_py_value(b))
                self.assertTrue(s.get_py_value(a))

    @skipIf(len(ALL_WRAPPERS) == 0, "No wrapper available")
    def test_generic_wrapper_eager_model(self):
        a = Symbol("A", BOOL)
        b = Symbol("B", BOOL)
        f = And(a, Not(b))

        for n in self.all_solvers:
            model = None
            with Solver(name=n, logic=QF_BOOL) as s:
                s.add_assertion(f)
                res = s.solve()
                self.assertTrue(res)
                model = s.get_model()

            self.assertFalse(model.get_value(b).is_true())
            self.assertTrue(model.get_value(a).is_true())

    @skipIf(len(ALL_WRAPPERS) == 0, "No wrapper available")
    def test_generic_wrapper_model_env_unused_vars(self):
        a = Symbol("A", BOOL)
        b = Symbol("B", BOOL)
        c = Symbol("C", BOOL)
        d = Symbol("D", BOOL)
        unused = And(c, d)  # noqa: F841
        f = And(a, Not(b))

        for n in self.all_solvers:
            model = None
            with Solver(name=n, logic=QF_BOOL) as s:
                s.add_assertion(f)
                res = s.solve()
                self.assertTrue(res)
                model = s.get_model()

            self.assertFalse(model.get_value(b).is_true())
            self.assertTrue(model.get_value(a).is_true())

    @skipIf(len(ALL_WRAPPERS) == 0, "No wrapper available")
    def test_custom_types(self):
        A = Type("A", 0)
        a, b = Symbol("a", A), Symbol("b", A)
        p = Symbol("p", INT)
        fun = Symbol("g", FunctionType(A, [INT, A]))
        app = Function(fun, [p, b])
        f_a = Equals(a, app)
        for n in self.all_solvers:
            with Solver(name=n, logic=QF_UFLIA) as s:
                s.add_assertion(f_a)
                res = s.solve()
                self.assertTrue(res)

    @skipIf("z3.solver.sh" not in dict(ALL_WRAPPERS), "z3 wrapper not available")
    def test_quoted_custom_types(self):
        A = Type("my sort", 0)
        L = Type("my list", 1)
        LA = self.env.type_manager.get_type_instance(L, A)
        LI = self.env.type_manager.get_type_instance(L, INT)
        a, b = Symbol("a", A), Symbol("b", A)
        la1, la2 = Symbol("la1", LA), Symbol("la2", LA)
        li1, li2 = Symbol("li1", LI), Symbol("li2", LI)
        f = And(Equals(a, b), Equals(la1, la2), Equals(li1, li2))
        with Solver(name="z3.solver.sh", logic=QF_UFLIA) as s:
            assert isinstance(s, SmtLibSolver)
            s.add_assertion(f)
            self.assertTrue(s.solve())
            # one declare-sort per declaration, not per instance
            self.assertEqual(s.declared_sorts[-1], {A.decl, L})

    @skipIf(len(ALL_WRAPPERS) == 0, "No wrapper available")
    def test_examples(self):
        for name in self.all_solvers:
            for example in get_example_formulae():
                f = example.expr
                try:
                    v = is_valid(f, solver_name=name)
                    s = is_sat(f, solver_name=name)
                    self.assertEqual(example.is_valid, v, f)
                    self.assertEqual(example.is_sat, s, f)
                except NoSolverAvailableError:
                    # The solver does not support the specified logic
                    continue
                except UnknownSolverAnswerError:
                    # MathSAT does not deal with UF with boolean args.
                    # This is handled via the native API, but not via the
                    # SMT-LIB Wrapper
                    self.assertTrue(name == "mathsat.solver.sh", name)

    def _check_renamed_symbols_kept_apart(self, user_first):
        for n in self.all_solvers:
            with Solver(name=n, logic=QF_UFLIA) as s:
                if user_first:
                    user = Symbol("pysmt_renamed_0", INT)
                    s.add_assertion(Equals(user, Int(1)))
                    bad = Symbol("a|b", INT)
                    s.add_assertion(Equals(bad, Int(2)))
                else:
                    bad = Symbol("a|b", INT)
                    s.add_assertion(Equals(bad, Int(2)))
                    # a|b already took pysmt_renamed_0, so the user symbol is renamed
                    user = Symbol("pysmt_renamed_0", INT)
                    s.add_assertion(Equals(user, Int(1)))
                self.assertTrue(s.solve())
                self.assertEqual(s.get_value(bad), Int(2))
                self.assertEqual(s.get_value(user), Int(1))
                model = s.get_model()
                self.assertEqual(model.get_value(bad), Int(2))
                self.assertEqual(model.get_value(user), Int(1))

    @skipIf(len(ALL_WRAPPERS) == 0, "No wrapper available")
    def test_renamed_symbol_declared_first(self):
        self._check_renamed_symbols_kept_apart(user_first=False)

    @skipIf(len(ALL_WRAPPERS) == 0, "No wrapper available")
    def test_renamed_symbol_declared_last(self):
        self._check_renamed_symbols_kept_apart(user_first=True)

    @skipIf("z3.solver.sh" not in dict(ALL_WRAPPERS), "z3 wrapper not available")
    def test_renamed_quantifier_binder(self):
        self.env.factory.add_generic_solver(
            "z3_lia", [dict(ALL_WRAPPERS)["z3.solver.sh"]], [LIA]
        )
        x = Symbol("x", INT)
        y = Symbol("x|y", INT)
        f = ForAll([y], GT(Plus(y, Int(1)), y))
        with Solver(name="z3_lia", logic=LIA) as s:
            s.add_assertion(And(f, Equals(x, Int(3))))
            self.assertTrue(s.solve())
            self.assertEqual(s.get_value(x), Int(3))
        self.assertFalse(is_sat(Not(f), solver_name="z3_lia"))

    def test_redefinition(self):
        env = get_env()
        env.factory.add_generic_solver(
            "test__redefinition", ["/tmp/nonexistent"], [QF_UFLIRA]
        )
        with self.assertRaises(SolverRedefinitionError):
            env.factory.add_generic_solver(
                "test__redefinition", ["/tmp/nonexistent"], [QF_UFLIRA]
            )

    @skipIf(len(ALL_WRAPPERS) == 0, "No wrapper available")
    def test_reals(self):
        f = And(LT(Symbol("x", REAL), Real(2)), LE(Symbol("x", REAL), Real(3)))
        for n in self.all_solvers:
            with Solver(name=n, logic=QF_UFLRA) as s:
                s.add_assertion(f)
                res = s.solve()
                self.assertTrue(res)

    @skipIf(len(ALL_WRAPPERS) == 0, "No wrapper available")
    def test_ints(self):
        f = And(LT(Symbol("x", INT), Int(2)), GT(Symbol("x", INT), Int(2)))
        for n in self.all_solvers:
            with Solver(name=n, logic=QF_UFLIA) as s:
                s.add_assertion(f)
                res = s.solve()
                self.assertFalse(res)

    @skipIf(len(ALL_WRAPPERS) == 0, "No wrapper available")
    def test_clear_pop_smtlibsolver(self):
        for n in self.all_solvers:
            with Solver(name=n, logic=QF_LRA) as s:
                x1, x2 = [Symbol(var, REAL) for var in ["x1", "x2"]]
                init = LT(Plus(x1, Real(-1), x2), Real(Fraction(1, 4)))
                invar = TRUE()
                safe = LT(Plus(x1, x2), Real(8))
                invar_init = And(invar, init)
                iv_imp = Implies(invar, safe)

                self.assertFalse(s.is_unsat(invar_init))
                self.assertFalse(s.is_valid(iv_imp))


if __name__ == "__main__":
    main()

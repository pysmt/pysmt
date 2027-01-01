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

from pysmt.constants import Fraction
from pysmt.exceptions import (
    ConvertExpressionError,
    NonLinearError,
    SolverReturnedUnknownResultError,
)
from pysmt.logics import QF_NIA, QF_NRA
from pysmt.oracles import get_logic
from pysmt.shortcuts import (
    GT,
    LT,
    TRUE,
    And,
    Div,
    Equals,
    FreshSymbol,
    Int,
    Minus,
    Not,
    Plus,
    Pow,
    Real,
    Solver,
    Symbol,
    Times,
    is_sat,
)
from pysmt.typing import INT, REAL
from tests import TestCase, main, skipIfNoSolverForLogic, skipIfSolverNotAvailable


class TestNonLinear(TestCase):
    def test_times(self):
        x = FreshSymbol(REAL)
        f = Equals(Times(x, x), x)
        for sname in self.env.factory.all_solvers(logic=QF_NRA):
            with Solver(name=sname, logic=QF_NRA) as s:
                self.assertTrue(s.is_sat(f), sname)

    def test_div(self):
        x = FreshSymbol(REAL)
        f = Equals(Div(x, x), x)
        for sname in self.env.factory.all_solvers(logic=QF_NRA):
            with Solver(name=sname, logic=QF_NRA) as s:
                self.assertTrue(s.is_sat(f), sname)

    @skipIfSolverNotAvailable("z3")
    def test_irrational(self):
        x = FreshSymbol(REAL)
        f = Equals(Times(x, x), Real(2))
        with Solver(name="z3", logic=QF_NRA) as s:
            self.assertTrue(s.is_sat(f))
            model = s.get_model()
            xval = model[x]
            self.assertTrue(xval.is_algebraic_constant())
            # There are two solutions, that only differ by sign
            # we take the positive one
            x_approx_val = abs(xval.algebraic_approx_value())
            approx = Fraction(3109888511975, 2199023255552)
            # We only get an approximation of the actual value.
            # We check that the error of the approximation is within
            # the precision (default is 10 digits)
            err = abs(x_approx_val - approx)
            self.assertTrue(err < 0.00000000001, err)

    @skipIfSolverNotAvailable("z3")
    def test_simplify_irrational(self):
        x, y = Symbol("x", REAL), Symbol("y", REAL)
        with Solver(name="z3") as solver:
            solver.add_assertion(And(GT(x, Real(0)), GT(y, Real(0))))
            solver.add_assertion(Equals(Times(x, x), Real(2)))
            solver.add_assertion(Equals(Times(y, y), Real(3)))
            self.assertTrue(solver.solve())
            values = {v: solver.get_value(v) for v in (x, y)}
        self.assertTrue(all(v.is_algebraic_constant() for v in values.values()))

        for f, approx in (
            (Plus(x, Real(1)), 2.414213562373),
            (Plus(x, y), 3.146264369941),
            (Minus(x, Real(1)), 0.414213562373),
            (Minus(Real(1), x), -0.414213562373),
            (Times(x, Real(3)), 4.242640687119),
            (Div(x, Real(3)), 0.471404520791),
            (Div(Real(3), x), 2.121320343559),
            (Div(x, y), 0.816496580927),
            (Pow(Plus(x, Real(1)), Real(3)), 14.071067811865),
            (Pow(Plus(x, Real(1)), Real(-1)), 0.414213562373),
        ):
            res = f.substitute(values).simplify()
            self.assertTrue(res.is_algebraic_constant(), f)
            self.assertAlmostEqual(float(res.algebraic_approx_value(15)), approx)
            # Comparisons use the exact value
            low, high = Real(approx - 1e-9), Real(approx + 1e-9)
            g = And(LT(low, f), LT(f, high), Not(Equals(f, low)))
            self.assertEqual(g.substitute(values).simplify(), TRUE())

        for f, expected in (
            (Times(x, x), Real(2)),
            (Minus(x, x), Real(0)),
            (Plus(x, Times(x, Real(-1))), Real(0)),
            (Div(Times(x, Real(3)), x), Real(3)),
            (Times(Plus(x, Real(1)), Minus(x, Real(1))), Real(1)),
            (Pow(Plus(x, Real(0)), Real(-2)), Real(Fraction(1, 2))),
        ):
            self.assertEqual(f.substitute(values).simplify(), expected, f)

    def test_oracle(self):
        x = FreshSymbol(REAL)
        f = Equals(Times(x, x), Real(2))
        logic = get_logic(f)
        self.assertFalse(logic.theory.linear)

    def test_unknownresult(self):
        x = FreshSymbol(REAL)
        # 4.0 rather than 2.0: the point here is which solvers reject
        # nonlinear arithmetic, not who can represent an algebraic number.
        f = Equals(Times(x, x), Real(4))
        for sname in self.env.factory.all_solvers():
            if sname in ["bdd", "picosat", "btor"]:
                with Solver(name=sname) as s, self.assertRaises(ConvertExpressionError):
                    s.is_sat(f)
            elif sname == "yices":
                with Solver(name=sname) as s, self.assertRaises(NonLinearError):
                    s.is_sat(f)
            else:
                with Solver(name=sname, logic=QF_NRA) as s:
                    self.assertTrue(s.is_sat(f), sname)
                    self.assertIn(QF_NRA, s.LOGICS, sname)

    def test_integer(self):
        x = FreshSymbol(INT)
        f1 = Equals(Times(x, x), Int(2))
        f2 = Equals(Times(x, x), Int(16))
        for sname in self.env.factory.all_solvers(logic=QF_NIA):
            for f, expected in ((f1, False), (f2, True)):
                with Solver(name=sname, logic=QF_NIA) as s:
                    try:
                        self.assertEqual(expected, s.is_sat(f), (sname, f))
                    except SolverReturnedUnknownResultError:
                        pass

    @skipIfSolverNotAvailable("z3")
    def test_div_pow(self):
        x = FreshSymbol(REAL)
        f = Equals(Times(Real(4), Pow(x, Real(-1))), Real(2))
        try:
            self.assertTrue(is_sat(f))
        except SolverReturnedUnknownResultError:
            pass

        f = Equals(Div(Real(4), x), Real(2))
        try:
            self.assertTrue(is_sat(f, solver_name="z3"))
        except SolverReturnedUnknownResultError:
            pass

        f = Equals(Times(x, x), Real(16))
        try:
            self.assertTrue(is_sat(f))
        except SolverReturnedUnknownResultError:
            pass

    @skipIfNoSolverForLogic(QF_NRA)
    def test_div_by_0(self):
        varA = Symbol("A", REAL)
        varB = Symbol("B", REAL)

        f = And(Equals(varA, varB), Not(Equals(Div(varA, Real(0)), Div(varB, Real(0)))))

        self.assertUnsat(f)


if __name__ == "__main__":
    main()

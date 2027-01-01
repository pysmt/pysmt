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

import pytest

import pysmt.operators as op
from pysmt.constants import Fraction
from pysmt.environment import get_env
from pysmt.exceptions import ConvertExpressionError, NoSolverAvailableError
from pysmt.logics import QF_BOOL
from pysmt.shortcuts import (
    FALSE,
    TRUE,
    And,
    Array,
    Div,
    Equals,
    Iff,
    Int,
    Minus,
    Not,
    Or,
    Plus,
    Pow,
    Real,
    Store,
    StrCharAt,
    StrIndexOf,
    String,
    StrSubstr,
    StrToInt,
    Symbol,
    Times,
)
from pysmt.simplifier import BddSimplifier
from pysmt.typing import INT, REAL
from tests import TestCase, main, skipIfSolverNotAvailable
from tests.examples import get_example_formulae


class TestSimplify(TestCase):
    @pytest.mark.slow
    @skipIfSolverNotAvailable("z3")
    @skipIfSolverNotAvailable("cvc5")
    def test_simplify_qf(self):
        simp = get_env().simplifier
        for f, _, _, logic in get_example_formulae():
            if logic.is_quantified():
                continue
            sname = "z3" if not logic.theory.strings else "cvc5"
            simp.validate_simplifications = sname
            sf = f.simplify()
            simp.validate_simplifications = None
            self.assertValid(
                Iff(f, sf),
                solver_name=sname,
                msg="Simplification did not provide equivalent "
                + f"result:\n f= {f}\n sf = {sf}",
            )

    @pytest.mark.slow
    @skipIfSolverNotAvailable("z3")
    def test_simplify_q(self):
        simp = get_env().simplifier
        for f, _, _, logic in get_example_formulae():
            if logic.quantifier_free:
                continue
            simp.validate_simplifications = "z3"
            sf = f.simplify()
            simp.validate_simplifications = None
            self.assertValid(
                Iff(f, sf),
                solver_name="z3",
                msg="Simplification did not provide equivalent "
                + f"result:\n f= {f}\n sf = {sf}",
            )

    def test_array_value(self):
        a1 = Array(INT, Int(0), {Int(12): Int(10)})
        a2 = Store(Array(INT, Int(0)), Int(12), Int(10))
        self.assertEqual(a1, a2.simplify())

    def test_pow(self):
        for base, exp, expected in (
            (Int(2), Int(3), Fraction(8)),
            (Int(3), Int(-1), Fraction(1, 3)),
            (Int(-2), Int(-3), Fraction(-1, 8)),
            (Int(10), Int(30), Fraction(10**30)),
            (Int(0), Int(0), Fraction(1)),
            (Real(Fraction(2, 3)), Real(-2), Fraction(9, 4)),
            (Real(Fraction(8, 27)), Real(Fraction(2, 3)), Fraction(4, 9)),
            (Real(Fraction(1, 4)), Real(Fraction(-1, 2)), Fraction(2)),
            (Real(7**90), Real(Fraction(1, 3)), Fraction(7**30)),
        ):
            res = Real(expected)
            self.assertEqual(Pow(base, exp), res)
            # The base becomes a constant only when simplifying
            x = Symbol(f"x_{base.get_type()}", base.get_type())
            f = Pow(x, exp).substitute({x: base})
            self.assertEqual(f.simplify(), res)
            f = Pow(Plus(base, x), exp).substitute({x: Minus(x, x)})
            self.assertEqual(f.simplify(), res)
            self.assertEqual(f.simplify().get_type(), f.get_type())

    def test_pow_without_rational_value(self):
        for base, exp in (
            (Real(2), Real(Fraction(1, 2))),
            (Real(Fraction(4, 3)), Real(Fraction(1, 2))),
            (Real(-8), Real(Fraction(1, 3))),
            (Real(0), Real(-1)),
            (Real(2), Real(Fraction(1, 10**6))),
        ):
            f = Pow(base, exp)
            self.assertEqual(f.node_type(), op.POW)
            self.assertEqual(f.simplify(), f)

        x = Symbol("x", INT)
        f = Pow(x, Int(-1)).substitute({x: Int(0)})
        self.assertEqual(f.simplify().node_type(), op.POW)

        # It is not TRUE or FALSE
        root = Pow(Real(2), Real(Fraction(1, 2)))
        self.assertFalse(Equals(Times(root, root), Real(2)).simplify().is_constant())

    @skipIfSolverNotAvailable("bdd")
    def test_bdd_simplify(self):
        s = BddSimplifier()
        for f, _, _, logic in get_example_formulae():
            if logic == QF_BOOL:
                fprime = s.simplify(f)
                self.assertValid(Iff(fprime, f))

        s = BddSimplifier()
        try:
            # Any solver name enables the validation: BddSimplifier picks the solver
            s.validate_simplifications = "z3"
        except ValueError:
            self.assertTrue(len(self.env.factory.all_solvers()) == 1)
        for f, _, _, logic in get_example_formulae():
            if logic == QF_BOOL:
                fprime = s.simplify(f)
                self.assertValid(Iff(fprime, f))

    @skipIfSolverNotAvailable("bdd")
    @skipIfSolverNotAvailable("z3")
    def test_bdd_simplify_bool_abs(self):
        s = BddSimplifier()
        for f, _, _, logic in get_example_formulae():
            if not logic.theory.linear:
                continue
            if logic != QF_BOOL:
                with self.assertRaises(ConvertExpressionError):
                    s.simplify(f)

        s = BddSimplifier(bool_abstraction=True)
        for f, _, _, logic in get_example_formulae():
            if logic.quantifier_free:
                fprime = s.simplify(f)
                try:
                    self.assertValid(Iff(fprime, f))
                except NoSolverAvailableError:
                    pass

        s = BddSimplifier(bool_abstraction=True)
        f = And(Equals(Plus(Int(5), Int(1)), Int(6)), Symbol("x"))
        fs = s.simplify(f)
        self.assertEqual(fs, Symbol("x"))

    def test_times_one(self):
        r = Symbol("r", REAL)
        f = Times(r, r, Real(1))
        f = f.simplify()
        self.assertNotIn(Real(1), f.args())

    @skipIfSolverNotAvailable("z3")
    def test_plus_negatives(self):
        r0 = Symbol("r0", REAL)
        r1 = Symbol("r1", REAL)
        p_1 = Real(1)
        m_1 = Real(-1)
        p_2 = Real(2)
        m_4 = Real(-4)

        # 4 * r0 + (-1) * r1 + 2 - 4
        neg_r1 = Times(m_1, r1)
        m_4_r0 = Times(Real(4), r0)
        expr = Plus(m_4_r0, neg_r1, p_2, m_4)
        res = expr.simplify()
        self.assertValid(Equals(expr, res))
        stack = [res]
        while stack:
            curr = stack.pop()
            if curr.is_plus() or curr.is_minus() or curr.is_times():
                stack.extend(curr.args())
            elif curr.is_constant():
                self.assertNotEqual(curr, m_1)
                self.assertNotEqual(curr, p_1)
            elif not curr.is_symbol():
                # unexpected expression type.
                self.assertTrue(False)

    @skipIfSolverNotAvailable("z3")
    def test_sum_all_negatives(self):
        r0 = Symbol("r0", REAL)
        r1 = Symbol("r1", REAL)
        m_1 = Real(-1)

        # -4 * r0 + (-1) * r1
        neg_r1 = Times(m_1, r1)
        m_4_r0 = Times(Real(-4), r0)
        expr = Plus(m_4_r0, neg_r1)
        res = expr.simplify()
        self.assertValid(Equals(expr, res))

    @skipIfSolverNotAvailable("z3")
    def test_plus_algebraic(self):
        from pysmt.constants import Numeral

        env = get_env()
        mgr = env.formula_manager
        r0 = Symbol("r0", REAL)
        p_2 = Real(2)
        m_5 = mgr._Algebraic(Numeral(-5))
        m_3 = mgr._Algebraic(Numeral(-3))

        # r0 + 2 - 5
        expr = Plus(r0, p_2, m_5)
        res = expr.simplify()
        self.assertValid(Equals(expr, res))
        self.assertIn(m_3, res.args())

    @skipIfSolverNotAvailable("z3")
    def test_times_algebraic(self):
        from pysmt.constants import Numeral

        env = get_env()
        mgr = env.formula_manager
        r0 = Symbol("r0", REAL)
        p_2 = Real(2)
        m_5 = mgr._Algebraic(Numeral(-5))
        m_10 = mgr._Algebraic(Numeral(-10))

        # -5 * r0 * 2
        expr = Times(m_5, r0, p_2)
        res = expr.simplify()
        self.assertValid(Equals(expr, res))
        self.assertIn(m_10, res.args())

    def test_and_flattening(self):
        x, y, z = (Symbol(name) for name in "xyz")
        f1 = And(x, y, z)
        f2 = And(x, And(y, z))
        self.assertEqual(f2.simplify(), f1)

    def test_or_flattening(self):
        x, y, z = (Symbol(name) for name in "xyz")
        f1 = Or(x, y, z)
        f2 = Or(x, Or(y, z))
        self.assertEqual(f2.simplify(), f1)

    def test_trivial_false_and(self):
        x, y, z = (Symbol(name) for name in "xyz")
        f = And(x, y, z, Not(x))
        self.assertEqual(f.simplify(), FALSE())

    def test_trivial_true_or(self):
        x, y, z = (Symbol(name) for name in "xyz")
        f = Or(x, y, z, Not(x))
        self.assertEqual(f.simplify(), TRUE())

    def test_trivial_true_times(self):
        x, y, z = (Symbol(name, REAL) for name in "xyz")
        f = Equals(Times(x, z, y), Times(z, y, x))
        self.assertEqual(f.simplify(), TRUE())

    def test_int_div(self):
        big = 2**60 + 3
        for left, right, expected in [
            (7, 2, 3),
            (-7, 2, -4),
            (7, -2, -3),
            (-7, -2, 4),
            (big, 2, 2**59 + 1),
            (-big, 2, -(2**59) - 2),
            (big, -2, -(2**59) - 1),
            (-big, -2, 2**59 + 2),
            (2**1100, 2, 2**1099),
        ]:
            f = Div(Int(left), Int(right))
            self.assertEqual(f.simplify(), Int(expected))

    def test_str_charat(self):
        s = String("abc")
        for i, expected in [(-4, ""), (-1, ""), (-2, ""), (0, "a"), (2, "c"), (3, "")]:
            f = StrCharAt(s, Int(i))
            self.assertEqual(f.simplify(), String(expected))

    def test_str_indexof(self):
        s = String("abcab")
        for t, i, expected in [
            ("ab", 0, 0),
            ("ab", 1, 3),
            ("ab", 4, -1),
            ("ab", -1, -1),
            ("ab", -5, -1),
            ("", 5, 5),
            ("", 6, -1),
            ("", -1, -1),
        ]:
            f = StrIndexOf(s, String(t), Int(i))
            self.assertEqual(f.simplify(), Int(expected))

    def test_str_substr(self):
        s = String("abc")
        for i, j, expected in [
            (0, 2, "ab"),
            (1, 5, "bc"),
            (3, 1, ""),
            (0, 0, ""),
            (0, -1, ""),
            (2, -1, ""),
            (-1, 1, ""),
            (-2, 5, ""),
            (-3, 2, ""),
        ]:
            f = StrSubstr(s, Int(i), Int(j))
            self.assertEqual(f.simplify(), String(expected))

    def test_str_to_int(self):
        for s, expected in [
            ("0", 0),
            ("12", 12),
            ("007", 7),
            ("", -1),
            ("a", -1),
            ("-55", -1),
            ("+5", -1),
            (" 7", -1),
            ("1_0", -1),
            ("\u0663", -1),  # Arabic-indic digit three
        ]:
            f = StrToInt(String(s))
            self.assertEqual(f.simplify(), Int(expected))


if __name__ == "__main__":
    main()

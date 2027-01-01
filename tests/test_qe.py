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

from pysmt.exceptions import (
    ConvertExpressionError,
    NoSolverAvailableError,
    PysmtValueError,
    SolverReturnedUnknownResultError,
)
from pysmt.logics import LIA, LRA, QF_LIA, UFLIRA
from pysmt.oracles import get_logic
from pysmt.shortcuts import (
    GE,
    LE,
    LT,
    TRUE,
    And,
    Div,
    Equals,
    Exists,
    ForAll,
    Iff,
    Implies,
    Int,
    Minus,
    Not,
    Or,
    Plus,
    QuantifierEliminator,
    Real,
    Symbol,
    Times,
    ToReal,
    is_sat,
    is_valid,
)
from pysmt.typing import BOOL, INT, REAL
from tests import (
    TestCase,
    main,
    skipIfNoQEForLogic,
    skipIfNoSolverForLogic,
    skipIfQENotAvailable,
)
from tests.examples import get_example_formulae


class TestQE(TestCase):
    @skipIfNoSolverForLogic(LRA)
    @skipIfQENotAvailable("z3")
    def test_qe_eq(self):
        qe = QuantifierEliminator(logic=LRA)

        varA = Symbol("A", BOOL)
        varB = Symbol("B", BOOL)

        varAt = Symbol("At", REAL)
        varBt = Symbol("Bt", REAL)

        f = And(
            Iff(varA, GE(Minus(varAt, varBt), Real(0))),
            Iff(varB, LT(Minus(varAt, varBt), Real(1))),
        )

        qf = Exists([varBt, varA], f)
        r1 = qe.eliminate_quantifiers(qf)

        try:
            self.assertValid(
                Iff(r1, qf),
                logic=LRA,
                solver_name="z3",
                msg="The two formulas should be equivalent.",
            )
        except SolverReturnedUnknownResultError:
            pass

    def test_selection(self):
        with self.assertRaises(NoSolverAvailableError):
            QuantifierEliminator(logic=UFLIRA)

        with self.assertRaises(NoSolverAvailableError):
            QuantifierEliminator(name="nonexistent")

    @skipIfNoQEForLogic(LRA)
    def test_selection_lra(self):
        QuantifierEliminator(logic=LRA)

    @skipIfQENotAvailable("z3")
    def test_qe_z3(self):
        qe = QuantifierEliminator(name="z3")
        self._bool_example(qe)
        self._real_example(qe)
        self._int_example(qe)
        self._alternation_bool_example(qe)
        self._alternation_real_example(qe)
        self._alternation_int_example(qe)
        self._std_examples(qe, LRA)
        self._std_examples(qe, LIA)

        # Additional test for raising error on back conversion of
        # quantified formulae
        p, q = Symbol("p", INT), Symbol("q", INT)

        f = ForAll([p], Exists([q], Equals(ToReal(p), Plus(ToReal(q), ToReal(Int(1))))))
        with self.assertRaises(PysmtValueError):
            qe.eliminate_quantifiers(f).simplify()

    @skipIfQENotAvailable("msat_fm")
    def test_qe_msat_fm(self):
        qe = QuantifierEliminator(name="msat_fm")
        self._bool_example(qe)
        self._real_example(qe)
        self._alternation_bool_example(qe)
        self._alternation_real_example(qe)
        self._std_examples(qe, LRA)

        with self.assertRaises(PysmtValueError):
            self._int_example(qe)

        with self.assertRaises(PysmtValueError):
            self._alternation_int_example(qe)

        # Additional test for raising error on back conversion of
        # quantified formulae
        p, q = Symbol("p", INT), Symbol("q", INT)

        f = ForAll([p], Exists([q], Equals(ToReal(p), Plus(ToReal(q), ToReal(Int(1))))))
        with self.assertRaises(PysmtValueError):
            qe.eliminate_quantifiers(f).simplify()

    @skipIfQENotAvailable("msat_lw")
    def test_qe_msat_lw(self):
        qe = QuantifierEliminator(name="msat_lw")
        self._bool_example(qe)
        self._real_example(qe)
        self._alternation_bool_example(qe)
        self._alternation_real_example(qe)
        self._int_example(qe)
        self._alternation_int_example(qe)
        self._std_examples(qe, LIA)

        self._modular_congruence(qe)

        # Additional test for raising error on back conversion of
        # quantified formulae
        p, q = Symbol("p", INT), Symbol("q", INT)

        f = ForAll([p], Exists([q], Equals(ToReal(p), Plus(ToReal(q), ToReal(Int(1))))))
        with self.assertRaises(PysmtValueError):
            qe.eliminate_quantifiers(f).simplify()

    @skipIfQENotAvailable("z3")
    def test_qe_z3_division(self):
        qe = QuantifierEliminator(name="z3")
        x, y, z = (Symbol(n, INT) for n in "xyz")
        for f in (
            # Even numbers, multiples of 3 with the next number
            Exists([x], Equals(y, Times(x, Int(2)))),
            Exists(
                [x], And(LE(Times(x, Int(3)), y), LE(y, Plus(Times(x, Int(3)), Int(1))))
            ),
            ForAll([x], Or(LT(Times(x, Int(2)), y), LT(z, Times(x, Int(2))))),
            Exists([x], And(Equals(Div(y, Int(3)), x), LE(z, x))),
            Exists([x], And(Equals(Div(y, Int(-3)), x), LE(z, x))),
        ):
            res = qe.eliminate_quantifiers(f)
            self.assertTrue(get_logic(res) <= QF_LIA, res)
            self.assertValid(Iff(f, res), solver_name="z3")

    def _modular_congruence(self, qe):
        p, q = (Symbol(n, INT) for n in "pq")
        f = Exists([q], Equals(Times(q, Int(2)), p))
        with self.assertRaises(ConvertExpressionError):
            qe.eliminate_quantifiers(f)

    def _bool_example(self, qe):
        # Bool Example
        x, y = Symbol("x"), Symbol("y")

        f = ForAll([x], Implies(x, y))
        qf = qe.eliminate_quantifiers(f).simplify()

        self.assertEqual(qf, y)

    def _real_example(self, qe):
        # Real Example
        r, s = Symbol("r", REAL), Symbol("s", REAL)

        f = ForAll([r], Implies(LT(Real(0), r), LT(s, r)))
        qf = qe.eliminate_quantifiers(f).simplify()

        self.assertEqual(qf, LE(s, Real(0)))

    def _int_example(self, qe):
        # Int Example
        p, q = Symbol("p", INT), Symbol("q", INT)

        f = ForAll([p], Implies(LT(Int(0), p), LT(q, p)))
        qf = qe.eliminate_quantifiers(f).simplify()

        self.assertValid(Iff(qf, LE(q, Int(0))))

    def _alternation_bool_example(self, qe):
        # Alternation of quantifiers
        x, y = Symbol("x"), Symbol("y")

        f = ForAll([x], Exists([y], Iff(x, Not(y))))
        qf = qe.eliminate_quantifiers(f).simplify()

        self.assertEqual(qf, TRUE())

    def _alternation_real_example(self, qe):
        # Alternation of quantifiers
        r, s = Symbol("r", REAL), Symbol("s", REAL)

        f = ForAll([r], Exists([s], Equals(r, Plus(s, Real(1)))))
        qf = qe.eliminate_quantifiers(f).simplify()

        self.assertEqual(qf, TRUE())

    def _alternation_int_example(self, qe):
        # Alternation of quantifiers
        p, q = Symbol("p", INT), Symbol("q", INT)

        f = ForAll([p], Exists([q], Equals(p, Plus(q, Int(1)))))
        qf = qe.eliminate_quantifiers(f).simplify()

        self.assertEqual(qf, TRUE())

    def _std_examples(self, qe, target_logic):
        for f, validity, satisfiability, logic in get_example_formulae():
            if logic != target_logic:
                continue
            qf = qe.eliminate_quantifiers(f)
            s = is_sat(qf)
            v = is_valid(qf)

            self.assertEqual(validity, v, f)
            self.assertEqual(satisfiability, s, f)


if __name__ == "__main__":
    main()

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

from typing import Any, cast

from pysmt.exceptions import ConvertExpressionError, PysmtTypeError, PysmtValueError
from pysmt.logics import QF_AUFBV, QF_AUFLIA, get_logic_by_name
from pysmt.shortcuts import (
    BV,
    FALSE,
    TRUE,
    Array,
    Equals,
    FreshSymbol,
    Int,
    Not,
    Real,
    Select,
    Solver,
    Store,
    Symbol,
    get_env,
    simplify,
)
from pysmt.solvers.eager import EagerModel
from pysmt.typing import ARRAY_INT_INT, BOOL, BV8, INT, REAL, ArrayType, BVType
from tests import TestCase, main, skipIfNoSolverForLogic, skipIfSolverNotAvailable

QF_ALIA_CONST = get_logic_by_name("QF_ALIA*")


class TestArray(TestCase):
    def test_array_type(self):
        aii_type = ARRAY_INT_INT
        aii_type2 = ArrayType(INT, INT)
        self.assertEqual(aii_type, aii_type2)

    def test_nested_array_type(self):
        base = ARRAY_INT_INT
        nested = ArrayType(base, base)
        self.assertIsNotNone(nested)

        idx_type = nested.index_type
        elem_type = nested.elem_type
        self.assertEqual(idx_type, base)
        self.assertEqual(elem_type, base)

        # Equality tests
        nested2 = ArrayType(ArrayType(INT, INT), ArrayType(INT, INT))
        self.assertEqual(nested, nested2)

        fake_nested = ArrayType(ArrayType(INT, INT), ArrayType(INT, REAL))
        self.assertNotEqual(nested, fake_nested)

    @skipIfNoSolverForLogic(QF_AUFLIA)
    def test_array(self):
        a = Symbol("a", ARRAY_INT_INT)
        formula = Equals(Select(Store(a, Int(10), Int(100)), Int(10)), Int(100))
        self.assertSat(formula, logic=QF_AUFLIA)

    @skipIfNoSolverForLogic(QF_AUFBV)
    def test_bv_array(self):
        a = Symbol("a", ArrayType(BV8, BV8))
        formula = Equals(Select(Store(a, BV(10, 8), BV(100, 8)), BV(10, 8)), BV(100, 8))
        self.assertSat(formula, logic=QF_AUFBV)

    @skipIfSolverNotAvailable("btor")
    def test_btor_does_not_support_int_arrays(self):
        a = Symbol("a", ARRAY_INT_INT)
        formula = Equals(Select(Store(a, Int(10), Int(100)), Int(10)), Int(100))
        btor = Solver(name="btor")
        with self.assertRaises(ConvertExpressionError):
            btor.add_assertion(formula)

    @skipIfSolverNotAvailable("btor")
    def test_btor_supports_const_arrays(self):
        formula = Equals(Array(BV8, BV(0, 8)), FreshSymbol(ArrayType(BV8, BV8)))
        self.assertSat(formula, logic=QF_AUFBV, solver_name="btor")

    @skipIfSolverNotAvailable("btor")
    def test_btor_support_bool_as_array_indices(self):
        formula = Equals(Array(BOOL, BV(0, 8)), FreshSymbol(ArrayType(BOOL, BV8)))
        self.assertSat(formula, logic=QF_AUFBV, solver_name="btor")

    @skipIfSolverNotAvailable("btor")
    def test_btor_support_bool_as_array_elements(self):
        formula = Equals(Array(BV8, TRUE()), FreshSymbol(ArrayType(BV8, BOOL)))
        self.assertSat(formula, logic=QF_AUFBV, solver_name="btor")

    @skipIfNoSolverForLogic(QF_ALIA_CONST)
    def test_const_array_model(self):
        """Constant arrays round-trip through every solver supporting them."""
        a = Symbol("a", ARRAY_INT_INT)
        value = Store(Store(Array(INT, Int(0)), Int(1), Int(5)), Int(2), Int(7))
        formula = Equals(a, value)
        for name in get_env().factory.all_solvers(logic=QF_ALIA_CONST):
            with Solver(name=name, logic=QF_ALIA_CONST) as s:
                s.add_assertion(formula)
                self.assertTrue(s.solve(), name)
                model = s.get_value(a)
                for idx, expected in [
                    (Int(1), Int(5)),
                    (Int(2), Int(7)),
                    (Int(42), Int(0)),
                ]:
                    self.assertEqual(
                        simplify(Select(model, idx)), expected, (name, model)
                    )

    def test_complex_types(self):
        with self.assertRaises(PysmtTypeError):
            # Not(Store(Array<Real,BV8>(8d_0), 1.0, 8d_5) =
            #     Store(Array<Int,BV8>(8d_0), 1, 8d_5))
            Not(
                Equals(
                    Store(Array(REAL, BV(0, 8)), Real(1), BV(5, 8)),
                    Store(Array(INT, BV(0, 8)), Int(1), BV(5, 8)),
                )
            )

        nested_a = Symbol("a_arb_aii", ArrayType(ArrayType(REAL, BV8), ARRAY_INT_INT))
        with self.assertRaises(PysmtTypeError):
            # This is wrong, because the first elemnt of Array must be a Type
            Equals(
                nested_a, Array(cast("Any", Array(REAL, BV(0, 8))), Array(INT, Int(7)))
            )

    def test_is_array_op(self):
        a = Symbol("a", ARRAY_INT_INT)
        store_ = Store(a, Int(10), Int(100))
        select_ = Select(store_, Int(100))
        self.assertTrue(store_.is_array_op())
        self.assertTrue(select_.is_array_op())
        self.assertTrue(store_.is_store())
        self.assertTrue(select_.is_select())
        self.assertFalse(select_.is_store())
        self.assertFalse(store_.is_select())

    def test_array_value_get(self):
        ax = Array(
            REAL,
            Real(0),
            {
                Real(1): Real(2),
                Real(2): Real(3),
                Real(3): Real(4),
                Real(4): Real(5),
            },
        )
        self.assertEqual(ax.array_value_get(Real(1)), Real(2))
        self.assertEqual(ax.array_value_get(Real(2)), Real(3))
        self.assertEqual(ax.array_value_get(Real(3)), Real(4))
        self.assertEqual(ax.array_value_get(Real(4)), Real(5))
        self.assertEqual(ax.array_value_get(Real(-1)), Real(0))
        self.assertEqual(ax.array_value_get(Real(5)), Real(0))

    def test_array_value_is_constant(self):
        r = Symbol("r", REAL)
        ax1 = Array(REAL, Real(0), {Real(1): r})
        ax2 = Array(REAL, r, {Real(1): Real(2)})
        ax3 = Array(REAL, Real(0), {Real(1): Real(2)})
        self.assertFalse(ax1.is_constant())
        self.assertFalse(ax2.is_constant())
        self.assertTrue(ax3.is_constant())

        with self.assertRaises(PysmtValueError):
            self.assertTrue(ax3.is_constant(_type=REAL))

        with self.assertRaises(PysmtValueError):
            self.assertTrue(ax3.is_constant(value=cast("Any", Real(2))))

    def test_equal_constant_arrays(self):
        zeros, ones = Array(INT, Int(0)), Array(INT, Int(1))
        one_five = Array(INT, Int(0), {Int(1): Int(5)})
        bv1 = BVType(1)
        b0, b1 = BV(0, 1), BV(1, 1)
        for l, r, expected in (
            (zeros, zeros, TRUE()),
            (zeros, ones, FALSE()),
            (zeros, one_five, FALSE()),
            (one_five, Array(INT, Int(0), {Int(1): Int(6)}), FALSE()),
            (one_five, Array(INT, Int(0), {Int(2): Int(5)}), FALSE()),
            (Store(zeros, Int(1), Int(5)), one_five, TRUE()),
            # No index is left for the default value
            (Array(bv1, b0, {b0: b1, b1: b1}), Array(bv1, b1), TRUE()),
            (Array(bv1, b0, {b1: b1}), Array(bv1, b1, {b0: b0}), TRUE()),
            (Array(bv1, b0, {b1: b1}), Array(bv1, b1), FALSE()),
            (
                Array(BOOL, Int(0), {TRUE(): Int(1), FALSE(): Int(1)}),
                Array(BOOL, Int(1)),
                TRUE(),
            ),
            # Nested arrays
            (Array(INT, zeros), Array(INT, ones), FALSE()),
            (Array(INT, zeros), Array(INT, zeros, {Int(3): one_five}), FALSE()),
        ):
            self.assertEqual(Equals(l, r).simplify(), expected, (l, r))
            self.assertEqual(Equals(r, l).simplify(), expected, (r, l))

        # Arrays as indexes: these two can be the same index
        i, j = Array(bv1, b0, {b1: b1}), Array(bv1, b1, {b0: b0})
        arr = ArrayType(bv1, bv1)
        f = Equals(Array(arr, Int(0), {i: Int(1)}), Array(arr, Int(0), {j: Int(1)}))
        self.assertEqual(f.simplify(), f)

    @skipIfSolverNotAvailable("z3")
    def test_equal_constant_arrays_model(self):
        a, b = (Symbol(n, ArrayType(INT, INT)) for n in "ab")
        f = Not(Equals(a, b))
        with Solver(name="z3") as solver:
            solver.add_assertion(f)
            self.assertTrue(solver.solve())
            model = solver.get_model()
        self.assertTrue(model.satisfies(f))
        self.assertEqual(EagerModel(dict(model)).get_value(f), TRUE())

    def test_infix(self):
        a = Symbol("a", ARRAY_INT_INT)
        self.assertEqual(a.Select(Int(5)), Select(a, Int(5)))
        self.assertEqual(a.Store(Int(5), Int(6)), Store(a, Int(5), Int(6)))


if __name__ == "__main__":
    main()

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

from pysmt.exceptions import NoSolverAvailableError, PysmtSyntaxError
from pysmt.logics import QF_BV, QF_UFLIRA
from pysmt.shortcuts import (
    GT,
    LE,
    And,
    BVAdd,
    BVAnd,
    BVConcat,
    BVMul,
    BVOr,
    EqualsOrIff,
    FreshSymbol,
    Iff,
    Int,
    Plus,
    Real,
    Solver,
    Symbol,
)
from pysmt.typing import INT, REAL, BVType
from tests import TestCase, main, skipIfSolverNotAvailable
from tests.examples import get_example_formulae, has_invalid_smtlib_name


class TestBasic(TestCase):
    @skipIfSolverNotAvailable("msat")
    def test_msat_back_simple(self):
        msat = Solver(name="msat", logic=QF_UFLIRA)

        r, s = FreshSymbol(REAL), FreshSymbol(INT)
        f1 = GT(r, Real(1))
        f2 = LE(Plus(s, Int(2)), Int(3))
        f3 = LE(Int(2), Int(3))
        f = And(f1, f2, f3)

        term = msat.converter.convert(f)
        res = msat.converter.back(term)

        # Checking equality is not enough: MathSAT can change the
        # shape of the formula into a logically equivalent form.
        self.assertValid(Iff(f, res), logic=QF_UFLIRA)

    @skipIfSolverNotAvailable("msat")
    def test_msat_back_not_identical(self):
        msat = Solver(name="msat", logic=QF_UFLIRA)

        r, s = FreshSymbol(REAL), FreshSymbol(REAL)
        # r + 1 > s + 1
        f = GT(Plus(r, Real(1)), Plus(s, Real(1)))

        term = msat.converter.convert(f)
        res = msat.converter.back(term)
        self.assertFalse(f == res)

    def do_back(self, solver_name, via_smtlib=False):
        for formula, _, _, logic in get_example_formulae():
            if logic.quantifier_free:
                if logic.theory.custom_type and via_smtlib:
                    # Printing of declare-sort from Z3 is not conformant
                    # with the SMT-LIB. We might consider extending our
                    # parser.
                    continue
                try:
                    s = Solver(name=solver_name, logic=logic)
                    term = s.converter.convert(formula)
                    if solver_name == "z3":
                        from pysmt.solvers.z3 import Z3Converter

                        assert isinstance(s.converter, Z3Converter)
                        if via_smtlib and has_invalid_smtlib_name(formula):
                            # z3 escapes | and \ in quoted symbols, which the parser rejects
                            with self.assertRaises(PysmtSyntaxError):
                                s.converter.back_via_smtlib(term)
                            continue
                        if via_smtlib:
                            res = s.converter.back_via_smtlib(term)
                        else:
                            res = s.converter.back(term)
                    else:
                        res = s.converter.back(term)
                    self.assertValid(
                        Iff(formula, res), logic=logic, solver_name=solver_name
                    )
                except NoSolverAvailableError:
                    pass

    @skipIfSolverNotAvailable("msat")
    def test_msat_back_formulae(self):
        self.do_back("msat")

    @skipIfSolverNotAvailable("z3")
    def test_z3_back_formulae(self):
        self.do_back("z3", via_smtlib=True)
        self.do_back("z3", via_smtlib=False)

    @skipIfSolverNotAvailable("z3")
    def test_z3_back_nary_bv(self):
        # Z3 simplification can produce n-ary (more than two arguments)
        # bit-vector operations. Back-converting them used to fail because
        # only the binary case was handled (unlike the integer operations).
        import z3

        s = Solver(name="z3", logic=QF_BV)
        conv = s.converter
        a = Symbol("a", BVType(8))
        b = Symbol("b", BVType(8))
        c = Symbol("c", BVType(8))

        for f in (
            BVAdd(BVAdd(a, b), c),
            BVMul(BVMul(a, b), c),
            BVAnd(BVAnd(a, b), c),
            BVOr(BVOr(a, b), c),
            BVConcat(BVConcat(a, b), c),
        ):
            # Simplify in Z3 to flatten the associative operators into a
            # single n-ary application before converting back.
            simplified = z3.simplify(conv.convert(f))
            res = conv.back(simplified)
            self.assertValid(EqualsOrIff(f, res), logic=QF_BV, solver_name="z3")


if __name__ == "__main__":
    main()

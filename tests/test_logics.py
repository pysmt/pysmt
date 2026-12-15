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

import pysmt.logics
from pysmt.exceptions import (
    NoLogicAvailableError,
    NoSolverAvailableError,
    UndefinedLogicError,
)
from pysmt.logics import (
    BV,
    LIA,
    LRA,
    NRA,
    PYSMT_LOGICS,
    QF_BOOL,
    QF_BV,
    QF_IDL,
    QF_LIA,
    QF_LIRA,
    QF_NIRA,
    QF_UFLIRA,
    UF,
    UFBV,
    UFLIRA,
    Theory,
    get_closer_logic,
    get_closer_smtlib_logic,
    get_logic,
    get_logic_by_name,
    most_generic_logic,
)
from pysmt.shortcuts import Solver, get_env
from tests import TestCase, main


class TestLogic(TestCase):
    def test_get_logic_by_name(self):
        for l in pysmt.logics.LOGICS:
            l_out = get_logic_by_name(l.name)
            self.assertEqual(l_out, l, f"Expecting {l}, got {l_out} instead")

    def test_pysmt_logics_are_defined(self):
        for l in PYSMT_LOGICS:
            self.assertIn(l, pysmt.logics.LOGICS)
            self.assertEqual(get_logic_by_name(l.name), l)
        self.assertEqual(get_logic(bit_vectors=True), BV)

    def test_closer_smtlib_logic_is_standard(self):
        for l in [BV, UF, UFBV, QF_LIRA]:
            self.assertEqual(get_closer_smtlib_logic(l), l)

    def test_get_logic_by_name_error(self):
        with self.assertRaises(UndefinedLogicError):
            get_logic_by_name("SuperLogic")

    def test_get_logic(self):
        for l in pysmt.logics.LOGICS:
            l_out = get_logic(
                quantifier_free=l.quantifier_free,
                arrays=l.theory.arrays,
                arrays_const=l.theory.arrays_const,
                bit_vectors=l.theory.bit_vectors,
                floating_point=l.theory.floating_point,
                integer_arithmetic=l.theory.integer_arithmetic,
                real_arithmetic=l.theory.real_arithmetic,
                integer_difference=l.theory.integer_difference,
                real_difference=l.theory.real_difference,
                linear=l.theory.linear,
                uninterpreted=l.theory.uninterpreted,
                custom_type=l.theory.custom_type,
                strings=l.theory.strings,
            )
            self.assertEqual(l_out, l, f"Expected {l}, got {l_out} instead")

    def test_get_logics_min(self):
        tests = [
            (
                pysmt.logics.AUFLIA,
                get_logic(
                    arrays=True,
                    uninterpreted=True,
                    linear=True,
                    integer_arithmetic=True,
                ),
            ),
            (
                pysmt.logics.AUFLIRA,
                get_logic(
                    arrays=True,
                    uninterpreted=True,
                    linear=True,
                    integer_arithmetic=True,
                    real_arithmetic=True,
                ),
            ),
            (
                pysmt.logics.AUFNIRA,
                get_logic(
                    arrays=True,
                    uninterpreted=True,
                    linear=False,
                    integer_arithmetic=True,
                    real_arithmetic=True,
                ),
            ),
            (pysmt.logics.LRA, get_logic(linear=True, real_arithmetic=True)),
            (
                pysmt.logics.QF_ABV,
                get_logic(quantifier_free=True, arrays=True, bit_vectors=True),
            ),
            (
                pysmt.logics.QF_AUFBV,
                get_logic(
                    quantifier_free=True,
                    arrays=True,
                    uninterpreted=True,
                    bit_vectors=True,
                ),
            ),
            (
                pysmt.logics.QF_AUFLIA,
                get_logic(
                    quantifier_free=True,
                    arrays=True,
                    uninterpreted=True,
                    linear=True,
                    integer_arithmetic=True,
                ),
            ),
            (
                pysmt.logics.QF_UFLRA,
                get_logic(
                    quantifier_free=True,
                    uninterpreted=True,
                    linear=True,
                    real_arithmetic=True,
                ),
            ),
            (
                pysmt.logics.QF_RDL,
                get_logic(
                    quantifier_free=True, real_arithmetic=True, real_difference=True
                ),
            ),
            (
                pysmt.logics.QF_UFIDL,
                get_logic(
                    quantifier_free=True,
                    uninterpreted=True,
                    integer_arithmetic=True,
                    integer_difference=True,
                ),
            ),
        ]

        for t in tests:
            self.assertEqual(
                t[0], t[1], f"Expected {t[0].name}, got {t[1].name} instead"
            )

    def test_get_solver_by_logic(self):
        if len(get_env().factory.all_solvers()) > 0:
            s = Solver(logic=pysmt.logics.QF_BOOL)
            self.assertIsNotNone(s)
        else:
            with self.assertRaises(NoSolverAvailableError):
                Solver(logic=pysmt.logics.QF_BOOL)

        with self.assertRaises(NoSolverAvailableError):
            Solver(name="picosat", logic=pysmt.logics.QF_BV)

    def test_most_generic(self):
        self.assertTrue(QF_LIA < LIA)
        self.assertTrue(LIA < UFLIRA)
        self.assertTrue(UFLIRA > QF_LIA)
        self.assertTrue(UFLIRA >= UFLIRA)
        self.assertFalse(LRA >= LIA)
        self.assertFalse(LRA <= LIA)
        mgl = most_generic_logic([QF_LIA, LIA, LRA, UFLIRA])
        self.assertEqual(mgl, UFLIRA)
        self.assertFalse(QF_BV >= QF_UFLIRA)
        self.assertFalse(QF_BV <= QF_UFLIRA)
        self.assertTrue(NRA > LRA)
        self.assertTrue(QF_BOOL < QF_IDL)
        with self.assertRaises(NoLogicAvailableError):
            most_generic_logic(PYSMT_LOGICS)

        t = Theory(arrays=True, arrays_const=True, integer_arithmetic=True)
        self.assertIsNotNone(t)

    def test_get_closer_logic_is_deterministic(self):
        l1 = get_closer_logic([QF_UFLIRA, QF_NIRA], QF_LIRA)
        l2 = get_closer_logic([QF_NIRA, QF_UFLIRA], QF_LIRA)
        self.assertEqual(l1, l2)


if __name__ == "__main__":
    main()

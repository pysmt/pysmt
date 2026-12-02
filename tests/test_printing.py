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

import re
from io import StringIO

import pysmt.smtlib.commands as smtcmd
from pysmt.exceptions import PysmtValueError
from pysmt.printers import smart_serialize
from pysmt.shortcuts import (
    LE,
    LT,
    And,
    Bool,
    Div,
    Equals,
    ExactlyOne,
    Exists,
    ForAll,
    FreshSymbol,
    Function,
    Iff,
    Implies,
    Int,
    Ite,
    Minus,
    Not,
    Or,
    Plus,
    Real,
    Symbol,
    Times,
    ToInt,
    ToReal,
)
from pysmt.smtlib.annotations import Annotations
from pysmt.smtlib.parser import SmtLibParser
from pysmt.smtlib.printers import SmtDagPrinter, SmtPrinter
from pysmt.smtlib.script import SmtLibCommand, smtlibscript_from_formula
from pysmt.typing import INT, REAL, FunctionType
from pysmt.utils import smtlib_quote
from tests import TestCase, main
from tests.examples import get_str_example_formulae


class TestPrinting(TestCase):
    def print_to_string(self, formula):
        return formula.to_smtlib(daggify=False)

    def test_real(self):
        f = Plus([Real(1), Symbol("x", REAL), Symbol("y", REAL)])

        self.assertEqual(f.to_smtlib(daggify=False), "(+ 1.0 x y)")
        self.assertEqual(
            f.to_smtlib(daggify=True), "(let ((.def_0 (+ 1.0 x y))) .def_0)"
        )

    def test_boolean(self):
        x, y, z = Symbol("x"), Symbol("y"), Symbol("z")
        f = Or(And(Not(x), Iff(x, y)), Implies(x, z))

        self.assertEqual(
            f.to_smtlib(daggify=False), "(or (and (not x) (= x y)) (=> x z))"
        )
        self.assertEqual(
            f.to_smtlib(daggify=True),
            "(let ((.def_0 (=> x z))) (let ((.def_1 (= x y))) (let ((.def_2 (not x))) (let ((.def_3 (and .def_2 .def_1))) (let ((.def_4 (or .def_3 .def_0))) .def_4)))))",
        )

    def test_int(self):
        p, q = Symbol("p", INT), Symbol("q", INT)
        f = Or(Equals(Times(p, Int(5)), Minus(p, q)), LT(p, q), LE(Int(6), Int(1)))

        self.assertEqual(
            f.to_smtlib(daggify=False), "(or (= (* p 5) (- p q)) (< p q) (<= 6 1))"
        )
        self.assertEqual(
            f.to_smtlib(daggify=True),
            "(let ((.def_0 (<= 6 1))) (let ((.def_1 (< p q))) (let ((.def_2 (- p q))) (let ((.def_3 (* p 5))) (let ((.def_4 (= .def_3 .def_2))) (let ((.def_5 (or .def_4 .def_1 .def_0))) .def_5))))))",
        )

    def test_ite(self):
        x = Symbol("x")
        p, q = Symbol("p", INT), Symbol("q", INT)

        f = Ite(x, p, q)

        self.assertEqual(f.to_smtlib(daggify=False), "(ite x p q)")
        self.assertEqual(
            f.to_smtlib(daggify=True), "(let ((.def_0 (ite x p q))) .def_0)"
        )

    def test_quantifiers(self):
        x = Symbol("x")
        fa = ForAll([x], And(x, Not(x)))
        fe = Exists([x], And(x, Not(x)))

        self.assertEqual(
            fa.to_smtlib(daggify=False), "(forall ((x Bool)) (and x (not x)))"
        )
        self.assertEqual(
            fe.to_smtlib(daggify=False), "(exists ((x Bool)) (and x (not x)))"
        )
        self.assertEqual(
            fa.to_smtlib(daggify=True),
            "(let ((.def_0 (forall ((x Bool)) (let ((.def_0 (not x))) (let ((.def_1 (and x .def_0))) .def_1))))).def_0)",
        )
        self.assertEqual(
            fe.to_smtlib(daggify=True),
            "(let ((.def_0 (exists ((x Bool)) (let ((.def_0 (not x))) (let ((.def_1 (and x .def_0))) .def_1))))).def_0)",
        )

    def test_constant(self):
        b1 = Bool(True)
        b2 = Bool(False)
        r1 = Real(5.5)
        r2 = Real(5)
        r3 = Real(-5.5)
        i1 = Int(4)
        i2 = Int(-4)

        self.assertEqual(b1.to_smtlib(daggify=True), "true")
        self.assertEqual(b2.to_smtlib(daggify=True), "false")

        self.assertEqual(r1.to_smtlib(daggify=True), "(/ 11.0 2.0)")
        self.assertEqual(r2.to_smtlib(daggify=True), "5.0")
        self.assertEqual(r3.to_smtlib(daggify=True), "(- (/ 11.0 2.0))")

        self.assertEqual(i1.to_smtlib(daggify=True), "4")
        self.assertEqual(i2.to_smtlib(daggify=True), "(- 4)")

        self.assertEqual(b1.to_smtlib(daggify=False), "true")
        self.assertEqual(b2.to_smtlib(daggify=False), "false")

        self.assertEqual(r1.to_smtlib(daggify=False), "(/ 11.0 2.0)")
        self.assertEqual(r2.to_smtlib(daggify=False), "5.0")
        self.assertEqual(r3.to_smtlib(daggify=False), "(- (/ 11.0 2.0))")

        self.assertEqual(i1.to_smtlib(daggify=False), "4")
        self.assertEqual(i2.to_smtlib(daggify=False), "(- 4)")

    def test_div(self):
        a, b = Symbol("a", INT), Symbol("b", INT)
        x, y = Symbol("x", REAL), Symbol("y", REAL)
        for daggify in (True, False):
            self.assertIn("(div a b)", Div(a, b).to_smtlib(daggify=daggify))
            self.assertIn("(/ x y)", Div(x, y).to_smtlib(daggify=daggify))

        f = Equals(Div(a, b), Int(3))
        out = StringIO()
        smtlibscript_from_formula(f).serialize(out, daggify=False)
        script = SmtLibParser().get_script(StringIO(out.getvalue()))
        self.assertEqual(script.get_last_formula(), f)

    def test_function(self):
        f1_type = FunctionType(REAL, [REAL, REAL])
        f2_type = FunctionType(REAL, [])

        p, q = Symbol("p", REAL), Symbol("q", REAL)
        f1_symbol = Symbol("f1", f1_type)
        f2_symbol = Symbol("f2", f2_type)

        f1 = Function(f1_symbol, [p, q])
        f2 = Function(f2_symbol, [])

        self.assertEqual(f1.to_smtlib(daggify=False), "(f1 p q)")
        self.assertEqual(f2.to_smtlib(daggify=False), "f2")

        self.assertEqual(f1.to_smtlib(daggify=True), "(let ((.def_0 (f1 p q))) .def_0)")
        self.assertEqual(f2.to_smtlib(daggify=True), "f2")

    def test_toreal(self):
        p = Symbol("p", INT)
        rp = ToReal(p)

        self.assertEqual(rp.to_smtlib(daggify=False), "(to_real p)")
        self.assertEqual(
            rp.to_smtlib(daggify=True), "(let ((.def_0 (to_real p))) .def_0)"
        )

    def test_toint(self):
        r = Symbol("r", REAL)
        ir = ToInt(r)

        self.assertEqual(ir.to_smtlib(daggify=False), "(to_int r)")
        self.assertEqual(
            ir.to_smtlib(daggify=True), "(let ((.def_0 (to_int r))) .def_0)"
        )
        self.assertEqual(ir.serialize(), "ToInt(r)")

    def test_threshold_printing(self):
        x = Symbol("x")
        f = And(x, x)
        for _ in range(10):
            f = And(f, f)

        short_f_str = str(f)
        long_f_str = f.serialize()
        self.assertTrue(len(short_f_str) < len(long_f_str))

    def test_daggify(self):
        x = Symbol("x")
        f = And(x, x)
        for _ in range(10):
            f = And(f, f)

        tree_buf = StringIO()
        dag_buf = StringIO()
        tree_printer = SmtPrinter(tree_buf)
        dag_printer = SmtDagPrinter(dag_buf)

        dag_printer.printer(f)
        tree_printer.printer(f)

        short_f_str = dag_buf.getvalue()
        long_f_str = tree_buf.getvalue()
        self.assertTrue(len(short_f_str) < len(long_f_str))

    def test_examples(self):
        for s, f, _logic in get_str_example_formulae(environment=None):
            str_f = f.serialize()
            self.assertTrue(len(str_f) >= 1, str_f)
            self.assertEqual(str_f, s)

    def test_smart_serialize(self):
        x, y = Symbol("x"), Symbol("y")
        f1 = And(x, y)
        f = Implies(x, f1)
        substitutions = {f1: "f1"}  # Mapping FNode -> String
        res = smart_serialize(f, subs=substitutions)
        self.assertEqual("(x -> f1)", res)

        # If no smarties are provided, the printing is compatible
        # with standard one
        res = smart_serialize(f)
        self.assertIsNotNone(res)
        self.assertEqual(str(f), res)

        fvars = [Symbol(f"x{i}") for i in range(5)]
        ex = ExactlyOne(fvars)
        substitutions = {ex: "ExactlyOne({})".format(",".join(str(v) for v in fvars))}
        old_str = ex.serialize()
        smart_str = smart_serialize(ex, subs=substitutions)
        self.assertTrue(len(old_str) > len(smart_str))
        self.assertEqual("ExactlyOne(x0,x1,x2,x3,x4)", smart_str)

    def test_stack_recursion(self):
        import sys

        limit = sys.getrecursionlimit()
        f = FreshSymbol()
        p = FreshSymbol()
        for _ in range(limit):
            f = Or(p, And(f, p))
        self.assertTrue(f.size() >= limit)
        s = f.serialize()
        self.assertIsNotNone(s)

    def test_annotations(self):
        x = Symbol("x")
        x_next = Symbol("x.next")
        f = Iff(x, Not(x_next))

        ann = Annotations()
        ann.add(x, "next", x_next.symbol_name())
        ann.add(f, "trans", "true")
        ann.add(x, "init", "true")

        tree_buf = StringIO()
        dag_buf = StringIO()
        tree_printer = SmtPrinter(tree_buf, annotations=ann)
        dag_printer = SmtDagPrinter(dag_buf, annotations=ann)

        dag_printer.printer(f)
        tree_printer.printer(f)

        self.assertEqual(
            tree_buf.getvalue(),
            "(! (= (! x :next x.next :init true) (not x.next)) :trans true)",
        )
        self.assertEqual(
            dag_buf.getvalue(),
            "(let ((.def_0 (not x.next))) (let ((.def_1 (= (! x :next x.next :init true) .def_0))) (! .def_1 :trans true)))",
        )

    def test_smtlib_quote(self):
        self.assertEqual(smtlib_quote("x"), "x")
        self.assertEqual(smtlib_quote("a b"), "|a b|")
        self.assertEqual(smtlib_quote("a\n"), "|a\n|")
        self.assertEqual(smtlib_quote("Int"), "|Int|")
        self.assertEqual(smtlib_quote(""), "||")
        self.assertEqual(smtlib_quote("a\tb\nc\rd"), "|a\tb\nc\rd|")
        self.assertEqual(smtlib_quote("\u00e8"), "|\u00e8|")
        for name in ["a|b", "a\\b", "a\x00b", "a\x7fb"]:
            with self.assertRaisesRegex(PysmtValueError, re.escape(repr(name))):
                smtlib_quote(name)

    def test_smtlib_invalid_symbol_name(self):
        x = Symbol("a|b", INT)
        f = Equals(x, Int(0))
        for daggify in [True, False]:
            with self.assertRaises(PysmtValueError):
                f.to_smtlib(daggify=daggify)
            with self.assertRaises(PysmtValueError):
                SmtLibCommand(smtcmd.DECLARE_FUN, [x]).serialize_to_string(daggify)
            with self.assertRaises(PysmtValueError):
                ForAll([x], LE(x, x)).to_smtlib(daggify=daggify)

    def test_smtlib_symbol_name_hook(self):
        x = Symbol("x", INT)
        g = Symbol("g", FunctionType(INT, [INT]))
        f = ForAll([x], Equals(Function(g, [x]), Symbol("y", INT)))

        def hook(s):
            return "n_" + s.symbol_name()

        buf = StringIO()
        SmtPrinter(buf, symbol_name=hook).printer(f)
        self.assertEqual(buf.getvalue(), "(forall ((n_x Int)) (= (n_g n_x) n_y))")
        buf = StringIO()
        SmtDagPrinter(buf, symbol_name=hook).printer(f)
        self.assertNotIn(" x", buf.getvalue())
        self.assertNotIn(" y", buf.getvalue())
        self.assertIn("(n_g n_x)", buf.getvalue())
        cmd = SmtLibCommand(smtcmd.DECLARE_FUN, [g])
        self.assertEqual(
            cmd.serialize_to_string(symbol_name=hook), "(declare-fun n_g (Int) Int)"
        )


if __name__ == "__main__":
    main()

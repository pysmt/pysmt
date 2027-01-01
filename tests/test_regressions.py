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

from io import StringIO
from typing import TYPE_CHECKING

import pysmt.logics as logics
import pysmt.smtlib.commands as smtcmd
from pysmt.constants import Fraction
from pysmt.environment import Environment
from pysmt.exceptions import (
    ConvertExpressionError,
    InternalSolverError,
    PysmtEmptySymbolNameError,
    PysmtTypeError,
    PysmtValueError,
    UndefinedSymbolError,
)
from pysmt.logics import get_closer_smtlib_logic
from pysmt.parsing import parse as hr_parse
from pysmt.rewritings import cnf_as_set
from pysmt.shortcuts import (
    BV,
    BVULT,
    FALSE,
    LE,
    LT,
    TRUE,
    And,
    Array,
    Bool,
    BVAdd,
    BVAShr,
    BVLShl,
    BVLShr,
    BVMul,
    Div,
    Equals,
    ExactlyOne,
    Exists,
    ForAll,
    Function,
    Iff,
    Int,
    Ite,
    Not,
    Or,
    Plus,
    Real,
    Select,
    Solver,
    String,
    Symbol,
    Times,
    ToReal,
    get_env,
    get_model,
    qelim,
    to_smtlib,
)
from pysmt.smtlib.commands import DECLARE_FUN
from pysmt.smtlib.parser import SmtLibParser
from pysmt.smtlib.script import SmtLibCommand
from pysmt.typing import BOOL, INT, REAL, ArrayType, BVType, FunctionType
from tests import (
    TestCase,
    main,
    skipIfNoQEForLogic,
    skipIfNoSolverForLogic,
    skipIfSolverNotAvailable,
)
from tests.examples import get_example_formulae

if TYPE_CHECKING:
    from pysmt.fnode import FNode


class TestRegressions(TestCase):
    @skipIfSolverNotAvailable("msat")
    @skipIfSolverNotAvailable("z3")
    def test_plus_converts_correctly_n_ary_functions(self):
        """Handling of Plus n-ary functionality.

        Only the first two elements were translated to the solver
        """

        a = Symbol("a", REAL)
        b = Symbol("b", REAL)
        c = Symbol("c", REAL)

        p1 = Plus(
            a,
            Real((1, 6)),
            b,
            c,
        )
        p2 = Plus(a, b, c, Real((1, 6)))

        self.assertValid(Equals(p1, p2))
        self.assertValid(Equals(p1, p2), solver_name="z3")
        self.assertValid(Equals(p1, p2), solver_name="msat")

    def test_substitute_memoization(self):
        a = Symbol("A", BOOL)
        b = Symbol("B", BOOL)

        f = And(a, b)
        g = f.substitute({a: Bool(True)})
        h = f.substitute({a: Bool(False)})

        self.assertNotEqual(h, g)

    @skipIfSolverNotAvailable("msat")
    def test_msat_bool_back_conversion(self):
        with Solver(name="msat") as solver:
            solver.solve()
            val = solver.get_value(Symbol("A"))
            self.assertTrue(val.is_bool_constant())

    @skipIfSolverNotAvailable("msat")
    @skipIfSolverNotAvailable("z3")
    def test_conversion_of_fractions_in_z3(self):
        self.assertValid(
            Equals(Real(Fraction(1, 9)), Div(Real(1), Real(9))), solver_name="msat"
        )
        self.assertValid(
            Equals(Real(Fraction(1, 9)), Div(Real(1), Real(9))), solver_name="z3"
        )

    def test_simplifying_int_plus_changes_type_of_expression(self):
        varB = Symbol("Bt", INT)
        get_type = get_env().stc.get_type
        f = Plus(varB, Int(1))
        old_type = get_type(f)
        f = f.simplify()
        new_type = get_type(f)
        self.assertEqual(new_type, old_type)

    @skipIfNoSolverForLogic(logics.QF_UFLIRA)
    def test_nary_operators_in_solver_converter(self):
        """Conversion of n-ary operators was not handled correctly by converters."""
        x = Symbol("x")
        r = Symbol("p", REAL)
        f_and_one = And(x)
        f_or_one = Or(x)
        f_plus_one = LT(Plus(r), Real(0))

        ten_x = [x, x, x, x, x, x, x, x, x, x]
        f_and_many = And(ten_x)
        f_or_many = Or(ten_x)
        f_plus_many = LT(Plus(r, r, r, r, r, r, r, r, r, r, r), Real(0))

        for name in get_env().factory.all_solvers(logic=logics.QF_BOOL):
            self.assertSat(f_and_one, solver_name=name)
            self.assertSat(f_or_one, solver_name=name)
            self.assertSat(f_and_many, solver_name=name)
            self.assertSat(f_or_many, solver_name=name)

        for name in get_env().factory.all_solvers(logic=logics.QF_UFLIRA):
            self.assertSat(f_plus_one, solver_name=name)
            self.assertSat(f_plus_many, solver_name=name)

    def test_dependencies_not_includes_toreal(self):
        p = Symbol("p", INT)
        r = ToReal(p)
        deps = r.get_free_variables()

        self.assertIn(p, deps)
        self.assertNotIn(r, deps)

    def test_infix_notation_wrong_le(self):
        p = Symbol("p", INT)
        get_env().enable_infix_notation = True
        self.assertEqual(LE(p, Int(2)), p <= Int(2))

    def test_multiple_declaration_w_same_functiontype(self):
        ft1 = FunctionType(REAL, [REAL])
        ft2 = FunctionType(REAL, [REAL])

        f1 = Symbol("f1", ft1)
        # The following raises an exception if not (ft1 == ft2)
        # since the same symbol has already been defined with
        # a "different" type.
        f1 = Symbol("f1", ft2)  # noqa: F841

    @skipIfSolverNotAvailable("z3")
    def test_z3_iff(self):
        z3 = Solver(name="z3")
        conv = z3.converter

        x, y = Symbol("x"), Symbol("y")
        term = conv.convert(Iff(x, y))
        back = conv.back(term)
        self.assertEqual(Iff(x, y), back)

    @skipIfSolverNotAvailable("msat")
    def test_msat_iff(self):
        msat = Solver(name="msat")
        conv = msat.converter

        x, y = Symbol("x"), Symbol("y")
        term = conv.convert(Iff(x, y))
        back = conv.back(term)
        # Mathsat can reorder variables...
        self.assertTrue(Iff(x, y) == back or Iff(y, x) == back)

    def test_multiple_exit(self):
        for sname in get_env().factory.all_solvers():
            # Multiple exits should be ignored
            s = Solver(name=sname)
            s.exit()
            s.exit()
            self.assertTrue(True)

    @skipIfNoQEForLogic(logics.LIA)
    def test_lia_qe_requiring_modulus(self):
        x = Symbol("x", INT)
        y = Symbol("y", INT)
        f = Exists([x], Equals(y, Times(x, Int(2))))
        try:
            res = qelim(f)
        except ConvertExpressionError as ex:
            # The modulus operator must be there
            self.assertIn("int_mod_congr", str(ex.expression))
        else:
            # Z3: the modulus becomes a division
            for i in range(-3, 4):
                even = res.substitute({y: Int(i)}).simplify()
                self.assertEqual(even, Bool(i % 2 == 0))

    @skipIfSolverNotAvailable("msat")
    def test_msat_partial_model(self):
        msat = Solver(name="msat")
        x, y = Symbol("x"), Symbol("y")
        msat.add_assertion(x)
        c = msat.solve()
        self.assertTrue(c)

        model = msat.get_model()
        self.assertNotIn(y, model)
        self.assertIn(x, model)
        msat.exit()

    @skipIfSolverNotAvailable("z3")
    def test_z3_model_iteration(self):
        x, y = Symbol("x"), Symbol("y")
        m = get_model(And(x, y), solver_name="z3")
        assert m is not None

        for _, v in m:
            self.assertEqual(v, TRUE())

    def test_exactlyone_w_generator(self):
        x, y = Symbol("x"), Symbol("y")

        elems = [x, y]
        f1 = ExactlyOne(elems)
        f2 = ExactlyOne(e for e in elems)

        self.assertEqual(f1, f2)

    def test_determinism(self):
        def get_set(env):
            mgr = env.formula_manager
            r = {mgr.Symbol(f"x{i}") for i in range(1000)}
            for f, _, _, _ in get_example_formulae(env):
                r |= {f}
            return r

        # As first thing on the environment we build the set of formulae
        l1 = list(get_set(get_env()))

        # We try this ten times...
        for _ in range(10):
            # Do something to screw up memory layout...
            for y in (Symbol(f"y{i}") for i in range(1000)):
                self.assertIsNotNone(y)

            with Environment() as new_env:
                # As first thing on the environment we build the set of formulae
                l_test = list(get_set(new_env))

                # The ordering of the sets should be the same...
                for i, f in enumerate(l1):
                    nf = new_env.formula_manager.normalize(f)
                    self.assertEqual(nf, l_test[i])

    def test_is_one(self):
        self.assertTrue(Int(1).is_one())
        self.assertTrue(Real(1).is_one())
        self.assertTrue(Int(0).is_zero())
        self.assertTrue(Real(0).is_zero())

    def test_cnf_as_set(self):
        r = cnf_as_set(Symbol("x"))
        self.assertEqual(type(r), frozenset)

    def test_substitute_to_real(self):
        p = Symbol("p", INT)
        f = LT(ToReal(p), Real(0))

        new_f = f.substitute({p: Real(1)}).simplify()
        self.assertEqual(new_f, Bool(False))

    def test_empty_string_symbol(self):
        with self.assertRaises(PysmtValueError):
            Symbol("")
        # SMT-LIB allows `||` as a symbol name (see #587), but pySMT
        # requires the user to opt-in explicitly.
        self.env.allow_empty_var_names = True
        self.assertNotEqual(Symbol(""), Symbol(" "))

    def test_empty_string_symbol_error_message(self):
        # Parsing a symbol with the empty name must point at the option
        # to enable, not fail with an unrelated message.
        smtlib = """(set-logic QF_BV)
        (declare-fun || () (_ BitVec 4))
        (assert (= || || ))
        (check-sat)"""
        with self.assertRaises(PysmtEmptySymbolNameError) as ctx:
            SmtLibParser().get_script(StringIO(smtlib))
        self.assertIn("allow_empty_var_names", str(ctx.exception))
        with self.assertRaises(PysmtEmptySymbolNameError):
            hr_parse("'' & x")
        # Once enabled, the empty name is just an undeclared symbol
        self.env.allow_empty_var_names = True
        with self.assertRaises(UndefinedSymbolError):
            hr_parse("'' & x")
        Symbol("")
        self.assertEqual(hr_parse("''"), Symbol(""))

    @skipIfNoSolverForLogic(logics.QF_BV)
    def test_empty_string_symbol_in_solvers(self):
        self.env.allow_empty_var_names = True
        empty = Symbol("", BVType(8))
        other = Symbol("other", BVType(8))
        f = Not(Equals(empty, other))
        for sname in self.env.factory.all_solvers(logic=logics.QF_BV):
            with Solver(name=sname, logic=logics.QF_BV) as s:
                s.add_assertion(f)
                self.assertTrue(s.solve(), sname)
                self.assertTrue(s.get_value(empty).is_bv_constant(), sname)
                # Round-trip, but only for converters that can back-convert
                # a regular symbol in the first place.
                try:
                    can_back = s.converter.back(s.converter.convert(other)) == other
                except Exception:
                    can_back = False
                if can_back:
                    self.assertEqual(
                        s.converter.back(s.converter.convert(empty)), empty, sname
                    )

    @skipIfNoSolverForLogic(logics.QF_BV)
    def test_empty_string_symbol_smtlib(self):
        # The benchmark reported in #587 declares `||` and `| |`.
        self.env.allow_empty_var_names = True
        txt = """(set-logic QF_BV)
        (declare-fun || () (_ BitVec 4))
        (declare-fun | | () (_ BitVec 4))
        (assert (not (= || | |)))
        (check-sat)"""
        script = SmtLibParser().get_script(StringIO(txt))
        self.assertEqual(
            {s.symbol_name() for s in script.get_declared_symbols()}, {"", " "}
        )
        self.assertSat(script.get_last_formula())

    def test_smtlib_info_quoting(self):
        cmd = SmtLibCommand(smtcmd.SET_INFO, [":source", "This\nis\nmultiline!"])
        output = cmd.serialize_to_string()
        self.assertEqual(output, "(set-info :source |This\nis\nmultiline!|)")

    def test_parse_define_fun(self):
        smtlib_input = (
            "(declare-fun z () Bool)(define-fun .def_1 ((z Bool)) Bool (and z z))"
        )
        parser = SmtLibParser()
        buffer_ = StringIO(smtlib_input)
        parser.get_script(buffer_)

    def test_parse_define_fun_bind(self):
        smtlib_input = (
            "(declare-fun y () Bool)(define-fun .def_1 ((z Bool)) Bool (and z z))"
        )
        parser = SmtLibParser()
        buffer_ = StringIO(smtlib_input)
        parser.get_script(buffer_)

    def test_parse_bvx_var(self):
        """bvX is a valid identifier."""
        smtlib_input = """
        (declare-fun bv1 () (_ BitVec 8))
        (assert (bvult (_ bv0 8) (bvmul (bvadd bv1 (_ bv1 8)) (_ bv5 8))))
        (check-sat)"""
        parser = SmtLibParser()
        buffer_ = StringIO(smtlib_input)
        script = parser.get_script(buffer_)
        # Check Parsed result
        iscript = iter(script)
        cmd = next(iscript)
        self.assertEqual(cmd.name, DECLARE_FUN)
        bv1 = cmd.args[0]
        self.assertEqual(bv1.symbol_type().width, 8)
        cmd = next(iscript)
        parsed_f = cmd.args[0]
        target_f = BVULT(BV(0, 8), BVMul(BVAdd(bv1, BV(1, 8)), BV(5, 8)))
        self.assertEqual(parsed_f, target_f)

    def test_simplify_times(self):
        a, b = Real(5), Real((1, 5))
        f = Times(a, b).simplify()
        self.assertEqual(f.constant_value(), 1)

    @skipIfSolverNotAvailable("yices")
    def test_yices_push(self):
        with Solver(name="yices") as solver:
            solver.add_assertion(FALSE())
            res = solver.solve()
            self.assertFalse(res)
            solver.push()
            solver.add_assertion(TRUE())
            res = solver.solve()
            self.assertFalse(res)
            solver.pop()

    def test_qf_bool_smt2(self):
        # QF_BOOL does not exist in SMT-LIB
        # This test is to enforce the consistent choice of QF_UF
        close_l = get_closer_smtlib_logic(logics.QF_BOOL)
        self.assertEqual(close_l, logics.QF_UF)
        # For BOOL we use LRA
        close_l = get_closer_smtlib_logic(logics.BOOL)
        self.assertEqual(close_l, logics.LRA)

    def test_exactly_one_unpacking(self):
        s1, s2 = Symbol("x"), Symbol("y")
        f1 = ExactlyOne(s for s in [s1, s2])
        f2 = ExactlyOne([s1, s2])
        f3 = ExactlyOne(s1, s2)

        self.assertEqual(f1, f2)
        self.assertEqual(f2, f3)

    @skipIfSolverNotAvailable("btor")
    def test_btor_bitwidth_bug_in_shift(self):
        # (384, 384, 9)
        # (x69 >> 1_384)
        s = Solver(name="btor")
        x69 = Symbol("x69", BVType(384))
        # BVLShr
        f = BVLShr(x69, BV(1, 384))
        c = s.converter.convert(f)
        self.assertIsNotNone(c)
        # BVLShl
        f = BVLShl(x69, BV(1, 384))
        c = s.converter.convert(f)
        self.assertIsNotNone(c)
        # BVAShr
        f = BVAShr(x69, BV(1, 384))
        c = s.converter.convert(f)
        self.assertIsNotNone(c)

    @skipIfSolverNotAvailable("btor")
    def test_btor_get_non_bool_value(self):
        with Solver(name="btor") as s:
            x = Symbol("x", BVType(16))
            s.add_assertion(Equals(x, BV(1, 16)))
            self.assertTrue(s.solve())
            self.assertEqual(s.get_value(Equals(x, BV(1, 16))), TRUE())
            self.assertEqual(s.get_value(BVAdd(x, BV(1, 16))), BV(2, 16))

    @skipIfSolverNotAvailable("btor")
    def test_btor_get_array_element(self):
        with Solver(name="btor") as s:
            x = Symbol("a", ArrayType(BVType(16), BVType(16)))
            s.add_assertion(Equals(Select(x, BV(1, 16)), BV(1, 16)))
            s.add_assertion(Equals(Select(x, BV(2, 16)), BV(3, 16)))
            self.assertTrue(s.solve())
            self.assertEqual(s.get_value(Select(x, BV(1, 16))), BV(1, 16))
            self.assertIsNotNone(s.get_value(x))

    def test_smtlib_define_fun_serialization(self):
        smtlib_input = "(define-fun init ((x Bool)) Bool (and x (and x (and x (and x (and x (and x x)))))))"
        parser = SmtLibParser()
        buffer_ = StringIO(smtlib_input)
        s = parser.get_script(buffer_)
        for c in s:
            res = c.serialize_to_string(daggify=False)
        self.assertEqual(res.replace("__x0", "x"), smtlib_input)

    @skipIfSolverNotAvailable("z3")
    def test_z3_nary_back(self):
        from z3 import Tactic

        r = Symbol("r", REAL)
        s = Symbol("s", REAL)
        t = Symbol("t", REAL)
        f = Equals(Times(r, s, t), Real(0))

        from pysmt.solvers.z3 import Z3Solver

        with Solver(name="z3") as solver:
            assert isinstance(solver, Z3Solver)
            z3_f = solver.converter.convert(f)
            z3_f = Tactic("simplify", solver.z3.ctx)(z3_f).as_expr()
            fp = solver.converter.back(z3_f)
            self.assertValid(Iff(f, fp), (f, fp))

    def test_array_initialization_printing(self):
        self.assertEqual(
            str(Array(INT, Int(0), {Int(1): Int(2)})), "Array{Int, Int}(0)[1 := 2]"
        )

    @skipIfSolverNotAvailable("btor")
    def test_boolector_assumptions(self):
        from pysmt.solvers.btor import BoolectorSolver

        with Solver(name="btor") as solver:
            assert isinstance(solver, BoolectorSolver)
            x = Symbol("x")
            y = Symbol("y")
            solver.add_assertion(Or(x, y))
            solver.solve([Not(x), Not(y)])
            btor_notx = solver.converter.convert(Not(x))
            btor_noty = solver.converter.convert(Not(y))
            self.assertEqual(solver.btor.Failed(btor_notx, btor_noty), [True, True])

    def test_parse_declare_const(self):
        smtlib_input = """
        (declare-const s Int)
        (check-sat)"""
        parser = SmtLibParser()
        buffer_ = StringIO(smtlib_input)
        script = parser.get_script(buffer_)
        self.assertIsNotNone(script)

    @skipIfSolverNotAvailable("z3")
    def test_z3_conversion_ite(self):
        with Solver(name="z3") as solver:
            x = Symbol("x")
            y = Symbol("y")
            f = Ite(x, y, FALSE())
            solver.add_assertion(f)
            self.assertTrue(solver.solve())

    def test_parse_exception(self):
        from pysmt.exceptions import PysmtSyntaxError

        smtlib_input = "(declare-const x x x Int)" + "(check-sat)"
        parser = SmtLibParser()
        buffer_ = StringIO(smtlib_input)
        try:
            parser.get_script(buffer_)
            self.assertFalse(True)
        except PysmtSyntaxError as ex:
            assert ex.pos_info is not None
            self.assertEqual(ex.pos_info[0], 0)
            self.assertEqual(ex.pos_info[1], 19)

    def test_parse_bvconst_width(self):
        smtlib_input = "(assert (bvugt #x10 #x10))"
        parser = SmtLibParser()
        buffer_ = StringIO(smtlib_input)
        expr = parser.get_script(buffer_).get_last_formula()
        const = expr.args()[0]
        self.assertEqual(const.bv_width(), 8, const.bv_width())

    def test_parse_bvconst_type_check(self):
        smtlib_input = "(assert (> #x10 #x10))"
        parser = SmtLibParser()
        buffer_ = StringIO(smtlib_input)
        with self.assertRaises(PysmtTypeError):
            _ = parser.get_script(buffer_).get_last_formula()

    def test_equality_typing(self):
        x = Symbol("x", BOOL)
        y = Symbol("y", BOOL)
        with self.assertRaises(PysmtTypeError):
            Equals(x, y)
        with self.assertRaises(PysmtTypeError):
            LE(x, y)

    def test_string_constant_quote_escaping_hr_printer(self):
        x = String('a"b')
        y = String('""')
        z = String('"')
        self.assertEqual('"a""b"', str(x))
        self.assertEqual('""""""', str(y))
        self.assertEqual('""""', str(z))

    def test_string_constant_quote_escaping_smtlib_printer(self):
        x = String('a"b')
        y = String('""')
        z = String('"')
        self.assertEqual('"a""b"', x.to_smtlib())
        self.assertEqual('""""""', y.to_smtlib())
        self.assertEqual('""""', z.to_smtlib())

    def test_string_constant_quote_escaping_parsing(self):
        script = """
        (declare-const x String)
        (assert (= x "a""b"))
        (assert (= x "\"\""))
        (assert (= x "\"\"\"\""))
        """

        p = SmtLibParser()
        buffer = StringIO(script)
        s = p.get_script(buffer)
        self.assertEqual('a"b', s.commands[1].args[0].arg(1).constant_value())
        self.assertEqual('"', s.commands[2].args[0].arg(1).constant_value())
        self.assertEqual('""', s.commands[3].args[0].arg(1).constant_value())

    def test_pysmt_syntax_error(self):
        from pysmt.exceptions import PysmtSyntaxError

        try:
            raise PysmtSyntaxError("'define-fun' expected", (5, 5))
        except PysmtSyntaxError as ex:
            self.assertEqual(str(ex), "Line 5, Col 5: 'define-fun' expected")

    def test_function_smtlib_print(self):
        f_t = FunctionType(BOOL, [BOOL])
        f0 = Symbol("f 0", f_t)
        f0_of_false = Function(f0, [Bool(False)])
        s = to_smtlib(f0_of_false, False)
        self.assertEqual(s, "(|f 0| false)")

    @skipIfSolverNotAvailable("yices")
    def test_yices_bv_overflow(self):
        smt_script = """
        (set-logic QF_BV)
        (declare-fun s0 () (_ BitVec 64))
        (define-fun s1 () (_ BitVec 64) #xFFFFFFFFFFFFFFFF)
        (define-fun s2 () Bool (= s1 s0))
        (assert s2)
        (check-sat)
        """
        from pysmt.smtlib.parser import get_formula_strict

        f = get_formula_strict(StringIO(smt_script))
        self.assertSat(f, solver_name="yices")

    @skipIfSolverNotAvailable("yices")
    def test_yices_bv_no_overflow(self):
        smt_script = """
        (set-logic QF_BV)
        (declare-fun s0 () (_ BitVec 64))
        (define-fun s1 () (_ BitVec 64) #x7FFFFFFFFFFFFFFF)
        (define-fun s2 () Bool (= s1 s0))
        (assert s2)
        (check-sat)
        """
        from pysmt.smtlib.parser import get_formula_strict

        f = get_formula_strict(StringIO(smt_script))
        self.assertSat(f, solver_name="yices")

    def test_get_atoms_array_select(self):
        a = Symbol("a", ArrayType(INT, BOOL))
        x = Symbol("x", INT)
        p = Symbol("p", BOOL)

        phi = And(Iff(Select(a, x), p), Equals(x, Int(1)))

        atoms = phi.get_atoms()

        self.assertEqual(len(atoms), 3)
        self.assertIn(Select(a, x), atoms)
        self.assertIn(p, atoms)
        self.assertIn(Equals(x, Int(1)), atoms)

    @skipIfSolverNotAvailable("yices")
    def test_yices_quantifier(self):
        x = Symbol("x", REAL)
        f = ForAll([x], LE(x, Real(0)))
        with self.assertRaises(InternalSolverError), Solver(name="yices") as s:
            s.add_assertion(f)
            self.assertFalse(s.solve())

    @skipIfSolverNotAvailable("msat")
    def test_msat_all_sat_theory_atoms(self):
        # Regression test: MathSAT5Solver.all_sat must accept arbitrary
        # SMT-atoms as "important" terms, not only Boolean symbols.
        # Previously the "important" terms were converted with a helper
        # (_var2term) that assumed each term was a declared symbol, so
        # passing a theory atom raised an AssertionError.
        x = Symbol("x", INT)
        f = And(LE(Int(0), x), LE(x, Int(5)))
        atom = LE(x, Int(2))  # a theory atom, not a Boolean symbol

        from pysmt.solvers.msat import MathSAT5Solver

        result: list[FNode] = []

        def callback(model, converter, res):
            res.append(And(converter.back(v) for v in model))
            return 1  # continue enumeration

        with Solver(
            name="msat",
            solver_options={
                "dpll.allsat_minimize_model": "false",
                "dpll.allsat_allow_duplicates": "false",
                "preprocessor.toplevel_propagation": "false",
                "preprocessor.simplification": "0",
            },
        ) as msat:
            assert isinstance(msat, MathSAT5Solver)
            msat.add_assertion(f)
            # This call used to raise AssertionError on a theory atom.
            msat.all_sat([atom], lambda m: callback(m, msat.converter, result))

        # The atom can be both true (x in [0,2]) and false (x in [3,5]),
        # so we expect exactly the two disjoint total assignments.
        self.assertEqual(len(result), 2, result)
        self.assertIn(atom, result)
        self.assertIn(Not(atom), result)


if __name__ == "__main__":
    main()

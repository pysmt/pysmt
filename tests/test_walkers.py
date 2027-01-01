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

from typing import Any

import pysmt.operators as op
from pysmt.exceptions import PysmtTypeError, UnsupportedOperatorError
from pysmt.formula import FormulaManager
from pysmt.shortcuts import (
    FALSE,
    GT,
    LT,
    TRUE,
    And,
    Equals,
    Exists,
    ForAll,
    FreshSymbol,
    Function,
    Iff,
    Int,
    Minus,
    Not,
    Or,
    Plus,
    Real,
    Symbol,
    get_env,
    substitute,
)
from pysmt.substituter import FunctionInterpretation, MGSubstituter, MSSubstituter
from pysmt.typing import BOOL, INT, REAL, FunctionType
from pysmt.walkers import DagWalker, IdentityDagWalker, TreeWalker, handles
from pysmt.walkers.generic import nt_to_fun
from tests import TestCase, main
from tests.examples import get_example_formulae


class TestWalkers(TestCase):
    def test_subst(self):
        varA = Symbol("At", INT)
        varB = Symbol("Bt", INT)

        f = And(LT(varA, Plus(varB, Int(1))), GT(varA, Minus(varB, Int(1))))
        g = Equals(varA, varB)
        h = Iff(f, g)

        res = substitute(h, subs={varA: varB})

        self.assertEqual(res, h.substitute({varA: varB}))

        res = substitute(h, subs={varA: Int(1)})
        self.assertEqual(res, h.substitute({varA: Int(1)}))

    def test_substituter_conditions(self):
        x = Symbol("x")
        y = Symbol("y")
        and_x_x = And(x, x)
        ftype = FunctionType(BOOL, [BOOL])
        f = Symbol("f", ftype)

        # 1. All arguments must be terms
        args_good = {x: y}
        args_bad = {x: f}

        substitute(and_x_x, args_good)
        with self.assertRaisesRegex(PysmtTypeError, " substitutions"):
            substitute(and_x_x, args_bad)

        # 2. All arguments belong to the manager of the substituter.
        new_mgr = FormulaManager(get_env())
        new_x = new_mgr.Symbol("x")
        self.assertNotEqual(x, new_x)
        args_1 = {x: new_x}
        args_2 = {new_x: new_x}

        with self.assertRaisesRegex(PysmtTypeError, "Formula Manager"):
            substitute(and_x_x, args_1)

        with self.assertRaisesRegex(PysmtTypeError, "Formula Manager."):
            substitute(and_x_x, args_2)

        with self.assertRaisesRegex(PysmtTypeError, "substitute()"):
            substitute(f, {x: x})

    def test_substituter_interpretations_in_quantifiers(self):
        x = Symbol("x", INT)
        UF_XOR = Symbol("uf_xor", FunctionType(INT, [INT, INT]))
        f = ForAll([x], Equals(Function(UF_XOR, [x, x]), Int(0)))

        class XORInterpreter(FunctionInterpretation):
            def __init__(self):
                pass

            def interpret(self, env, args):
                if args[0] == args[1]:
                    return Int(0)
                return Function(UF_XOR, args)

        subs = f.substitute({}, interpretations={UF_XOR: XORInterpreter()})

        self.assertEqual(subs, ForAll([x], Equals(Int(0), Int(0))))

    def test_undefined_node(self):
        varA = Symbol("At", INT)

        dag_walker: DagWalker[Any] = DagWalker()
        with self.assertRaises(UnsupportedOperatorError):
            dag_walker.walk(varA)

        tree_walker = TreeWalker()
        with self.assertRaises(UnsupportedOperatorError):
            tree_walker.walk(varA)

    def test_walker_new_operators_complete(self):
        idx = op.new_node_type(node_str="fancy_new_node")
        fun_name = nt_to_fun(idx)

        # A node type introduced after the class was defined has no
        # dedicated walk_* method: dispatch falls back to walk_error.
        self.assertFalse(hasattr(IdentityDagWalker, fun_name))

        # Use a mixin to handle the node type (the method name matches
        # nt_to_fun, so it is picked up by class-based dispatch).
        class FancyNewNodeWalkerMixin:
            def walk_fancy_new_node(self, formula, args, **kwargs):
                raise UnsupportedOperatorError

        class IdentityDagWalker2(IdentityDagWalker, FancyNewNodeWalkerMixin):
            pass

        self.assertEqual(
            getattr(IdentityDagWalker2, fun_name),
            FancyNewNodeWalkerMixin.walk_fancy_new_node,
        )

    def test_identity_walker_simple(self):

        class MyWalker(IdentityDagWalker):
            @handles(op.AND)
            def walk_and_to_or(self, formula, args, **kwargs):
                return Or(args)

            @handles(op.OR)
            def walk_or_to_and(self, formula, args, **kwargs):
                return And(args)

        walker = MyWalker(env=get_env())

        x, y, z = Symbol("x"), Symbol("y"), Symbol("z")

        cnf = And(Or(x, y, z), Or(z, Not(y)))
        fake_dnf = Or(And(x, y, z), And(z, Not(y)))
        result = walker.walk(cnf)
        self.assertEqual(result, fake_dnf)

        alternation = Or(cnf, Not(cnf))
        expected = And(fake_dnf, Not(fake_dnf))
        result = walker.walk(alternation)
        self.assertEqual(result, expected)

    def test_identity_dag_walker(self):
        idw = IdentityDagWalker()
        for f, _, _, _ in get_example_formulae():
            rebuilt = idw.walk(f)
            self.assertTrue(rebuilt == f, "Rebuilt formula is not identical")

    def test_substitution_on_quantifiers(self):
        x, y = FreshSymbol(), FreshSymbol()

        # y /\ Forall x. x /\ y.
        f = And(y, ForAll([x], And(x, y)))

        # Symbols within the quantified formula are not free symbols
        # and should not be substituted.
        subs = {y: TRUE()}
        f_subs = substitute(f, subs).simplify()
        self.assertEqual(f_subs, ForAll([x], x))

        subs = {x: TRUE()}
        f_subs = substitute(f, subs).simplify()
        self.assertEqual(f_subs, f)

    def test_substitution_avoids_capture(self):
        x, y, z = Symbol("xc", INT), Symbol("yc", INT), Symbol("zc", INT)
        for quantifier in (ForAll, Exists):
            for substituter in (MGSubstituter, MSSubstituter):
                f = quantifier([x, z], And(Equals(x, y), LT(z, y)))
                res = substituter(self.env).substitute(f, {y: x})
                # x is free in the result: only the bound x is renamed
                self.assertEqual(res.node_type(), f.node_type())
                self.assertEqual(res.get_free_variables(), {x})
                new_x = next(v for v in res.quantifier_vars() if v != z)
                self.assertNotEqual(new_x, x)
                self.assertEqual(res.arg(0), And(Equals(new_x, x), LT(z, x)))

                # No renaming if the inserted term does not end up in the body
                self.assertEqual(substituter(self.env).substitute(f, {z: x}), f)
                g = quantifier([x], LT(x, Int(3)))
                self.assertEqual(substituter(self.env).substitute(g, {y: x}), g)

                # No renaming if a key has its variables in the body but
                # does not occur there, so a key on the quantifier matches
                h = quantifier([x], LT(x, y))
                subs = {Plus(y, Int(1)): x}
                self.assertEqual(substituter(self.env).substitute(h, subs), h)
                subs[h] = TRUE()
                self.assertEqual(substituter(self.env).substitute(h, subs), TRUE())

                # The quantifier is a key: MGS replaces it, MSS renames x
                res = substituter(self.env).substitute(f, {y: x, f: FALSE()})
                if substituter is MGSubstituter:
                    self.assertEqual(res, FALSE())
                else:
                    self.assertEqual(res.get_free_variables(), {x})

    def test_substitution_complex(self):
        x, y = Symbol("x", REAL), Symbol("y", REAL)
        # y = 0 /\ (Forall x. x > 3 /\ y < 2)
        f = And(Equals(y, Real(0)), ForAll([x], And(GT(x, Real(3)), LT(y, Real(2)))))

        subs = {y: Real(0), ForAll([x], And(GT(x, Real(3)), LT(y, Real(2)))): TRUE()}
        f_subs = substitute(f, subs).simplify()
        if self.env.SubstituterClass == MGSubstituter:
            self.assertEqual(f_subs, TRUE())
        else:
            # In the MSS the y=0 substitution is performed first,
            # therefore, the overall quantified expression does not
            # match the one defined in the substitution map.
            # See test_substitution_complex_mss for a positive example.
            self.assertEqual(f_subs, ForAll([x], GT(x, Real(3))))

    def test_substitution_complex_mss(self):
        x, y = FreshSymbol(REAL), FreshSymbol(REAL)
        # y = 0 /\ (Forall x. x > 3 /\ y < 2)
        f = And(Equals(y, Real(0)), ForAll([x], And(GT(x, Real(3)), LT(y, Real(2)))))
        subs = {
            y: Real(0),
            ForAll([x], And(GT(x, Real(3)), LT(Real(0), Real(2)))): TRUE(),
        }
        f_subs = MSSubstituter(env=self.env).substitute(f, subs).simplify()
        self.assertEqual(f_subs, TRUE())

    def test_substitution_term(self):
        x, y = FreshSymbol(REAL), FreshSymbol(REAL)

        # y = 0 /\ Forall x. x > 3
        f = And(Equals(y, Real(0)), ForAll([x], GT(x, Real(3))))

        subs = {GT(x, Real(3)): TRUE()}
        f_subs = substitute(f, subs)
        # Since 'x' is quantified, we cannot replace the term
        # therefore the substitution does not yield any result.
        self.assertEqual(f_subs, f)

    def test_substitution_on_functions(self):
        i, r = FreshSymbol(INT), FreshSymbol(REAL)
        f = Symbol("f", FunctionType(BOOL, [INT, REAL]))

        phi = Function(f, [Plus(i, Int(1)), Minus(r, Real(2))])

        phi_sub = substitute(phi, {i: Int(0)}).simplify()
        self.assertEqual(phi_sub, Function(f, [Int(1), Minus(r, Real(2))]))

        phi_sub = substitute(phi, {r: Real(0)}).simplify()
        self.assertEqual(phi_sub, Function(f, [Plus(i, Int(1)), Real(-2)]))

        phi_sub = substitute(phi, {r: Real(0), i: Int(0)}).simplify()
        self.assertEqual(phi_sub, Function(f, [Int(1), Real(-2)]))

    def test_iterative_get_free_variables(self):
        f = Symbol("x")
        for _ in range(1000):
            f = And(f, f)

        cone = f.get_free_variables()
        self.assertEqual(cone, {Symbol("x")})

    def test_walk_error(self):
        """All walk methods by default call walk_error."""
        from pysmt.walkers import DagWalker

        x = Symbol("x")
        w: DagWalker[Any] = DagWalker()
        for o in op.ALL_TYPES:
            f = getattr(w, nt_to_fun(o))
            with self.assertRaises(UnsupportedOperatorError):
                f(x)

    def test_substitute_after_exception(self):
        x, y, r = Symbol("x"), Symbol("y"), Symbol("r", REAL)
        for f in (And(x, GT(r, Real(1))), And(GT(r, Real(1)), x)):
            with self.assertRaises(PysmtTypeError):
                f.substitute({x: y, r: x})
            # They do not use x := y, and they do not go on with f
            for value in (TRUE(), FALSE()):
                self.assertEqual(Or(x, y).substitute({x: value}), Or(value, y))

    def test_walk_after_interrupt(self):
        class Interrupted(IdentityDagWalker):
            interrupt = True

            def walk_not(self, formula, args, **kwargs):
                if self.interrupt:
                    raise KeyboardInterrupt
                return self.mgr.Not(args[0])

        x, y, z = (Symbol(n) for n in "xyz")
        walker = Interrupted()
        for f in (And(x, Not(y)), And(Not(z), x)):
            walker.interrupt = True
            with self.assertRaises(KeyboardInterrupt):
                walker.walk(f)
            walker.interrupt = False
            self.assertEqual(walker.walk(Or(x, y)), Or(x, y))
            self.assertEqual(walker.walk(f), f)

    def test_walker_super(self):
        from pysmt.walkers import DagWalker

        class WalkA(DagWalker):
            def __init__(self):
                DagWalker.__init__(self)

            def walk_symbol(self, formula, args, **kwargs):
                return "A" + str(formula)

        class WalkB(WalkA):
            def __init__(self):
                WalkA.__init__(self)

            def walk_symbol(self, formula, args, **kwargs):
                s = WalkA.super(self, formula, args, **kwargs)
                return "B" + str(s)

        class WalkC(WalkB):
            def __init__(self):
                WalkB.__init__(self)

            def walk_symbol(self, formula, args, **kwargs):
                s = WalkB.walk_symbol(self, formula, args, **kwargs)
                return "C" + str(s)

        wc = WalkC()
        res = wc.walk(Symbol("x"))
        self.assertEqual(res, "CBAx")

    def test_substituter_instance(self):
        from pysmt.substituter import Substituter

        with self.assertRaises(NotImplementedError):
            Substituter(env=self.env)


if __name__ == "__main__":
    main()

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
from typing import TYPE_CHECKING, Any, TextIO

import pysmt.operators as op
from pysmt.utils import smtlib_quote
from pysmt.walkers import DagWalker, TreeWalker, handles

if TYPE_CHECKING:
    from collections.abc import Callable, Sequence

    from pysmt.fnode import FNode
    from pysmt.smtlib.annotations import Annotations


def write_annotations(f: Callable) -> Callable:
    def resf(self, formula, *args, **kwargs):
        annots = self.annotations
        if annots is not None and formula in annots:
            self.write("(! ")
        res = f(self, formula, *args, **kwargs)
        # all of the items must be yielded to avoid printing out of order
        if res is not None:
            yield from res
        if annots is not None and formula in annots:
            for key, values in annots[formula].items():
                self.write(f" :{key!s}")
                for value in values:
                    self.write(f" {value!s}")
            self.write(")")

    return resf


def write_annotations_dag(f: Callable) -> Callable:
    def resf(self, formula, *args, **kwargs):
        annots = self.annotations
        res = f(self, formula, *args, **kwargs)
        if annots is None or formula not in annots:
            return res
        items = []
        for key, values in annots[formula].items():
            items.append(f" :{key}")
            items.extend(f" {v}" for v in values)
        kv = "".join(items)
        return f"(! {res}{kv})"

    return resf


def default_symbol_name(symbol: FNode) -> str:
    return smtlib_quote(symbol.symbol_name())


class SmtPrinter(TreeWalker):
    def __init__(
        self,
        stream: TextIO,
        annotations=None,
        env=None,
        symbol_name: Callable[[FNode], str] | None = None,
    ):
        TreeWalker.__init__(self, env=env)
        self.stream = stream
        self.write = self.stream.write
        self.mgr = self.env.formula_manager
        self.annotations = annotations
        self.symbol_name = symbol_name or default_symbol_name

    def printer(self, f):
        self.walk(f)

    def walk_threshold(self, formula):
        """This is a complete printer"""
        raise NotImplementedError

    @write_annotations
    def walk_nary(self, formula, operator):
        self.write(f"({operator}")
        for s in formula.args():
            self.write(" ")
            yield s
        self.write(")")

    def walk_and(self, formula):
        return self.walk_nary(formula, "and")

    def walk_or(self, formula):
        return self.walk_nary(formula, "or")

    def walk_not(self, formula):
        return self.walk_nary(formula, "not")

    def walk_implies(self, formula):
        return self.walk_nary(formula, "=>")

    def walk_iff(self, formula):
        return self.walk_nary(formula, "=")

    def walk_plus(self, formula):
        return self.walk_nary(formula, "+")

    def walk_minus(self, formula):
        return self.walk_nary(formula, "-")

    def walk_times(self, formula):
        return self.walk_nary(formula, "*")

    def walk_equals(self, formula):
        return self.walk_nary(formula, "=")

    def walk_le(self, formula):
        return self.walk_nary(formula, "<=")

    def walk_lt(self, formula):
        return self.walk_nary(formula, "<")

    def walk_ite(self, formula):
        return self.walk_nary(formula, "ite")

    def walk_toreal(self, formula):
        return self.walk_nary(formula, "to_real")

    def walk_toint(self, formula):
        return self.walk_nary(formula, "to_int")

    def walk_div(self, formula):
        # op.DIV is 'div' on Ints and '/' on Reals
        is_int = self.env.stc.get_type(formula).is_int_type()
        return self.walk_nary(formula, "div" if is_int else "/")

    def walk_pow(self, formula):
        return self.walk_nary(formula, "pow")

    def walk_bv_and(self, formula):
        return self.walk_nary(formula, "bvand")

    def walk_bv_or(self, formula):
        return self.walk_nary(formula, "bvor")

    def walk_bv_not(self, formula):
        return self.walk_nary(formula, "bvnot")

    def walk_bv_xor(self, formula):
        return self.walk_nary(formula, "bvxor")

    def walk_bv_add(self, formula):
        return self.walk_nary(formula, "bvadd")

    def walk_bv_sub(self, formula):
        return self.walk_nary(formula, "bvsub")

    def walk_bv_neg(self, formula):
        return self.walk_nary(formula, "bvneg")

    def walk_bv_mul(self, formula):
        return self.walk_nary(formula, "bvmul")

    def walk_bv_udiv(self, formula):
        return self.walk_nary(formula, "bvudiv")

    def walk_bv_urem(self, formula):
        return self.walk_nary(formula, "bvurem")

    def walk_bv_lshl(self, formula):
        return self.walk_nary(formula, "bvshl")

    def walk_bv_lshr(self, formula):
        return self.walk_nary(formula, "bvlshr")

    def walk_bv_ult(self, formula):
        return self.walk_nary(formula, "bvult")

    def walk_bv_ule(self, formula):
        return self.walk_nary(formula, "bvule")

    def walk_bv_slt(self, formula):
        return self.walk_nary(formula, "bvslt")

    def walk_bv_sle(self, formula):
        return self.walk_nary(formula, "bvsle")

    def walk_bv_concat(self, formula):
        return self.walk_nary(formula, "concat")

    def walk_bv_comp(self, formula):
        return self.walk_nary(formula, "bvcomp")

    def walk_bv_ashr(self, formula):
        return self.walk_nary(formula, "bvashr")

    def walk_bv_sdiv(self, formula):
        return self.walk_nary(formula, "bvsdiv")

    def walk_bv_srem(self, formula):
        return self.walk_nary(formula, "bvsrem")

    def walk_bv_tonatural(self, formula):
        return self.walk_nary(formula, "bv2nat")

    def walk_array_select(self, formula):
        return self.walk_nary(formula, "select")

    def walk_array_store(self, formula):
        return self.walk_nary(formula, "store")

    @write_annotations
    def walk_symbol(self, formula):
        self.write(self.symbol_name(formula))

    def walk_function(self, formula):
        return self.walk_nary(formula, self.symbol_name(formula.function_name()))

    @write_annotations
    def walk_int_constant(self, formula):
        if formula.constant_value() < 0:
            self.write("(- " + str(-formula.constant_value()) + ")")
        else:
            self.write(str(formula.constant_value()))

    @write_annotations
    def walk_real_constant(self, formula):
        if formula.constant_value() < 0:
            template = "(- %s)"
        else:
            template = "%s"

        (n, d) = (
            abs(formula.constant_value().numerator),
            formula.constant_value().denominator,
        )
        if d != 1:
            res = template % ("(/ " + str(n) + ".0 " + str(d) + ".0)")
        else:
            res = template % (str(n) + ".0")

        self.write(res)

    @write_annotations
    def walk_bool_constant(self, formula):
        if formula.constant_value():
            self.write("true")
        else:
            self.write("false")

    @write_annotations
    def walk_bv_constant(self, formula):
        self.write("#b" + formula.bv_bin_str())

    @write_annotations
    def walk_str_constant(self, formula):
        self.write('"' + formula.constant_value().replace('"', '""') + '"')

    def walk_forall(self, formula):
        return self._walk_quantifier("forall", formula)

    def walk_exists(self, formula):
        return self._walk_quantifier("exists", formula)

    @write_annotations
    def _walk_quantifier(self, operator, formula):
        assert len(formula.quantifier_vars()) > 0
        self.write(f"({operator} (")

        for s in formula.quantifier_vars():
            self.write("(")
            yield s
            self.write(f" {s.symbol_type().as_smtlib(False)})")

        self.write(") ")
        yield formula.arg(0)
        self.write(")")

    @write_annotations
    def walk_bv_extract(self, formula):
        self.write(
            f"((_ extract {formula.bv_extract_end()} {formula.bv_extract_start()}) "
        )
        yield formula.arg(0)
        self.write(")")

    @handles(op.BV_ROR, op.BV_ROL)
    @write_annotations
    def walk_bv_rotate(self, formula):
        if formula.is_bv_ror():
            rotate_type = "rotate_right"
        else:
            assert formula.is_bv_rol()
            rotate_type = "rotate_left"
        self.write(f"((_ {rotate_type} {formula.bv_rotation_step()}) ")
        yield formula.arg(0)
        self.write(")")

    @handles(op.BV_ZEXT, op.BV_SEXT)
    @write_annotations
    def walk_bv_extend(self, formula):
        if formula.is_bv_zext():
            extend_type = "zero_extend"
        else:
            assert formula.is_bv_sext()
            extend_type = "sign_extend"
        self.write(f"((_ {extend_type} {formula.bv_extend_step()}) ")
        yield formula.arg(0)
        self.write(")")

    @write_annotations
    def walk_str_length(self, formula):
        self.write("(str.len ")
        self.walk(formula.arg(0))
        self.write(")")

    @write_annotations
    def walk_str_charat(self, formula, **kwargs):
        self.write("( str.at ")
        self.walk(formula.arg(0))
        self.write(" ")
        self.walk(formula.arg(1))
        self.write(")")

    @write_annotations
    def walk_str_concat(self, formula, **kwargs):
        self.write("( str.++ ")
        for arg in formula.args():
            self.walk(arg)
            self.write(" ")
        self.write(")")

    @write_annotations
    def walk_str_contains(self, formula, **kwargs):
        self.write("( str.contains ")
        self.walk(formula.arg(0))
        self.write(" ")
        self.walk(formula.arg(1))
        self.write(")")

    @write_annotations
    def walk_str_indexof(self, formula, **kwargs):
        self.write("( str.indexof ")
        self.walk(formula.arg(0))
        self.write(" ")
        self.walk(formula.arg(1))
        self.write(" ")
        self.walk(formula.arg(2))
        self.write(")")

    @write_annotations
    def walk_str_replace(self, formula, **kwargs):
        self.write("( str.replace ")
        self.walk(formula.arg(0))
        self.write(" ")
        self.walk(formula.arg(1))
        self.write(" ")
        self.walk(formula.arg(2))
        self.write(")")

    @write_annotations
    def walk_str_substr(self, formula, **kwargs):
        self.write("( str.substr ")
        self.walk(formula.arg(0))
        self.write(" ")
        self.walk(formula.arg(1))
        self.write(" ")
        self.walk(formula.arg(2))
        self.write(")")

    @write_annotations
    def walk_str_prefixof(self, formula, **kwargs):
        self.write("( str.prefixof ")
        self.walk(formula.arg(0))
        self.write(" ")
        self.walk(formula.arg(1))
        self.write(")")

    @write_annotations
    def walk_str_suffixof(self, formula, **kwargs):
        self.write("( str.suffixof ")
        self.walk(formula.arg(0))
        self.write(" ")
        self.walk(formula.arg(1))
        self.write(")")

    @write_annotations
    def walk_str_to_int(self, formula, **kwargs):
        self.write("( str.to.int ")
        self.walk(formula.arg(0))
        self.write(")")

    @write_annotations
    def walk_int_to_str(self, formula, **kwargs):
        self.write("( int.to.str ")
        self.walk(formula.arg(0))
        self.write(")")

    @write_annotations
    def walk_array_value(self, formula):
        assign = formula.array_value_assigned_values_map()
        for _ in range(len(assign)):
            self.write("(store ")

        self.write(f"((as const {self.env.stc.get_type(formula).as_smtlib(False)}) ")
        yield formula.array_value_default()
        self.write(")")

        for k in sorted(assign, key=str):
            self.write(" ")
            yield k
            self.write(" ")
            yield assign[k]
            self.write(")")


class SmtDagPrinter(DagWalker):
    def __init__(
        self,
        stream: TextIO,
        template: str = ".def_%d",
        annotations: Annotations | None = None,
        env=None,
        symbol_name: Callable[[FNode], str] | None = None,
    ):
        DagWalker.__init__(self, env=env, invalidate_memoization=True)
        self.stream = stream
        self.write = self.stream.write
        self.openings = 0
        self.name_seed = 0
        self.template = template
        self.names: set[str] | None = None
        self.mgr = self.env.formula_manager
        self.annotations = annotations
        self.symbol_name = symbol_name or default_symbol_name

    def _push_with_children_to_stack(self, formula: FNode, **kwargs):
        """Add children to the stack."""

        # Deal with quantifiers
        if formula.is_quantifier():
            # 1. We invoke the relevant function (walk_exists or
            #    walk_forall) to print the formula
            res = self.__class__.super(self, formula, args=None, **kwargs)

            # 2. We memoize the result
            key = self._get_key(formula, **kwargs)
            self.memoization[key] = res
        else:
            DagWalker._push_with_children_to_stack(self, formula, **kwargs)

    def printer(self, f: FNode):
        self.openings = 0
        self.name_seed = 0
        self.names = {self.symbol_name(x) for x in self.env.fvo.get_free_variables(f)}

        key = self.walk(f)
        self.write(key)
        self.write(")" * self.openings)

    def _new_symbol(self) -> str:
        assert self.names is not None
        while (self.template % self.name_seed) in self.names:
            self.name_seed += 1
        res = self.template % self.name_seed
        self.name_seed += 1
        return res

    @write_annotations_dag
    def walk_nary(self, formula, args, operator):
        assert formula is not None
        sym = self._new_symbol()
        self.openings += 1
        self.write(f"(let (({sym} ({operator}")
        for s in args:
            self.write(" ")
            self.write(s)
        self.write("))) ")
        return sym

    def walk_and(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "and")

    def walk_or(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "or")

    def walk_not(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "not")

    def walk_implies(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "=>")

    def walk_iff(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "=")

    def walk_plus(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "+")

    def walk_minus(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "-")

    def walk_times(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "*")

    def walk_equals(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "=")

    def walk_le(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "<=")

    def walk_lt(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "<")

    def walk_ite(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "ite")

    def walk_toreal(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "to_real")

    def walk_toint(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "to_int")

    def walk_div(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        # op.DIV is 'div' on Ints and '/' on Reals
        is_int = self.env.stc.get_type(formula).is_int_type()
        return self.walk_nary(formula, args, "div" if is_int else "/")

    def walk_pow(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "pow")

    def walk_bv_and(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvand")

    def walk_bv_or(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvor")

    def walk_bv_not(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvnot")

    def walk_bv_xor(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvxor")

    def walk_bv_add(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvadd")

    def walk_bv_sub(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvsub")

    def walk_bv_neg(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvneg")

    def walk_bv_mul(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvmul")

    def walk_bv_udiv(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvudiv")

    def walk_bv_urem(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:

        return self.walk_nary(formula, args, "bvurem")

    def walk_bv_lshl(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvshl")

    def walk_bv_lshr(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvlshr")

    def walk_bv_ult(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvult")

    def walk_bv_ule(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvule")

    def walk_bv_slt(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvslt")

    def walk_bv_sle(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvsle")

    def walk_bv_concat(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "concat")

    def walk_bv_comp(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvcomp")

    def walk_bv_ashr(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvashr")

    def walk_bv_sdiv(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvsdiv")

    def walk_bv_srem(self, formula: FNode, args: Sequence[str], **kwargs: Any) -> str:
        return self.walk_nary(formula, args, "bvsrem")

    def walk_bv_tonatural(
        self, formula: FNode, args: Sequence[str], **kwargs: Any
    ) -> str:
        return self.walk_nary(formula, args, "bv2nat")

    def walk_array_select(
        self, formula: FNode, args: Sequence[str], **kwargs: Any
    ) -> str:
        return self.walk_nary(formula, args, "select")

    def walk_array_store(
        self, formula: FNode, args: Sequence[str], **kwargs: Any
    ) -> str:
        return self.walk_nary(formula, args, "store")

    @write_annotations_dag
    def walk_symbol(self, formula, **kwargs):
        return self.symbol_name(formula)

    def walk_function(self, formula: FNode, args: Sequence[str], **kwargs) -> str:
        return self.walk_nary(formula, args, self.symbol_name(formula.function_name()))

    @write_annotations_dag
    def walk_int_constant(self, formula, **kwargs):
        if formula.constant_value() < 0:
            return "(- " + str(-formula.constant_value()) + ")"
        else:
            return str(formula.constant_value())

    @write_annotations_dag
    def walk_real_constant(self, formula, **kwargs):
        if formula.constant_value() < 0:
            template = "(- %s)"
        else:
            template = "%s"

        (n, d) = (
            abs(formula.constant_value().numerator),
            formula.constant_value().denominator,
        )
        if d != 1:
            return template % ("(/ " + str(n) + ".0 " + str(d) + ".0)")
        else:
            return template % (str(n) + ".0")

    @write_annotations_dag
    def walk_bv_constant(self, formula, **kwargs):
        short_res = str(bin(formula.constant_value()))[2:]
        if formula.constant_value() >= 0:
            filler = "0"
        else:
            raise NotImplementedError
        res = short_res.rjust(formula.bv_width(), filler)
        return "#b" + res

    @write_annotations_dag
    def walk_bool_constant(self, formula, **kwargs):
        if formula.constant_value():
            return "true"
        else:
            return "false"

    @write_annotations_dag
    def walk_str_constant(self, formula, **kwargs):
        return '"' + formula.constant_value().replace('"', '""') + '"'

    def walk_forall(self, formula: FNode, args: Sequence[str] | None, **kwargs) -> str:
        return self._walk_quantifier("forall", formula, args)

    def walk_exists(self, formula: FNode, args: Sequence[str] | None, **kwargs) -> str:
        return self._walk_quantifier("exists", formula, args)

    @write_annotations_dag
    def _walk_quantifier(self, operator, formula, args):
        assert args is None
        assert len(formula.quantifier_vars()) > 0
        sym = self._new_symbol()
        self.openings += 1

        self.write(f"(let (({sym} ({operator} (")

        for s in formula.quantifier_vars():
            self.write("(")
            self.write(self.symbol_name(s))
            self.write(f" {s.symbol_type().as_smtlib(False)})")
        self.write(") ")

        subprinter = SmtDagPrinter(
            self.stream, env=self.env, symbol_name=self.symbol_name
        )
        subprinter.printer(formula.arg(0))

        self.write(")))")
        return sym

    @write_annotations_dag
    def walk_bv_extract(self, formula, args, **kwargs):
        assert formula is not None
        sym = self._new_symbol()
        self.openings += 1
        self.write(
            f"(let (({sym} ((_ extract "
            f"{formula.bv_extract_end()} {formula.bv_extract_start()})"
        )
        for s in args:
            self.write(" ")
            self.write(s)
        self.write("))) ")
        return sym

    @handles(op.BV_SEXT, op.BV_ZEXT)
    @write_annotations_dag
    def walk_bv_extend(self, formula, args, **kwargs):
        # pylint: disable=unused-argument
        if formula.is_bv_zext():
            extend_type = "zero_extend"
        else:
            assert formula.is_bv_sext()
            extend_type = "sign_extend"

        sym = self._new_symbol()
        self.openings += 1
        self.write(f"(let (({sym} ((_ {extend_type} {formula.bv_extend_step()})")
        for s in args:
            self.write(" ")
            self.write(s)
        self.write("))) ")
        return sym

    @handles(op.BV_ROR, op.BV_ROL)
    @write_annotations_dag
    def walk_bv_rotate(self, formula, args, **kwargs):
        # pylint: disable=unused-argument
        if formula.is_bv_ror():
            rotate_type = "rotate_right"
        else:
            assert formula.is_bv_rol()
            rotate_type = "rotate_left"

        sym = self._new_symbol()
        self.openings += 1
        self.write(f"(let (({sym} ((_ {rotate_type} {formula.bv_rotation_step()})")
        for s in args:
            self.write(" ")
            self.write(s)
        self.write("))) ")
        return sym

    @write_annotations_dag
    def walk_str_length(self, formula, args, **kwargs):
        return f"(str.len {args[0]})"

    @write_annotations_dag
    def walk_str_charat(self, formula, args, **kwargs):
        return f"( str.at {args[0]} {args[1]} )"

    @write_annotations_dag
    def walk_str_concat(self, formula, args, **kwargs):
        sym = self._new_symbol()
        self.openings += 1
        self.write("(let (({} ({}".format(sym, "str.++ "))
        for s in args:
            self.write(" ")
            self.write(s)
        self.write("))) ")
        return sym

    @write_annotations_dag
    def walk_str_contains(self, formula, args, **kwargs):
        return f"( str.contains {args[0]} {args[1]})"

    @write_annotations_dag
    def walk_str_indexof(self, formula, args, **kwargs):
        return f"( str.indexof {args[0]} {args[1]} {args[2]} )"

    @write_annotations_dag
    def walk_str_replace(self, formula, args, **kwargs):
        return f"( str.replace {args[0]} {args[1]} {args[2]} )"

    @write_annotations_dag
    def walk_str_substr(self, formula, args, **kwargs):
        return f"( str.substr {args[0]} {args[1]} {args[2]})"

    @write_annotations_dag
    def walk_str_prefixof(self, formula, args, **kwargs):
        return f"( str.prefixof {args[0]} {args[1]} )"

    @write_annotations_dag
    def walk_str_suffixof(self, formula, args, **kwargs):
        return f"( str.suffixof {args[0]} {args[1]} )"

    @write_annotations_dag
    def walk_str_to_int(self, formula, args, **kwargs):
        return f"( str.to.int {args[0]} )"

    @write_annotations_dag
    def walk_int_to_str(self, formula, args, **kwargs):
        return f"( int.to.str {args[0]} )"

    @write_annotations_dag
    def walk_array_value(self, formula, args, **kwargs):
        sym = self._new_symbol()
        self.openings += 1
        self.write(f"(let (({sym} ")

        for _ in range((len(args) - 1) // 2):
            self.write("(store ")

        self.write(f"((as const {self.env.stc.get_type(formula).as_smtlib(False)}) ")
        self.write(args[0])
        self.write(")")

        for i, k in enumerate(args[1::2]):
            self.write(" ")
            self.write(k)
            self.write(" ")
            self.write(args[2 * i + 2])
            self.write(")")
        self.write("))")
        return sym


def to_smtlib(formula: FNode, daggify: bool = True, env=None) -> str:
    """Returns a Smt-Lib string representation of the formula.

    The daggify parameter can be used to switch from a linear-size
    representation that uses 'let' operators to represent the
    formula as a dag or a simpler (but possibly exponential)
    representation that expands the formula as a tree.

    See :py:class:`SmtPrinter`
    """
    buf = StringIO()
    p: SmtDagPrinter | SmtPrinter
    if daggify:
        p = SmtDagPrinter(buf, env=env)
    else:
        p = SmtPrinter(buf, env=env)
    p.printer(formula)
    res = buf.getvalue()
    buf.close()
    return res

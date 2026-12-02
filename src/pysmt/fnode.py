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
"""FNode are the building blocks of formulae."""

from __future__ import annotations

from fractions import Fraction
from typing import TYPE_CHECKING, Any, NamedTuple, Union, cast

import pysmt
import pysmt.smtlib
import pysmt.typing as types
from pysmt.constants import Numeral, is_python_integer
from pysmt.decorators import assert_infix_enabled, deprecated
from pysmt.exceptions import PysmtModeError, PysmtValueError, UnsupportedOperatorError
from pysmt.operators import (
    ALGEBRAIC_CONSTANT,
    AND,
    ARRAY_OPERATORS,
    ARRAY_SELECT,
    ARRAY_STORE,
    ARRAY_VALUE,
    BOOL_CONSTANT,
    BOOL_OPERATORS,
    BV_ADD,
    BV_AND,
    BV_ASHR,
    BV_COMP,
    BV_CONCAT,
    BV_CONSTANT,
    BV_EXTRACT,
    BV_LSHL,
    BV_LSHR,
    BV_MUL,
    BV_NEG,
    BV_NOT,
    BV_OPERATORS,
    BV_OR,
    BV_ROL,
    BV_ROR,
    BV_SDIV,
    BV_SEXT,
    BV_SLE,
    BV_SLT,
    BV_SREM,
    BV_SUB,
    BV_UDIV,
    BV_ULE,
    BV_ULT,
    BV_UREM,
    BV_XOR,
    BV_ZEXT,
    CONSTANTS,
    DIV,
    EQUALS,
    EXISTS,
    FORALL,
    FUNCTION,
    IFF,
    IMPLIES,
    INT_CONSTANT,
    IRA_OPERATORS,
    ITE,
    LE,
    LT,
    MINUS,
    NOT,
    OR,
    PLUS,
    REAL_CONSTANT,
    RELATIONS,
    STR_CONSTANT,
    STR_OPERATORS,
    SYMBOL,
    THEORY_OPERATORS,
    TIMES,
    TOINT,
    TOREAL,
)
from pysmt.typing import BOOL, INT, REAL, STRING, BVType, PySMTType
from pysmt.utils import twos_complement

if TYPE_CHECKING:
    from collections.abc import Callable

    from pysmt.constants import ConstantValue
    from pysmt.environment import Environment
    from pysmt.formula import FormulaManager
    from pysmt.substituter import FunctionInterpretation


class FNodeContent(NamedTuple):
    node_type: int
    args: tuple[FNode, ...]
    payload: Any


# Infix operators convert Python constants to constants of the other operand's sort
_InfixOperand = Union["FNode", int, float, Fraction]


class FNode:
    r"""FNode represent the basic structure for representing a formula.

    FNodes are built using the FormulaManager, and should not be
    explicitly instantiated, since the FormulaManager takes care of
    memoization, thus guaranteeing that equivalent are represented by
    the same object.

    An FNode is a wrapper to the structure FNodeContent. FNodeContent
    defines the type of the node (see operators.py), its arguments
    (e.g., for the formula A /\ B, args=(A,B)) and its payload,
    content of the node that is not an FNode (e.g., for an integer
    constant, the payload might be the python value 1).

    The node_id is an integer uniquely identifying the node within the
    FormulaManager it belongs.
    """

    __slots__ = ["_content", "_node_id"]

    def __init__(self, content: FNodeContent, node_id: int):
        self._content = content
        self._node_id = node_id

    # __eq__ is left as default while __hash__ uses the node id. This
    # is because we always have shared FNodes, hence in a single
    # environment two nodes have always different ids, but in
    # different environments they can have the same id. This is not an
    # issue since, by default, equality coincides with identity.
    def __hash__(self) -> int:
        return self._node_id

    def node_id(self) -> int:
        return self._node_id

    def node_type(self) -> int:
        return self._content.node_type

    def args(self) -> tuple[FNode, ...]:
        """Returns the subformulae."""
        return self._content.args

    def arg(self, idx: int) -> FNode:
        """Return the given subformula at the given position."""
        return self._content.args[idx]

    def get_free_variables(self) -> frozenset[FNode]:
        """Return the set of Symbols that are free in the formula."""
        return _env().fvo.get_free_variables(self)

    def get_atoms(self) -> frozenset[FNode]:
        """Return the set of atoms appearing in the formula."""
        return _env().ao.get_atoms(self)

    def simplify(self) -> FNode:
        """Return a simplified version of the formula."""
        return _env().simplifier.simplify(self)

    def substitute(
        self,
        subs: dict[FNode, FNode] | None = None,
        interpretations: dict[FNode, FunctionInterpretation] | None = None,
    ) -> FNode:
        """Return a formula in which subformula have been substituted.

        subs is a dictionary mapping terms to be substituted with their
        substitution.
        interpretations is a dictionary mapping function symbols to an FunctionInterpretation objects describing the semantics of the function.
        """
        return _env().substituter.substitute(
            self, subs=subs, interpretations=interpretations
        )

    def size(self, measure: int | None = None) -> int:
        """Return the size of the formula according to the given metric.

        See :py:class:`SizeOracle`
        """
        return _env().sizeo.get_size(self, measure)

    def get_type(self) -> PySMTType:
        """Return the type of the formula by calling the Type-Checker.

        See :py:class:`SimpleTypeChecker`
        """
        return _env().stc.get_type(self)

    def is_constant(
        self,
        _type: PySMTType | None = None,
        value: bool | int | Fraction | str | None = None,
    ) -> bool:
        """Test whether the formula is a constant.

        Optionally, check that the constant is of the given type and value.
        """
        if self.node_type() not in CONSTANTS:
            if self.node_type() == ARRAY_VALUE:
                # An array value can be a constant if all its children
                # are constants
                for c in self.args():
                    if not c.is_constant():
                        return False
                if _type is not None or value is not None:
                    raise PysmtValueError(
                        "constant type and value checking "
                        "is not available for array values"
                    )
                return True
            return False
        if _type is not None:
            if _type.is_int_type() and self.node_type() != INT_CONSTANT:
                return False
            if _type.is_real_type() and self.node_type() != REAL_CONSTANT:
                return False
            if _type.is_bool_type() and self.node_type() != BOOL_CONSTANT:
                return False
            if _type.is_string_type() and self.node_type() != STR_CONSTANT:
                return False
            if _type.is_bv_type():
                if self.node_type() != BV_CONSTANT:
                    return False
                if self._content.payload[1] != cast("types._BVType", _type).width:
                    return False

        return value is None or value == self.constant_value()

    def is_bool_constant(self, value: bool | None = None) -> bool:
        """Test whether the formula is a Boolean constant.

        Optionally, check that the constant has the given value.
        """
        return self.is_constant(BOOL, value)

    def is_real_constant(self, value: int | Fraction | None = None) -> bool:
        """Test whether the formula is a Real constant.

        Optionally, check that the constant has the given value.
        """
        return self.is_constant(REAL, value)

    def is_int_constant(self, value: int | None = None) -> bool:
        """Test whether the formula is an Integer constant.

        Optionally, check that the constant has the given value.
        """
        return self.is_constant(INT, value)

    def is_bv_constant(
        self, value: int | None = None, width: int | None = None
    ) -> bool:
        """Test whether the formula is a BitVector constant.

        Optionally, check that the constant has the given value.
        """
        if value is None and width is None:
            return self.node_type() == BV_CONSTANT

        type_ = None if width is None else BVType(width=width)
        return self.is_constant(_type=type_, value=value)

    def is_string_constant(self, value: str | None = None) -> bool:
        """Test whether the formula is a String constant.

        Optionally, check that the constant has the given value.
        """
        return self.is_constant(STRING, value)

    def is_algebraic_constant(self) -> bool:
        """Test whether the formula is an Algebraic Constant"""
        return self.node_type() == ALGEBRAIC_CONSTANT

    def is_symbol(self, type_: PySMTType | None = None) -> bool:
        """Test whether the formula is a Symbol.

        Optionally, check that the symbol has the given type.
        """
        if type_:
            return self.node_type() == SYMBOL and self.symbol_type() == type_
        return self.node_type() == SYMBOL

    def is_literal(self) -> bool:
        """Test whether the formula is a literal.

        A literal is a positive or negative Boolean symbol.
        """
        if self.is_symbol(BOOL):
            return True
        return self.is_not() and self.arg(0).is_symbol(BOOL)

    def is_true(self) -> bool:
        """Test whether the formula is the True Boolean constant."""
        return self.is_bool_constant(True)

    def is_false(self) -> bool:
        """Test whether the formula is the False Boolean constant."""
        return self.is_bool_constant(False)

    def is_one(self) -> bool:
        return self.is_real_constant(1) or self.is_int_constant(1)

    def is_zero(self) -> bool:
        return self.is_real_constant(0) or self.is_int_constant(0)

    def is_toreal(self) -> bool:
        """Test whether the node is the ToReal operator."""
        return self.node_type() == TOREAL

    def is_toint(self) -> bool:
        """Test whether the node is the ToInt operator."""
        return self.node_type() == TOINT

    def is_forall(self) -> bool:
        """Test whether the node is the ForAll operator."""
        return self.node_type() == FORALL

    def is_exists(self) -> bool:
        """Test whether the node is the Exists operator."""
        return self.node_type() == EXISTS

    def is_quantifier(self) -> bool:
        """Test whether the node is a Quantifier."""
        return self.is_exists() or self.is_forall()

    def is_and(self) -> bool:
        """Test whether the node is the And operator."""
        return self.node_type() == AND

    def is_or(self) -> bool:
        """Test whether the node is the Or operator."""
        return self.node_type() == OR

    def is_not(self) -> bool:
        """Test whether the node is the Not operator."""
        return self.node_type() == NOT

    def is_plus(self) -> bool:
        """Test whether the node is the Plus operator."""
        return self.node_type() == PLUS

    def is_minus(self) -> bool:
        """Test whether the node is the Minus operator."""
        return self.node_type() == MINUS

    def is_times(self) -> bool:
        """Test whether the node is the Times operator."""
        return self.node_type() == TIMES

    def is_div(self) -> bool:
        """Test whether the node is the Division operator."""
        return self.node_type() == DIV

    def is_implies(self) -> bool:
        """Test whether the node is the Implies operator."""
        return self.node_type() == IMPLIES

    def is_iff(self) -> bool:
        """Test whether the node is the Iff operator."""
        return self.node_type() == IFF

    def is_ite(self) -> bool:
        """Test whether the node is the Ite operator."""
        return self.node_type() == ITE

    def is_equals(self) -> bool:
        """Test whether the node is the Equals operator."""
        return self.node_type() == EQUALS

    def is_le(self) -> bool:
        """Test whether the node is the LE (less than equal) relation."""
        return self.node_type() == LE

    def is_lt(self) -> bool:
        """Test whether the node is the LT (less than) relation."""
        return self.node_type() == LT

    def is_bool_op(self) -> bool:
        """Test whether the node is a Boolean operator."""
        return self.node_type() in BOOL_OPERATORS

    def is_theory_relation(self) -> bool:
        """Test whether the node is a theory relation."""
        return self.node_type() in RELATIONS

    def is_theory_op(self) -> bool:
        """Test whether the node is a theory operator."""
        return self.node_type() in THEORY_OPERATORS

    def is_ira_op(self) -> bool:
        """Test whether the node is an Int or Real Arithmetic operator."""
        return self.node_type() in IRA_OPERATORS

    @deprecated("is_isa_op")
    def is_lira_op(self) -> bool:
        """Test whether the node is a IRA operator."""
        return self.node_type() in IRA_OPERATORS

    def is_bv_op(self) -> bool:
        """Test whether the node is a BitVector operator."""
        return self.node_type() in BV_OPERATORS

    def is_array_op(self) -> bool:
        """Test whether the node is an array operator."""
        return self.node_type() in ARRAY_OPERATORS

    def is_bv_not(self) -> bool:
        """Test whether the node is the BVNot operator."""
        return self.node_type() == BV_NOT

    def is_bv_and(self) -> bool:
        """Test whether the node is the BVAnd operator."""
        return self.node_type() == BV_AND

    def is_bv_or(self) -> bool:
        """Test whether the node is the BVOr operator."""
        return self.node_type() == BV_OR

    def is_bv_xor(self) -> bool:
        """Test whether the node is the BVXor operator."""
        return self.node_type() == BV_XOR

    def is_bv_concat(self) -> bool:
        """Test whether the node is the BVConcat operator."""
        return self.node_type() == BV_CONCAT

    def is_bv_extract(self) -> bool:
        """Test whether the node is the BVConcat operator."""
        return self.node_type() == BV_EXTRACT

    def is_bv_ult(self) -> bool:
        """Test whether the node is the BVULT (unsigned less than) relation."""
        return self.node_type() == BV_ULT

    def is_bv_ule(self) -> bool:
        """Test whether the node is the BVULE (unsigned less than) relation."""
        return self.node_type() == BV_ULE

    def is_bv_neg(self) -> bool:
        """Test whether the node is the BVNeg operator."""
        return self.node_type() == BV_NEG

    def is_bv_add(self) -> bool:
        """Test whether the node is the BVAdd operator."""
        return self.node_type() == BV_ADD

    def is_bv_mul(self) -> bool:
        """Test whether the node is the BVMul operator."""
        return self.node_type() == BV_MUL

    def is_bv_udiv(self) -> bool:
        """Test whether the node is the BVUDiv operator."""
        return self.node_type() == BV_UDIV

    def is_bv_urem(self) -> bool:
        """Test whether the node is the BVURem operator."""
        return self.node_type() == BV_UREM

    def is_bv_lshl(self) -> bool:
        """Test whether the node is the BVLShl (logical shift left) operator."""
        return self.node_type() == BV_LSHL

    def is_bv_lshr(self) -> bool:
        """Test whether the node is the BVLShr (logical shift right) operator."""
        return self.node_type() == BV_LSHR

    def is_bv_rol(self) -> bool:
        """Test whether the node is the BVRol (rotate left) operator."""
        return self.node_type() == BV_ROL

    def is_bv_ror(self) -> bool:
        """Test whether the node is the BVRor (rotate right) operator."""
        return self.node_type() == BV_ROR

    def is_bv_zext(self) -> bool:
        """Test whether the node is the BVZext (zero extension) operator."""
        return self.node_type() == BV_ZEXT

    def is_bv_sext(self) -> bool:
        """Test whether the node is the BVSext (signed extension) operator."""
        return self.node_type() == BV_SEXT

    def is_bv_sub(self) -> bool:
        """Test whether the node is the BVSub (subtraction) operator."""
        return self.node_type() == BV_SUB

    def is_bv_slt(self) -> bool:
        """Test whether the node is the BVSLT (signed less-than) operator."""
        return self.node_type() == BV_SLT

    def is_bv_sle(self) -> bool:
        """Test whether the node is the BVSLE (signed less-than-or-equal-to) operator."""
        return self.node_type() == BV_SLE

    def is_bv_comp(self) -> bool:
        """Test whether the node is the BVComp (comparison) operator."""
        return self.node_type() == BV_COMP

    def is_bv_sdiv(self) -> bool:
        """Test whether the node is the BVSDiv (signed division) operator."""
        return self.node_type() == BV_SDIV

    def is_bv_srem(self) -> bool:
        """Test whether the node is the BVSRem (signed reminder) operator."""
        return self.node_type() == BV_SREM

    def is_bv_ashr(self) -> bool:
        """Test whether the node is the BVAshr (arithmetic shift right) operator."""
        return self.node_type() == BV_ASHR

    def is_select(self) -> bool:
        """Test whether the node is the SELECT (array select) operator."""
        return self.node_type() == ARRAY_SELECT

    def is_store(self) -> bool:
        """Test whether the node is the STORE (array store) operator."""
        return self.node_type() == ARRAY_STORE

    def is_array_value(self) -> bool:
        """Test whether the node is an array value operator."""
        return self.node_type() == ARRAY_VALUE

    def bv_width(self) -> int:
        """Return the BV width of the formula."""
        if self.is_bv_constant():
            return cast("int", self._content.payload[1])
        elif self.is_symbol():
            assert self.symbol_type().is_bv_type()
            return cast("types._BVType", self.symbol_type()).width
        elif self.is_function_application():
            # Return width defined in the declaration
            return cast(
                "types._BVType",
                cast(
                    "types._FunctionType", self.function_name().symbol_type()
                ).return_type,
            ).width
        elif self.is_ite():
            # Recursively call bv_width on the left child
            # (The right child has the same width if the node is well-formed)
            width_l = self.arg(1).bv_width()
            return width_l
        elif self.is_select():
            # This must be a select over an array with BV value type
            ty = self.arg(0).get_type()
            return cast("types._BVType", cast("types._ArrayType", ty).elem_type).width
        else:
            # BV Operator
            assert self.is_bv_op(), f"Unsupported method bv_width on {self}"
            return cast("int", self._content.payload[0])

    def bv_extract_start(self) -> int:
        """Return the starting index for BVExtract."""
        assert self.is_bv_extract()
        return cast("int", self._content.payload[1])

    def bv_extract_end(self) -> int:
        """Return the ending index for BVExtract."""
        assert self.is_bv_extract()
        return cast("int", self._content.payload[2])

    def bv_rotation_step(self) -> int:
        """Return the rotation step for BVRor and BVRol."""
        assert self.is_bv_ror() or self.is_bv_rol()
        return cast("int", self._content.payload[1])

    def bv_extend_step(self) -> int:
        """Return the extension step for BVZext and BVSext."""
        assert self.is_bv_zext() or self.is_bv_sext()
        return cast("int", self._content.payload[1])

    def __str__(self) -> str:
        return self.serialize(threshold=5)

    def __repr__(self) -> str:
        return str(self)

    def serialize(self, threshold: int | None = None) -> str:
        """Returns a human readable representation of the formula.

        The threshold parameter can be used to limit the amount of the
        formula that will be printed.
        See :py:class:`HRSerializer`
        """
        return _env().serializer.serialize(self, threshold=threshold)

    def to_smtlib(self, daggify: bool = True) -> str:
        """Returns a Smt-Lib string representation of the formula.

        The daggify parameter can be used to switch from a linear-size
        representation that uses 'let' operators to represent the
        formula as a dag or a simpler (but possibly exponential)
        representation that expands the formula as a tree.

        See :py:class:`SmtPrinter`
        """
        return pysmt.smtlib.printers.to_smtlib(self, daggify=daggify)

    def is_function_application(self) -> bool:
        """Test whether the node is a Function application."""
        return self.node_type() == FUNCTION

    def is_term(self) -> bool:
        """Test whether the node is a term.

        All nodes are terms, except for function definitions.
        """
        return not (self.is_symbol() and self.symbol_type().is_function_type())

    def is_str_op(self) -> bool:
        return self.node_type() in STR_OPERATORS

    def symbol_type(self) -> PySMTType:
        """Return the type of the Symbol."""
        assert self.is_symbol()
        return cast("PySMTType", self._content.payload[1])

    def symbol_name(self) -> str:
        """Return the name of the Symbol."""
        assert self.is_symbol()
        return cast("str", self._content.payload[0])

    def constant_value(self) -> ConstantValue:
        """Return the value of the Constant.

        The per-sort accessors (e.g. int_constant_value) have precise types.
        """
        assert self.is_constant(), f"{self!s} is not a constant"
        if self.node_type() == BV_CONSTANT:
            return cast("int", self._content.payload[0])
        return cast("ConstantValue", self._content.payload)

    def bool_constant_value(self) -> bool:
        """Return the value of the Boolean constant."""
        if self.node_type() != BOOL_CONSTANT:
            raise PysmtValueError(f"{self!s} is not a Boolean constant")
        return cast("bool", self.constant_value())

    def int_constant_value(self) -> int:
        """Return the value of the Integer constant (an mpz with gmpy2)."""
        if self.node_type() != INT_CONSTANT:
            raise PysmtValueError(f"{self!s} is not an Integer constant")
        return cast("int", self.constant_value())

    def real_constant_value(self) -> Fraction:
        """Return the value of the Real constant (an mpq with gmpy2)."""
        if self.node_type() != REAL_CONSTANT:
            raise PysmtValueError(f"{self!s} is not a Real constant")
        return cast("Fraction", self.constant_value())

    def string_constant_value(self) -> str:
        """Return the value of the String constant."""
        if self.node_type() != STR_CONSTANT:
            raise PysmtValueError(f"{self!s} is not a String constant")
        return cast("str", self.constant_value())

    def constant_type(self) -> PySMTType:
        """Return the type of the Constant."""
        if self.node_type() == INT_CONSTANT:
            return INT
        elif self.node_type() == REAL_CONSTANT:
            return REAL
        elif self.node_type() == BOOL_CONSTANT:
            return BOOL
        elif self.node_type() == STR_CONSTANT:
            return STRING
        else:
            assert self.node_type() == BV_CONSTANT, (
                f"Unsupported method constant_type '{self}'"
            )
            return BVType(width=self.bv_width())

    def bv2nat(self) -> int:
        """Return the unsigned value encoded by the BitVector."""
        return self.bv_unsigned_value()

    def bv_unsigned_value(self) -> int:
        """Return the unsigned value encoded by the BitVector."""
        if self.node_type() != BV_CONSTANT:
            raise PysmtValueError(f"{self!s} is not a BV constant")
        return cast("int", self.constant_value())

    def bv_signed_value(self) -> int:
        """Return the signed value encoded by the BitVector."""
        if self.node_type() != BV_CONSTANT:
            raise PysmtValueError(f"{self!s} is not a BV constant")
        return twos_complement(cast("int", self.constant_value()), self.bv_width())

    def bv_str(self, fmt: str = "b") -> str:
        """Return a string representation of the BitVector.

        fmt: 'b' : Binary
             'd' : Decimal
             'x' : Hexadecimal

        The representation is always unsigned
        """
        if fmt == "b":
            fstr = f"{{0:0{self.bv_width()}b}}"
        elif fmt == "d":
            fstr = "{}"
        elif fmt == "x":
            # Floor division keeps the padding of widths not divisible by 4 unchanged
            fstr = f"{{0:0{self.bv_width() // 4}x}}"
        else:
            raise PysmtValueError(f"Unknown option {fmt!s}")
        str_ = fstr.format(self.constant_value())
        return str_

    def bv_bin_str(self, reverse: bool = False) -> str:
        """Return the binary representation of the BitVector as string.

        The reverse option is provided to deal with MSB/LSB.
        """
        bitstr = self.bv_str(fmt="b")
        if reverse:
            bitstr = bitstr[::-1]
        return bitstr

    def array_value_index_type(self) -> PySMTType:
        assert self.is_array_value()
        return cast("PySMTType", self._content.payload)

    def array_value_get(self, index: FNode) -> FNode:
        """Returns the value of this Array Value at the given index. The
        index must be a constant of the correct type.

        This function is equivalent (but possibly faster) than the
        following code::

          m = self.array_value_assigned_values_map()
          try:
              return m[index]
          except KeyError:
              return self.array_value_default()
        """
        assert index.is_constant()
        args = self.args()
        start = 0
        end = (len(args) - 1) // 2
        while (end - start) > 0:
            pivot = (end + start) // 2
            i = args[2 * pivot + 1]
            if id(i) == id(index):
                return args[2 * pivot + 2]
            elif id(i) > id(index):
                end = pivot
            else:
                start = pivot + 1
        return self.array_value_default()

    def array_value_assigned_values_map(self) -> dict[FNode, FNode]:
        args = self.args()
        return dict(zip(args[1::2], args[2::2], strict=True))

    def array_value_default(self) -> FNode:
        return self.args()[0]

    def function_name(self) -> FNode:
        """Return the Function name."""
        assert self.is_function_application()
        return cast("FNode", self._content.payload)

    def quantifier_vars(self) -> tuple[FNode, ...]:
        """Return the list of quantified variables."""
        assert self.is_quantifier()
        return cast("tuple[FNode, ...]", self._content.payload)

    def algebraic_approx_value(self, precision: int = 10) -> Fraction:
        value = self.constant_value()
        assert isinstance(value, Numeral), f"{self!s} is not an algebraic constant"
        approx = value.approx(precision)
        return cast("Fraction", approx.as_fraction())

    # Infix Notation
    @assert_infix_enabled
    def _apply_infix(
        self,
        right: _InfixOperand,
        function: Callable[[FNode, FNode], FNode] | None,
        bv_function: Callable[[FNode, FNode], FNode] | None = None,
    ) -> FNode:
        # Default bv_function to function
        if bv_function is None:
            bv_function = function
        assert bv_function is not None
        right = self._infix_prepare_arg(right, self.get_type())
        if self.get_type().is_bv_type():
            return bv_function(self, right)
        # function is None for the BV-only operators (<<, >>, %) and fails on other sorts
        return cast("Callable[[FNode, FNode], FNode]", function)(self, right)

    @assert_infix_enabled
    def _infix_prepare_arg(self, arg: _InfixOperand, expected_type: PySMTType) -> FNode:
        mgr = _mgr()
        if isinstance(arg, FNode):
            return arg
        # The constructors below check the Python type of arg at runtime
        value: Any = arg

        # BVs
        if types.is_bv_type(expected_type):
            return mgr.BV(value, width=expected_type.width)
        # Boolean, Integer and Arithmetic
        elif expected_type.is_bool_type():
            return mgr.Bool(value)
        elif expected_type.is_int_type():
            return mgr.Int(value)
        elif expected_type.is_real_type():
            return mgr.Real(value)
        else:
            raise PysmtValueError(f"Unsupported value '{arg!s}' in infix operator")

    def Implies(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().Implies)

    def Iff(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().Iff)

    def Equals(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().Equals)

    def NotEquals(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().NotEquals)

    @assert_infix_enabled
    def Ite(self, then_: FNode, else_: FNode) -> FNode:
        if isinstance(then_, FNode) and isinstance(else_, FNode):
            return _mgr().Ite(self, then_, else_)
        else:
            raise PysmtModeError("Cannot infix ITE with implicit argument types.")

    def And(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().And)

    def Or(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().Or)

    # BV
    def BVAnd(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVAnd)

    def BVAdd(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVAdd)

    def BVAShr(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVAShr)

    def BVComp(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVComp)

    def BVConcat(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVConcat)

    def BVExtract(self, start: int, stop: int) -> FNode:
        return _mgr().BVExtract(self, start, stop)

    def BVLShl(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVLShl)

    def BVLShr(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVLShr)

    def BVMul(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVMul)

    def BVNand(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVNand)

    def BVNor(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVNor)

    def BVOr(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVOr)

    def BVRepeat(self, count: int) -> FNode:
        return _mgr().BVRepeat(self, count)

    def BVRol(self, steps: int) -> FNode:
        return _mgr().BVRol(self, steps)

    def BVRor(self, steps: int) -> FNode:
        return _mgr().BVRor(self, steps)

    def BVSDiv(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVSDiv)

    def BVSExt(self, increase: int) -> FNode:
        return _mgr().BVSExt(self, increase)

    def BVSGE(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVSGE)

    def BVSGT(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVSGT)

    def BVSLE(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVSLE)

    def BVSLT(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVSLT)

    def BVSub(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVSub)

    def BVSMod(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVSMod)

    def BVSRem(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVSRem)

    def BVUDiv(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVUDiv)

    def BVUGE(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVUGE)

    def BVUGT(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVUGT)

    def BVULE(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVULE)

    def BVULT(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVULT)

    def BVURem(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVURem)

    def BVXor(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVXor)

    def BVXnor(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().BVXnor)

    def BVZExt(self, increase: int) -> FNode:
        return _mgr().BVZExt(self, increase)

    # Arrays
    def Select(self, index: FNode) -> FNode:
        return _mgr().Select(self, index)

    def Store(self, index: FNode, value: FNode) -> FNode:
        return _mgr().Store(self, index, value)

    #
    # Infix operators
    #
    def __add__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().Plus, _mgr().BVAdd)

    def __radd__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().Plus, _mgr().BVAdd)

    def __sub__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().Minus, _mgr().BVSub)

    def __rsub__(self, left: _InfixOperand) -> FNode:
        # Swap operators to perform right-subtract
        # For BVs we might need to build the BV constant
        if self.get_type().is_bv_type():
            if is_python_integer(left):
                left = _mgr().BV(cast("int", left), width=self.bv_width())
            assert isinstance(left, FNode), "Wrong typing"
            return left._apply_infix(self, _mgr().BVSub)
        # (x - y) = (-y + x)
        minus_self = -self
        return minus_self._apply_infix(left, _mgr().Plus)

    def __mul__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().Times, _mgr().BVMul)

    def __rmul__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().Times, _mgr().BVMul)

    def __div__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().Div, _mgr().BVUDiv)

    def __truediv__(self, right: _InfixOperand) -> FNode:
        return self.__div__(right)

    def __gt__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().GT, _mgr().BVUGT)

    def __ge__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().GE, _mgr().BVUGE)

    def __lt__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().LT, _mgr().BVULT)

    def __le__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, _mgr().LE, _mgr().BVULE)

    def __and__(self, other: _InfixOperand) -> FNode:
        return self._apply_infix(other, _mgr().And, _mgr().BVAnd)

    def __rand__(self, other: _InfixOperand) -> FNode:
        return self._apply_infix(other, _mgr().And, _mgr().BVAnd)

    def __or__(self, other: _InfixOperand) -> FNode:
        return self._apply_infix(other, _mgr().Or, _mgr().BVOr)

    def __ror__(self, other: _InfixOperand) -> FNode:
        return self._apply_infix(other, _mgr().Or, _mgr().BVOr)

    def __xor__(self, other: _InfixOperand) -> FNode:
        return self._apply_infix(other, _mgr().Xor, _mgr().BVXor)

    def __rxor__(self, other: _InfixOperand) -> FNode:
        return self._apply_infix(other, _mgr().Xor, _mgr().BVXor)

    def __neg__(self) -> FNode:
        if self.get_type().is_bv_type():
            return _mgr().BVNeg(self)
        return self._apply_infix(-1, _mgr().Times)

    @assert_infix_enabled
    def __invert__(self) -> FNode:
        if self.get_type().is_bv_type():
            return _mgr().BVNot(self)
        return _mgr().Not(self)

    @assert_infix_enabled
    def __getitem__(self, idx: int | slice) -> FNode:
        if isinstance(idx, slice):
            end = idx.stop
            start = idx.start
            if start is None:
                start = 0
        else:
            # Single point [idx]
            end = idx
            start = idx
        if self.get_type().is_bv_type():
            return _mgr().BVExtract(self, start=start, end=end)
        raise UnsupportedOperatorError(
            f"Unsupported operation '__getitem__' on '{self!s}'."
        )

    def __lshift__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, None, bv_function=_mgr().BVLShl)

    def __rshift__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, None, bv_function=_mgr().BVLShr)

    def __mod__(self, right: _InfixOperand) -> FNode:
        return self._apply_infix(right, None, bv_function=_mgr().BVURem)

    @assert_infix_enabled
    def __call__(self, *args: _InfixOperand) -> FNode:
        ftype = self.symbol_type() if self.is_symbol() else None
        if ftype is not None and types.is_function_type(ftype):
            param_types = ftype.param_types
            if len(param_types) != len(args):
                raise PysmtValueError(
                    "Wrong number of parameters passed in infix 'call' operator"
                )
            fargs = tuple(
                self._infix_prepare_arg(x, t)
                for x, t in zip(args, param_types, strict=True)
            )
            return _mgr().Function(self, fargs)
        else:
            raise PysmtValueError(
                "Call operator can be applied to symbol types having function type only"
            )


# EOC FNode


def _env() -> Environment:
    """Aux function to obtain the environment."""
    return pysmt.environment.get_env()


def _mgr() -> FormulaManager:
    """Aux function to obtain the formula manager."""
    return pysmt.environment.get_env().formula_manager

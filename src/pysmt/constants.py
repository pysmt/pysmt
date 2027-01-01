#!/usr/bin/env python

# Copyright 2014 Andrea Micheli and Marco Gario
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

from __future__ import annotations

import os
from fractions import Fraction as pyFraction
from typing import Any, TypeAlias, cast

from pysmt.exceptions import PysmtImportError

# The environment variable can be used to force the configuration
# of the Fraction class.
#
# If it is not set, the default behavior is to use GMPY2 if they are
# installed.
#
# If set to True, GMPY2 are required and and exception will be thrown
# if they are not available
#
# If set to True, Python's Fraction module will be used instead.
#

ENV_USE_GMPY: bool | None = None
env_use_gmpy_val = os.environ.get("PYSMT_GMPY")
if env_use_gmpy_val is not None:
    ENV_USE_GMPY = env_use_gmpy_val.lower() in ["true", "1"]

HAS_GMPY = False
try:
    from gmpy2 import mpq, mpz

    HAS_GMPY = True
except ImportError as ex:
    if ENV_USE_GMPY is True:
        raise PysmtImportError(str(ex)) from ex

if ENV_USE_GMPY is False:
    # Explicitely disable GMPY
    USE_GMPY = False
elif ENV_USE_GMPY is True:
    # Explicitely enable GMPY
    USE_GMPY = True
else:
    # Enable GMPY if they are available
    USE_GMPY = HAS_GMPY

if HAS_GMPY:
    mpq_type: type[Any] | None = type(mpq(1, 2))
    mpz_type: type[Any] | None = type(mpz(1))
else:
    mpq_type = None
    mpz_type = None

#
# Fractions using GMPY2
#

if USE_GMPY:
    Fraction = mpq
else:
    Fraction = pyFraction

FractionClass = type(Fraction(1, 2))


def is_pysmt_fraction(var: Any) -> bool:
    """Tests whether var is a Fraction.

    This takes into account the class being used to represent the Fraction.
    """
    return type(var) is FractionClass


#
# Integers using GMPY2
#
if USE_GMPY:
    Integer = mpz
else:
    Integer = int
IntegerClass = type(Integer(1))


def is_pysmt_integer(var: Any) -> bool:
    """Tests whether var is an Integer.

    This takes into account the class being used to represent the Integer.
    """
    return type(var) is IntegerClass


def is_python_integer(var: Any) -> bool:
    """Checks whether var is Python Integer.

    This accounts for: long, int and mpz (if available).
    """
    return type(var) is mpz_type or type(var) is int


def is_python_rational(var: Any) -> bool:
    """Tests whether var is a Rational.

    This accounts for: long, int, float, Fraction, mpz, mpq (if available).
    """
    return (
        type(var) is mpz_type
        or type(var) is mpq_type
        or type(var) is pyFraction
        or type(var) is int
        or type(var) is float
    )


def rational_power(base: Any, exponent: Any) -> Any | None:
    """Return base ** exponent, or None if it is not defined or not rational.

    Python computes some of these powers with floats: 3 ** -1 and
    Fraction(64) ** Fraction(1, 3) are only approximations.
    """
    base, exponent = Fraction(base), Fraction(exponent)
    num, den = int(exponent.numerator), int(exponent.denominator)
    if base == 0 and num < 0:
        return None
    if den != 1:
        if base < 0:
            return None
        root_num = _integer_root(int(base.numerator), den)
        root_den = _integer_root(int(base.denominator), den)
        if root_num is None or root_den is None:
            return None
        base = Fraction(root_num, root_den)
    return base**num


def _integer_root(value: int, n: int) -> int | None:
    """Return the n-th root of value >= 0, or None if it is not an integer."""
    if value < 2:
        return value
    if n >= value.bit_length():
        # The root is between 1 and 2
        return None
    low, high = 2, 1 << (value.bit_length() // n + 1)
    while low < high:
        mid = (low + high) // 2
        if mid**n < value:
            low = mid + 1
        else:
            high = mid
    return low if low**n == value else None


def is_python_boolean(var: Any) -> bool:
    """Tests whether var is a Boolean."""
    return var is True or var is False


def pysmt_integer_from_integer(value: int | pyFraction) -> int:
    """Return a pysmt Integer for the given value."""
    if type(value) is IntegerClass:
        # Nothing to do
        return cast("int", value)
    return Integer(value)


def to_python_integer(value: int) -> int:
    """Return the python integer value."""
    return int(value)


if USE_GMPY:

    def pysmt_fraction_from_rational(
        value: float | int | str | pyFraction,
    ) -> pyFraction:
        """Return a pysmt Fraction for the rational value."""
        if type(value) is FractionClass:
            # Nothing to do
            return cast("pyFraction", value)
        return cast("pyFraction", FractionClass(value))
else:

    def pysmt_fraction_from_rational(
        value: float | int | str | pyFraction,
    ) -> pyFraction:
        """Return a pysmt Fraction for the rational value."""
        if type(value) is FractionClass:
            # Nothing to do
            return cast("pyFraction", value)
        # Python's Fraction is a bit picky, need to
        # construct the object in different ways
        if type(value) is mpq_type:
            val = cast("Any", value)
            n = Integer(val.numerator())
            d = Integer(val.denominator())
            return cast("pyFraction", Fraction(n, d))
        elif type(value) is mpz_type:
            return cast("pyFraction", Fraction(Integer(value)))
        else:
            return cast("pyFraction", Fraction(value))

#
# Algebraic Numbers Using Z3
#

USE_Z3 = False
try:
    import z3.z3num

    USE_Z3 = True
except ImportError:
    pass

# The z3 bindings are not type-checked (see pyproject.toml), hence Any
_NumeralBase: Any = z3.z3num.Numeral if USE_Z3 else object


class Numeral(_NumeralBase):
    """Represents a Number (Algebraic)"""

    if not USE_Z3:

        def __init__(self, obj: Any):
            raise NotImplementedError(
                "Z3 is not installed. "
                "We currently do not support stand-alone algebraic numbers."
            )

    def __hash__(self) -> int:
        return hash(self.sexpr())

    def __del__(self) -> None:
        # This might be a small memory leak, but it seems that Z3 does not
        # like subclassing z3.z3num.Numeral
        #
        # For some reason, it performs a double free, we need to investigate
        # if this is a pysmt issue or a z3 issue. For now, we accept the
        # minimal memory leak of the algebraic constants
        pass


# The values of constants: FNode.constant_value() and Solver.get_py_value().
# With gmpy2, integers are mpz and fractions are mpq (see Integer and Fraction).
ConstantValue: TypeAlias = bool | int | pyFraction | str | Numeral


#
# Strings
#
def is_python_string(str1: str) -> bool:
    return type(str1) is str

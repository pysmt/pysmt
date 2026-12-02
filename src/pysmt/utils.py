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

import itertools
import re
from collections.abc import Iterator, Sequence
from typing import TypeVar

import pysmt
from pysmt.exceptions import PysmtValueError


def all_assignments(
    bool_variables: Sequence[pysmt.fnode.FNode],  # type: ignore [name-defined]
    env: pysmt.environment.Environment,  # type: ignore [name-defined]
) -> Iterator[dict[pysmt.fnode.FNode, pysmt.fnode.FNode]]:  # type: ignore [name-defined]
    """Generates all possible assignments for a set of boolean variables."""
    mgr = env.formula_manager
    for set_ in powerset(bool_variables):
        yield {v: mgr.Bool(v in set_) for v in bool_variables}


T = TypeVar("T")


def powerset(elements: Sequence[T]) -> Iterator[tuple[T, ...]]:
    """Generates the powerset of the given elements set.

    E.g., powerset([1,2,3]) --> () (1,) (2,) (3,) (1,2) (1,3) (2,3) (1,2,3)
    """
    return itertools.chain.from_iterable(
        itertools.combinations(elements, r) for r in range(len(elements) + 1)
    )


#
# Bit Operations
#
def set_bit(v, index, x):  # TODO type of this?
    """Set the index:th bit of v to x, and return the new value."""
    mask = 1 << index
    if x:
        v |= mask
    else:
        v &= ~mask
    return v


def twos_complement(val: int, bits: int) -> int:
    """Retuns the 2-complemented value of val assuming bits word width"""
    if (val & (1 << (bits - 1))) != 0:  # if sign bit is set
        val = val - (2**bits)  # compute negative value
    return val


#
# Python Compatibility Functions
#


def interactive_char_iterator(handle):
    c = handle.read(1)
    while c:
        yield c
        c = handle.read(1)


#
# Symbol (un)quoting
#
_simple_symbol_prog = re.compile(
    r"^[~!@\$%\^&\*_\-+=<>\.\?\/A-Za-z][~!@\$%\^&\*_\-+=<>\.\?\/A-Za-z0-9]*$"
)
_keywords = {"Int", "Real", "Bool"}


# SMT-LIB 2.6 quoted-symbol content: whitespace and printable chars except | and \
_quoted_symbol_prog = re.compile(r"[\t\n\r\x20-\x5b\x5d-\x7b\x7d-\x7e\x80-\U0010ffff]*")


def is_simple_symbol(name: str) -> bool:
    # fullmatch, since $ also matches before a trailing newline
    return name not in _keywords and _simple_symbol_prog.fullmatch(name) is not None


def is_smtlib_symbol(name: str) -> bool:
    """True if name can be written as an SMT-LIB 2.6 symbol."""
    return _quoted_symbol_prog.fullmatch(name) is not None


def smtlib_quote(name: str) -> str:
    """Returns name as an SMT-LIB symbol, adding |...| only when needed.

    Raises PysmtValueError if name cannot be represented in SMT-LIB.
    """
    if is_simple_symbol(name):
        return name
    if not is_smtlib_symbol(name):
        raise PysmtValueError(
            f"Symbol name {name!r} cannot be represented in SMT-LIB: "
            "quoted symbols cannot contain '|', '\\' or non-printable characters"
        )
    return f"|{name}|"


# utility function to narrow a type from Optional[T] to [T] without having to assert it is not None
def assert_not_none(value: T | None) -> T:
    assert value is not None, f"Value: '{value!s}' must not be None"
    return value

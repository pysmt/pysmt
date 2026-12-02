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
"""This module defines the types of the formulae handled by pySMT.

In the current version these are:
 * Bool
 * Int
 * Real
 * BVType
 * FunctionType
 * ArrayType

Types are represented by singletons. Basic types (Bool, Int and Real)
are constructed here by default, while BVType and FunctionType relies
on a factory service. Each BitVector width is represented by a
different instance of BVType.

"""

from __future__ import annotations

from typing import (
    TYPE_CHECKING,
    Any,
    Literal,
    TypeGuard,
    overload,
)

import pysmt
from pysmt.exceptions import PysmtModeError, PysmtValueError
from pysmt.utils import assert_not_none, is_smtlib_symbol, smtlib_quote

if TYPE_CHECKING:
    # Type checkers only: typing_extensions is not a runtime dependency
    from collections.abc import Callable, Iterable, Sequence

    from typing_extensions import TypeIs  # noqa: TID251

    from pysmt.environment import Environment


class PySMTType:
    """Class for representing a type within pySMT.

    Instances of this class are used to represent sorts.
    The subclass FunctionType is used to represent function declarations.

    """

    def __init__(
        self,
        decl: _TypeDecl | None = None,
        basename: str | None = None,
        args: Sequence[PySMTType] | None = None,
    ):
        if decl:
            self.decl = decl
            self.basename: str | None = decl.name
            self.arity: int = decl.arity
            if (args and self.arity != len(args)) or (not args and self.arity != 0):
                assert args is not None
                raise PysmtValueError(
                    "Invalid number of arguments. "
                    f"Expected {self.arity}, got {len(args)}."
                )
            self.custom_type: bool = decl.custom_type
        else:
            self.basename = basename
            self.arity = len(args) if args else 0
            self.custom_type = False

        self.args = args
        if self.args:
            args_str = "{{{}}}".format(", ".join(str(a) for a in self.args))
        else:
            args_str = ""
        if self.basename is not None:
            self.name: str | None = self.basename + args_str
        else:
            self.name = None

    def is_bool_type(self) -> bool:
        return False

    def is_real_type(self) -> bool:
        return False

    def is_int_type(self) -> bool:
        return False

    def is_bv_type(self, width: int | None = None) -> bool:
        # pylint: disable=unused-argument
        return False

    def is_array_type(self) -> bool:
        return False

    def is_string_type(self) -> bool:
        return False

    def is_function_type(self) -> bool:
        return False

    def is_custom_type(self) -> bool:
        return self.custom_type

    def __hash__(self) -> int:
        return hash(self.name)

    def __eq__(self, other: object) -> bool:
        return (
            isinstance(other, PySMTType)
            and self.basename == other.basename
            and self.args == other.args
        )

    def __ne__(self, other: object) -> bool:
        return not self.__eq__(other)

    def __repr__(self) -> str:
        if self.name is None:
            return self.__class__.__name__
        return self.name

    def as_smtlib(self, funstyle: bool = True) -> str:
        name = assert_not_none(self.basename)
        if self.custom_type:
            name = smtlib_quote(name)
        if self.args:
            args = " ".join([arg.as_smtlib(funstyle=False) for arg in self.args])
            name = f"({name} {args})"
        if funstyle:
            return f"() {name}"
        else:
            return name

    def __str__(self) -> str:
        return assert_not_none(self.name)


# EOC PySMTType


# Basic Types Declarations
class _BoolType(PySMTType):
    def __init__(self) -> None:
        decl = _TypeDecl("Bool", 0)
        PySMTType.__init__(self, decl=decl, args=None)

    def is_bool_type(self) -> bool:
        return True


class _IntType(PySMTType):
    def __init__(self) -> None:
        decl = _TypeDecl("Int", 0)
        PySMTType.__init__(self, decl=decl, args=None)

    def is_int_type(self) -> bool:
        return True


class _RealType(PySMTType):
    def __init__(self) -> None:
        decl = _TypeDecl("Real", 0)
        PySMTType.__init__(self, decl=decl, args=None)

    def is_real_type(self) -> bool:
        return True


class _StringType(PySMTType):
    def __init__(self) -> None:
        decl = _TypeDecl("String", 0)
        PySMTType.__init__(self, decl=decl, args=None)

    def is_string_type(self) -> bool:
        return True


# End Basic Types Declarations


class _ArrayType(PySMTType):
    """Internal class used to represent an Array type.

    This class should not be instantiated directly, but the factory
    method ArrayType should be used instead.
    """

    def __init__(self, index_type: PySMTType, elem_type: PySMTType):
        decl = _TypeDecl("Array", 2)
        PySMTType.__init__(self, decl=decl, args=(index_type, elem_type))

    @property
    def elem_type(self) -> PySMTType:
        """Returns the element type.

        E.g.,  A: (Array Int Real)
        Returns RealType.
        """
        return assert_not_none(self.args)[1]

    @property
    def index_type(self) -> PySMTType:
        """Returns the index type.

        E.g.,  A: (Array Int Real)
        Returns IntType.
        """
        return assert_not_none(self.args)[0]

    def is_array_type(self) -> bool:
        return True


# EOC _ArrayType


class _BVType(PySMTType):
    """Internal class to represent a BitVector type.

    This class should not be instantiated directly, but the factory
    method BVType should be used instead.
    """

    def __init__(self, width: int = 32):
        decl = _TypeDecl(f"BV{{{width}}}", 0)
        PySMTType.__init__(self, decl=decl, args=None)
        self._width = width

    @property
    def width(self) -> int:
        return self._width

    def is_bv_type(self, width: int | None = None) -> bool:
        if width:
            return self.width == width
        return True

    def as_smtlib(self, funstyle: bool = True) -> str:
        if funstyle:
            return f"() (_ BitVec {self.width})"
        else:
            return f"(_ BitVec {self.width})"

    def __eq__(self, other: object) -> bool:
        return isinstance(other, _BVType) and self.width == other.width

    def __hash__(self) -> int:
        return hash(self.width)


# EOC _BVType


class _FunctionType(PySMTType):
    """Internal class used to represent a Function type.

    This class should not be instantiated directly, but the factory
    method FunctionType should be used instead.
    """

    def __init__(self, return_type: PySMTType, param_types: Sequence[PySMTType]):
        PySMTType.__init__(self)
        self._return_type = return_type
        self._param_types = tuple(param_types)
        self._hash = hash(return_type) + sum(hash(p) for p in param_types)
        # Note:

        # An underlying assumption of this module is that
        # PySMTType.args can be used as key to identify a given type
        # instance. This means that all subtypes are accessible
        # through args (similarly as how we do FNode.args).
        #
        # This means that
        #  - Hashing can use args as a key
        #  - Navigating the type tree (e.g., during normalization)
        #    only works on args.
        #
        # In order to make this possible, we need to combine the
        # return typ and param_types for FunctionType.
        self.args = (self._return_type, *self.param_types)
        self.arity = len(self.args)

    @property
    def param_types(self) -> tuple[PySMTType, ...]:
        """Returns the arguments of the Function Type.

        E.g.,  F: (Bool -> Bool) -> Real
        Returns [BoolType, BoolType].
        """
        return self._param_types

    @property
    def return_type(self) -> PySMTType:
        """Returns the return type of  the Function Type.

        E.g.,  F: (Bool -> Bool) -> Real
        Returns RealType.
        """
        return self._return_type

    def as_smtlib(self, funstyle: bool = True) -> str:
        args = [p.as_smtlib(False) for p in self.param_types]
        rtype = self.return_type.as_smtlib(False)

        if funstyle:
            res = "({}) {}".format(" ".join(args), rtype)
        else:
            res = " -> ".join([*args, rtype])
        return res

    def __str__(self) -> str:
        return " -> ".join([str(p) for p in self.param_types] + [str(self.return_type)])

    def is_function_type(self) -> bool:
        return True

    def __eq__(self, other: object) -> bool:
        if isinstance(other, _FunctionType):
            return (
                self.return_type == other.return_type
                and self.param_types == other.param_types
            )
        return False

    def __hash__(self) -> int:
        return self._hash


class _TypeDecl:
    """Create a new Type Declaration (sort).

    This is equivalent to the SMT-LIB command "declare-sort".
    NOTE: This object is **not** a Type, but a Type Declaration.
    """

    def __init__(self, name: str, arity: int):
        self.name = name
        self.arity: int = arity
        self.custom_type: bool = False

    def __call__(self, *args: PySMTType) -> PySMTType:
        from pysmt.environment import get_env

        env = get_env()
        # Note: This uses the global type manager
        if not env.enable_infix_notation:
            raise PysmtModeError(
                "Infix notation disabled. Use type_manager.get_type_instance instead."
            )
        return env.type_manager.get_type_instance(self, *args)

    def __str__(self) -> str:
        return f"{self.name}/{self.arity}"

    def set_custom_type_flag(self) -> None:
        assert not self.custom_type
        self.custom_type = True


# EOC _TypeDecl


def _check_sort_name(name: str) -> None:
    if not is_smtlib_symbol(name):
        raise PysmtValueError(
            f"Sort name {name!r} cannot be represented in SMT-LIB: "
            "sort names cannot contain '|', '\\' or non-printable characters"
        )


class PartialType:
    """PartialType allows to delay the definition of a Type.

    A partial type is equivalent to SMT-LIB "define-sort" command.
    """

    def __init__(self, name: str, definition: Callable[..., PySMTType]):
        _check_sort_name(name)
        self.name = name
        self.definition = definition

    def __str__(self) -> str:
        return f"PartialType({self.name})"

    def __call__(self, *args: PySMTType | _TypeDecl) -> PySMTType:
        return self.definition(*args)


#
# Singletons for the basic types
#
BOOL = _BoolType()
REAL = _RealType()
INT = _IntType()
STRING = _StringType()
PYSMT_TYPES = frozenset([BOOL, REAL, INT])

# Helper Constants
BV1, BV8, BV16, BV32, BV64, BV128 = [_BVType(i) for i in [1, 8, 16, 32, 64, 128]]
ARRAY_INT_INT = _ArrayType(INT, INT)


class TypeManager:
    def __init__(self, environment: Environment):
        self._bv_types: dict[int, _BVType] = {}
        self._function_types: dict[
            tuple[PySMTType, tuple[PySMTType, ...]], _FunctionType
        ] = {}
        self._array_types: dict[tuple[PySMTType, PySMTType], _ArrayType] = {}
        self._custom_types: dict[
            tuple[PySMTType | _TypeDecl, tuple[PySMTType, ...]], PySMTType
        ] = {}
        self._custom_types_decl: dict[str, _TypeDecl] = {}
        self._bool: _BoolType | None = None
        self._real: _RealType | None = None
        self._int: _IntType | None = None
        self._string: _StringType | None = None
        #
        self.load_global_types()
        self.environment = environment

    def load_global_types(self) -> None:
        """Register basic global types within the TypeManager."""
        for bvtype in (BV1, BV8, BV16, BV32, BV64, BV128):
            self._bv_types[bvtype.width] = bvtype
        self._array_types[(INT, INT)] = ARRAY_INT_INT
        self._bool = BOOL
        self._real = REAL
        self._int = INT
        self._string = STRING

    def BOOL(self) -> _BoolType:
        return assert_not_none(self._bool)

    def REAL(self) -> _RealType:
        return assert_not_none(self._real)

    def INT(self) -> _IntType:
        return assert_not_none(self._int)

    def STRING(self) -> _StringType:
        return assert_not_none(self._string)

    def BVType(self, width: int = 32) -> _BVType:
        """Returns the singleton associated to the BV type for the given width.

        This function takes care of building and registering the type
        whenever needed. To see the functions provided by the type look at
        _BVType.
        """
        try:
            ty = self._bv_types[width]
        except KeyError:
            ty = _BVType(width=width)
            self._bv_types[width] = ty
        return ty

    def FunctionType(
        self, return_type: PySMTType, param_types: Sequence[PySMTType]
    ) -> PySMTType:
        """Returns the singleton of the Function type with the given arguments.

        This function takes care of building and registering the type
        whenever needed. To see the functions provided by the type look at
        _FunctionType

        Note: If the list of parameters is empty, the function is
        equivalent to the return type.
        """
        param_types = tuple(param_types)
        key = (return_type, param_types)
        # 0-arity function types are equivalent to the return type
        if len(param_types) == 0:
            return return_type
        try:
            ty = self._function_types[key]
        except KeyError:
            assert_is_type(return_type, __name__)
            assert_are_types(param_types, __name__)
            ty = _FunctionType(return_type=return_type, param_types=param_types)
            self._function_types[key] = ty
        return ty

    def ArrayType(self, index_type: PySMTType, elem_type: PySMTType) -> _ArrayType:
        """Returns the singleton of the Array type with the given arguments.

        This function takes care of building and registering the type
        whenever needed. To see the functions provided by the type look at
        _ArrayType
        """
        key = (index_type, elem_type)
        try:
            ty = self._array_types[key]
        except KeyError:
            assert_are_types((index_type, elem_type), __name__)
            ty = _ArrayType(index_type, elem_type)
            self._array_types[key] = ty
        return ty

    # Sorts of arity 0 are instantiated, the others are returned as declarations
    @overload
    def Type(self, name: str, arity: Literal[0] = 0) -> PySMTType: ...

    @overload
    def Type(self, name: str, arity: int) -> _TypeDecl | PySMTType: ...

    def Type(self, name: str, arity: int = 0) -> _TypeDecl | PySMTType:
        """Creates a new Type Declaration (sort declaration).

        This is equivalent to the SMT-LIB command "declare-sort".  For
        sorts of arity 0, we return a PySMTType, all other sorts need to
        be instantiated.

        See class _Type.
        """

        try:
            td = self._custom_types_decl[name]
            if td.arity != arity:
                raise PysmtValueError(
                    f"Type {name} previously declared with arity  {td.arity}."
                )
        except KeyError:
            _check_sort_name(name)
            td = _TypeDecl(name, arity)
            td.set_custom_type_flag()
            self._custom_types_decl[name] = td

        if td.arity == 0:
            # Automatically instantiate 0-arity types
            return self.get_type_instance(td)
        return td

    def get_type_instance(
        self, type_decl: PySMTType | _TypeDecl, *args: PySMTType
    ) -> PySMTType:
        """Creates an instance of the TypeDecl with the given arguments."""
        assert_are_types(args, __name__)
        key = (type_decl, tuple(args)) if args is not None else type_decl
        try:
            ty = self._custom_types[key]
        except KeyError:
            assert isinstance(type_decl, _TypeDecl)
            ty = PySMTType(decl=type_decl, args=args)
            self._custom_types[key] = ty
        return ty

    def normalize(self, type_: PySMTType) -> PySMTType:
        """Recursively recreate the given type within the manager.

        This proceeds iteratively on the structure of the type tree.
        """
        stack = [type_]
        typemap = {}
        while stack:
            ty = stack.pop()
            if ty.arity == 0:
                if (
                    ty.is_bool_type()
                    or ty.is_int_type()
                    or ty.is_real_type()
                    or ty.is_string_type()
                ):
                    myty = ty
                elif is_bv_type(ty):
                    myty = self.BVType(ty.width)
                else:
                    myty = self.Type(assert_not_none(ty.basename), arity=0)
                typemap[ty] = myty
            else:
                missing = [
                    subtype
                    for subtype in assert_not_none(ty.args)
                    if subtype not in typemap
                ]
                if missing:
                    # At least one type still needs to be converted
                    stack.append(ty)
                    stack += missing
                else:
                    if is_array_type(ty):
                        index_type = typemap[ty.index_type]
                        elem_type = typemap[ty.elem_type]
                        myty = self.ArrayType(index_type, elem_type)
                    elif is_function_type(ty):
                        param_types: tuple[PySMTType, ...] = tuple(
                            typemap[a] for a in ty.param_types
                        )
                        return_type = typemap[ty.return_type]
                        myty = self.FunctionType(return_type, param_types)
                    else:
                        # Custom Type
                        typedecl = self.Type(
                            assert_not_none(type_.basename), type_.arity
                        )
                        new_args = tuple(
                            typemap[a] for a in assert_not_none(type_.args)
                        )
                        myty = self.get_type_instance(typedecl, *new_args)
                    typemap[ty] = myty
        return typemap[type_]


# EOC TypeManager


# Util
def assert_is_type(target: Any, func_name: str) -> None:
    if not isinstance(target, PySMTType):
        raise PysmtValueError(f"Invalid type '{target}' in {func_name}.")


def assert_are_types(targets: Iterable[Any], func_name: str) -> None:
    for target in targets:
        assert_is_type(target, func_name)


def BVType(width: int = 32) -> _BVType:
    """Returns the BV type for the given width."""
    mgr: TypeManager = pysmt.environment.get_env().type_manager
    return mgr.BVType(width=width)


def FunctionType(return_type: PySMTType, param_types: Sequence[PySMTType]) -> PySMTType:
    """Returns Function Type with the given arguments."""
    mgr: TypeManager = pysmt.environment.get_env().type_manager
    return mgr.FunctionType(return_type=return_type, param_types=param_types)


def ArrayType(index_type: PySMTType, elem_type: PySMTType) -> _ArrayType:
    """Returns the Array type with the given arguments."""
    mgr: TypeManager = pysmt.environment.get_env().type_manager
    return mgr.ArrayType(index_type=index_type, elem_type=elem_type)


@overload
def Type(name: str, arity: Literal[0] = 0) -> PySMTType: ...


@overload
def Type(name: str, arity: int) -> PySMTType | _TypeDecl: ...


def Type(name: str, arity: int = 0) -> PySMTType | _TypeDecl:
    """Returns the Type Declaration with the given name (sort declaration)."""
    mgr: TypeManager = pysmt.environment.get_env().type_manager
    return mgr.Type(name=name, arity=arity)


# Unlike the methods, these narrow the type, e.g. `t.width` after `is_bv_type(t)`
def is_bool_type(t: PySMTType) -> TypeIs[_BoolType]:
    """Returns True if t is the Bool type."""
    return t.is_bool_type()


def is_int_type(t: PySMTType) -> TypeIs[_IntType]:
    """Returns True if t is the Int type."""
    return t.is_int_type()


def is_real_type(t: PySMTType) -> TypeIs[_RealType]:
    """Returns True if t is the Real type."""
    return t.is_real_type()


def is_string_type(t: PySMTType) -> TypeIs[_StringType]:
    """Returns True if t is the String type."""
    return t.is_string_type()


@overload
def is_bv_type(t: PySMTType, width: None = None) -> TypeIs[_BVType]: ...


# A False result with a width does not rule out a BV type of another width
@overload
def is_bv_type(t: PySMTType, width: int) -> TypeGuard[_BVType]: ...


def is_bv_type(t: PySMTType, width: int | None = None) -> bool:
    """Returns True if t is a BV type (of the given width, if any)."""
    return t.is_bv_type(width)


def is_array_type(t: PySMTType) -> TypeIs[_ArrayType]:
    """Returns True if t is an Array type."""
    return t.is_array_type()


def is_function_type(t: PySMTType) -> TypeIs[_FunctionType]:
    """Returns True if t is a Function type."""
    return t.is_function_type()


# Custom types have no class of their own, so there is nothing to narrow to
def is_custom_type(t: PySMTType) -> bool:
    """Returns True if t is a custom type (declared with Type)."""
    return t.is_custom_type()

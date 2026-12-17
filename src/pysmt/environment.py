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
"""
The Environment is a key structure in pySMT. It contains multiple
singleton objects that are used throughout the system, such as the
FormulaManager, Simplifier, HRSerializer, SimpleTypeChecker.
"""

from __future__ import annotations

import os
from typing import TYPE_CHECKING, Any

import pysmt.formula
import pysmt.oracles
import pysmt.printers
import pysmt.simplifier
import pysmt.substituter
import pysmt.type_checker
import pysmt.typing
from pysmt.exceptions import PysmtValueError

if TYPE_CHECKING:
    from collections.abc import Callable
    from types import TracebackType

    from pysmt.factory import Factory
    from pysmt.formula import FormulaManager
    from pysmt.oracles import (
        AtomsOracle,
        FreeVarsOracle,
        QuantifierOracle,
        SizeOracle,
        TheoryOracle,
        TypesOracle,
    )
    from pysmt.printers import HRSerializer
    from pysmt.simplifier import Simplifier
    from pysmt.substituter import Substituter
    from pysmt.type_checker import SimpleTypeChecker
    from pysmt.typing import TypeManager


class Environment:
    """The Environment provides global singleton instances of various objects.

    FormulaManager and the TypeChecker are among the most commonly used ones.

    Subclasses of Environment should take care of adjusting the list
    of classes for the different services, by changing the class
    attributes.
    """

    TypeCheckerClass = pysmt.type_checker.SimpleTypeChecker
    FormulaManagerClass = pysmt.formula.FormulaManager
    TypeManagerClass = pysmt.typing.TypeManager
    SimplifierClass = pysmt.simplifier.Simplifier
    # SubstituterClass = pysmt.substituter.MSSubstituter
    SubstituterClass = pysmt.substituter.MGSubstituter
    HRSerializerClass = pysmt.printers.HRSerializer
    QuantifierOracleClass = pysmt.oracles.QuantifierOracle
    TheoryOracleClass = pysmt.oracles.TheoryOracle
    FreeVarsOracleClass = pysmt.oracles.FreeVarsOracle
    SizeOracleClass = pysmt.oracles.SizeOracle
    AtomsOracleClass = pysmt.oracles.AtomsOracle
    TypesOracleClass = pysmt.oracles.TypesOracle

    def __init__(self) -> None:
        self._stc = self.TypeCheckerClass(self)
        self._formula_manager = self.FormulaManagerClass(self)
        # NOTE: Both Simplifier and Substituter keep an internal copy
        # of the Formula Manager and need to be initialized afterwards
        self._simplifier = self.SimplifierClass(self)
        self._substituter = self.SubstituterClass(self)
        self._serializer = self.HRSerializerClass(self)
        self._qfo = self.QuantifierOracleClass(self)
        self._theoryo = self.TheoryOracleClass(self)
        self._fvo = self.FreeVarsOracleClass(self)
        self._sizeo = self.SizeOracleClass(self)
        self._ao = self.AtomsOracleClass(self)
        self._typeso = self.TypesOracleClass(self)
        self._type_manager = self.TypeManagerClass(self)

        self._factory: Factory | None = None
        # Configurations
        self.enable_infix_notation = False
        self.enable_div_by_0 = True

        # This option allows the construction of a symbol with empty
        # name (i.e. `Symbol("", INT)`). This feature is allowed by
        # SmtLib, but not all solvers support this and the machinery
        # needed to rename this one symbol is simply not worth the
        # effort given that such a name is simply bad
        # practice. However to validate pathological models we can
        # allow this on the pysmt side to use walkers
        # (e.g. substitution and simplification).
        self.allow_empty_var_names = False

        # Dynamic Walker Functions: handlers for custom node types,
        # keyed by (nodetype, walker_class). Kept local to this
        # environment so registrations never leak across environments.
        # See: add_dynamic_walker_function
        self.dwf: dict[tuple[int, type], Callable[..., Any]] = {}

    @property
    def formula_manager(self) -> FormulaManager:
        return self._formula_manager

    @property
    def type_manager(self) -> TypeManager:
        return self._type_manager

    @property
    def simplifier(self) -> Simplifier:
        return self._simplifier

    @property
    def serializer(self) -> HRSerializer:
        return self._serializer

    @property
    def substituter(self) -> Substituter:
        return self._substituter

    @property
    def stc(self) -> SimpleTypeChecker:
        """Get the Simple Type Checker"""
        return self._stc

    @property
    def qfo(self) -> QuantifierOracle:
        """Get the Quantifier Oracle"""
        return self._qfo

    @property
    def ao(self) -> AtomsOracle:
        """Get the Atoms Oracle"""
        return self._ao

    @property
    def theoryo(self) -> TheoryOracle:
        """Get the Theory Oracle"""
        return self._theoryo

    @property
    def typeso(self) -> TypesOracle:
        """Get the Types Oracle"""
        return self._typeso

    @property
    def fvo(self) -> FreeVarsOracle:
        """Get the FreeVars Oracle"""
        return self._fvo

    @property
    def sizeo(self) -> SizeOracle:
        """Get the Size Oracle"""
        return self._sizeo

    def add_dynamic_walker_function(
        self, nodetype: int, walker: type, function: Callable[..., Any]
    ) -> None:
        """Dynamically bind the given function to the walker for the nodetype.

        This function enables the extension of walkers for new
        nodetypes. When introducing a new nodetype, we link a new
        function to a given walker, so that the walker will be able to
        handle the new nodetype.

        See :py:meth:`pysmt.walkers.generic.Walker.super` for more
        information on how the handler is dispatched.
        """
        key = (nodetype, walker)
        assert key not in self.dwf, "Dynamic Walker Redefinition!"
        self.dwf[key] = function

    def get_dynamic_walker_function(
        self, nodetype: int, walker_class: type
    ) -> Callable[..., Any] | None:
        """Return the handler registered for (nodetype, walker_class), or None.

        Used by :py:meth:`pysmt.walkers.generic.Walker.super` to
        dispatch custom node types without mutating the walker class.
        """
        return self.dwf.get((nodetype, walker_class))

    @property
    def factory(self) -> Factory:
        import pysmt.factory

        if self._factory is None:
            self._factory = pysmt.factory.Factory(self)
        return self._factory

    def __enter__(self) -> Environment:
        """Entering a Context"""
        push_env(self)
        return self

    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc_val: BaseException | None,
        exc_tb: TracebackType | None,
    ) -> None:
        """Remove environment from global stack."""
        pop_env()


# EOC Environment


class NativeEnvironment(Environment):
    """An Environment whose FormulaManager builds solver-native nodes."""

    def __init__(self, solver: str = "msat"):
        if solver != "msat":
            raise PysmtValueError("Native nodes are only available for 'msat'")
        from pysmt.native.msat import MSatFormulaManager

        self.FormulaManagerClass = MSatFormulaManager
        Environment.__init__(self)


#### GLOBAL ENVIRONMENTS STACKS ####
ENVIRONMENTS_STACK: list[Environment] = []


def get_env() -> Environment:
    """Returns the Environment at the head of the stack."""
    return ENVIRONMENTS_STACK[-1]


def _new_env() -> Environment:
    """Creates the default Environment (a native one if PYSMT_NATIVE is set)."""
    native = os.environ.get("PYSMT_NATIVE")
    if native:
        return NativeEnvironment(native)
    return Environment()


def push_env(env: Environment | None = None) -> None:
    """Push a env in the stack. If env is None, a new Environment is created."""
    if env is None:
        env = _new_env()
    ENVIRONMENTS_STACK.append(env)


def pop_env() -> Environment:
    """Pop an env from the stack."""
    return ENVIRONMENTS_STACK.pop()


def reset_env() -> Environment:
    """Destroys and recreate the head environment."""
    pop_env()
    push_env()
    return get_env()


# Create the default environment
push_env()

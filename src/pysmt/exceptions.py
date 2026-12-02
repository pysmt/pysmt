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
"""This module contains all custom exceptions of pySMT."""

from __future__ import annotations

from typing import TYPE_CHECKING, cast

import pysmt.operators as op

if TYPE_CHECKING:
    from pysmt.fnode import FNode
    from pysmt.optimization.goal import Goal
    from pysmt.optimization.optimizer import Optimizer


class PysmtException(Exception):
    """Base class for all custom exceptions of pySMT"""


class UnknownSmtLibCommandError(PysmtException):
    """Raised when the parser finds an unknown command."""


class SolverReturnedUnknownResultError(PysmtException):
    """This exception is raised if a solver returns 'unknown' as a result"""


class UnknownSolverAnswerError(PysmtException):
    """Raised when the a solver returns an invalid response."""


class NoSolverAvailableError(PysmtException):
    """No solver is available for the selected Logic."""


class NonLinearError(PysmtException):
    """The provided expression is not linear."""


class UndefinedLogicError(PysmtException):
    """This exception is raised if an undefined Logic is attempted to be used."""


class InternalSolverError(PysmtException):
    """Generic exception to capture errors provided by a solver."""


class NoLogicAvailableError(PysmtException):
    """Generic exception to capture errors caused by missing support for logics."""


class SolverRedefinitionError(PysmtException):
    """Exception representing errors caused by multiple definition of solvers
    having the same name."""


class SolverNotConfiguredForUnsatCoresError(PysmtException):
    """
    Exception raised if a solver not configured for generating unsat
    cores is required to produce a core.
    """


class SolverStatusError(PysmtException):
    """
    Exception raised if a method requiring a specific solver status is
    incorrectly called in the wrong status.
    """


class ConvertExpressionError(PysmtException):
    """Exception raised if the converter cannot convert an expression."""

    def __init__(self, message: str | None = None, expression: FNode | None = None):
        PysmtException.__init__(self)
        self.message = message
        self.expression = expression

    def __str__(self) -> str:
        return str(self.message)


class UnsupportedOperatorError(PysmtException):
    """The expression contains an operator that is not supported.

    The argument node_type contains the unsupported operator id.
    """

    def __init__(
        self,
        message: str | None = None,
        node_type: int | None = None,
        expression: FNode | None = None,
    ):
        if message is None:
            # Without a message, the node type is required (KeyError otherwise)
            message = (
                f"Unsupported operator '{op.op_to_str(cast('int', node_type))}' "
                f"(node_type: {node_type})"
            )
        PysmtException.__init__(self)
        self.message = message
        self.expression = expression
        self.node_type = node_type

    def __str__(self) -> str:
        return self.message


class SolverAPINotFound(PysmtException):
    """The Python API of the selected solver cannot be found."""


class UndefinedSymbolError(PysmtException):
    """The given Symbol is not in the FormulaManager."""

    def __init__(self, name: str):
        PysmtException.__init__(self)
        self.name = name

    def __str__(self) -> str:
        return f"'{self.name}' is not defined!"


class PysmtModeError(PysmtException):
    """The current mode is not supported for this operation"""


class PysmtImportError(PysmtException, ImportError):
    pass


class PysmtValueError(PysmtException, ValueError):
    pass


class PysmtEmptySymbolNameError(PysmtValueError):
    """A symbol with the empty name was built, but they are not enabled."""

    def __init__(self) -> None:
        PysmtValueError.__init__(
            self,
            "The empty string is not a valid symbol name. SMT-LIB allows it "
            "(as `||`), but not every solver does, so pySMT requires it to be "
            "enabled explicitly by setting `env.allow_empty_var_names = True`.",
        )


class PysmtTypeError(PysmtException, TypeError):
    pass


class PysmtSyntaxError(PysmtException, SyntaxError):
    def __init__(self, message: str, pos_info: tuple[int, int] | None = None):
        super().__init__(message)
        self.pos_info = pos_info
        self.message = message

    def __str__(self) -> str:
        if self.pos_info:
            return f"Line {self.pos_info[0]}, Col {self.pos_info[1]}: {self.message}"
        else:
            return self.message


class PysmtIOError(PysmtException, IOError):
    pass


class PysmtInfinityError(PysmtException):
    """Infinite value in expressions."""


class PysmtInfinitesimalError(PysmtException):
    """Infinite value in expressions."""


class PysmtUnboundedOptimizationError(PysmtException):
    """Infinite optimal value in optimization."""


class GoalNotSupportedError(PysmtException):
    """
    Goal not supported by the solver.

    The possible modes are the optimization modes, in case a specific goal is
    not supported by a specific mode.
    The possible modes are:
    - basic
    - boxed
    - lexicographic
    - pareto
    """

    def __init__(self, solver: Optimizer, goal: Goal, mode: str | None = None):
        self._solver = solver
        self._goal = goal
        self._mode = mode

    @property
    def solver(self) -> Optimizer:
        return self._solver

    @property
    def goal(self) -> Goal:
        return self._goal

    @property
    def mode(self) -> str | None:
        return self._mode

    def __str__(self) -> str:
        mode_str = (f" in mode '{self.mode}'") if self.mode else ""
        return (
            f"Optimizer '{type(self.solver).__name__}' "
            f"does not support goal '{self.goal}'{mode_str}"
        )

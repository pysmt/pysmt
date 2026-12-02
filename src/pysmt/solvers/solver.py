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

from typing import (
    TYPE_CHECKING,
    Any,
    NoReturn,
    cast,
)

from pysmt.decorators import clear_pending_pop
from pysmt.exceptions import (
    PysmtTypeError,
    PysmtValueError,
    SolverNotConfiguredForUnsatCoresError,
    SolverReturnedUnknownResultError,
    SolverStatusError,
)
from pysmt.solvers.options import SolverOptions
from pysmt.typing import BOOL

if TYPE_CHECKING:
    from collections.abc import Callable, Iterable, Iterator
    from types import TracebackType

    from pysmt.constants import ConstantValue
    from pysmt.environment import Environment
    from pysmt.fnode import FNode
    from pysmt.formula import FormulaManager
    from pysmt.logics import Logic


# SolverOptions is re-exported: the solver modules import it from here
__all__ = [
    "Converter",
    "IncrementalTrackingSolver",
    "Model",
    "Solver",
    "SolverOptions",
    "UnsatCoreSolver",
]


class Solver:
    """Represents a generic SMT Solver."""

    # Define the supported logics for the Solver
    LOGICS: Iterable[Logic] = []

    # Class defining options for the Solver
    OptionsClass: type[SolverOptions] | None = None

    def __init__(self, environment: Environment, logic: Logic, **options: Any):
        if logic is None:
            raise PysmtValueError("Cannot provide 'None' as logic")

        self.environment = environment
        self.pending_pop: bool = False
        self.logic = logic
        assert self.OptionsClass is not None
        self.options: SolverOptions = self.OptionsClass(**options)
        self._destroyed = False
        self.converter: Converter

    def solve(self, assumptions: Iterable[FNode] | None = None) -> bool:
        """Returns the satisfiability value of the asserted formulas.

        Assumptions is a list of Boolean variables or negations of
        boolean variables. If assumptions is specified, the
        satisfiability result is computed assuming that all the
        specified literals are True.

        A call to solve([a1, ..., an]) is functionally equivalent to::

          push()
          add_assertion(And(a1, ..., an))
          res = solve()
          pop()
          return res

        but is in general more efficient.

        The two differ in how they report unsat cores: assumptions are
        reported individually by
        :py:func:`UnsatCoreSolver.get_unsat_core`, whereas the encoding
        above contributes the single conjunction ``And(a1, ..., an)``.
        Assumptions carry no name and therefore never appear in
        :py:func:`UnsatCoreSolver.get_named_unsat_core`.

        Other convenience methods (is_sat, is_unsat, is_valid) are
        wrappers around this function.

        :returns: Whether the assertion stack is satisfiable
                  w.r.t. the given assumptions (if given)
        :rtype: bool
        """
        raise NotImplementedError

    def get_model(self) -> Model:
        """Returns an instance of Model that survives the solver instance.

        Restrictions: Requires option generate_models to be set to
                      true (default) and can be called only after
                      :py:func:`solve` (or one of the derived methods)
                      returned sat or unknown, if no change to the
                      assertion set occurred.

        """
        raise NotImplementedError

    def is_sat(self, formula: FNode) -> bool:
        """Checks satisfiability of the formula w.r.t. the current state of
        the solver.

        Previous assertions are taken into account.

        :type formula: FNode
        :returns: Whether formula is satisfiable
        :rtype: bool
        """
        assert formula in self.environment.formula_manager, (
            "Formula does not belong to the current Formula Manager"
        )

        if not self.options.incremental:
            # If not incremental, we only need to assert and solve.
            self.add_assertion(formula)

            # We do not allow two calls to solve()
            def solve_error(*args: Any, **kwargs: Any) -> NoReturn:
                raise SolverStatusError(
                    "Cannot call is_sat twice when incrementality is disable"
                )

            res = self.solve()
            # Non-incremental solvers solve once: replace the methods on this instance
            self.solve = solve_error  # type: ignore[method-assign]
            self.is_sat = solve_error  # type: ignore[method-assign]
            return res

        # Try to be incremental using push/pop but fallback to
        # solving under assumption if push/pop is not implemented
        use_solving_under_assumption = False
        try:
            self.push()
        except NotImplementedError:
            use_solving_under_assumption = True

        if use_solving_under_assumption:
            res = self.solve([formula])
        else:
            self.add_assertion(formula)
            res = self.solve()
            self.pending_pop = True

        return res

    def is_valid(self, formula: FNode) -> bool:
        """Checks validity of the formula w.r.t. the current state of the
        solver.

        Previous assertions are taken into account. See :py:func:`is_sat`

        :type formula: FNode
        :returns: Whether formula is valid
        :rtype: bool
        """
        Not = self.environment.formula_manager.Not
        return not self.is_sat(Not(formula))

    def is_unsat(self, formula: FNode) -> bool:
        """Checks unsatisfiability of the formula w.r.t. the current state of
        the solver.

        Previous assertions are taken into account. See :py:func:`is_sat`

        :type formula: FNode
        :returns: Whether formula is unsatisfiable
        :rtype: bool
        """
        return not self.is_sat(formula)

    def get_values(self, formulae: Iterable[FNode]) -> dict[FNode, FNode]:
        """Returns the value of the expressions if a model was found.

        Requires option generate_models to be set to true (default)
        and can be called only after :py:func:`solve` (or to one of
        the derived methods) returned sat or unknown, if no change to
        the assertion set occurred.

        :type formulae: Iterable of FNodes
        :returns: A dictionary associating to each expr a value
        :rtype: dict

        """
        res = {}
        for f in formulae:
            v = self.get_value(f)
            res[f] = v
        return res

    def push(self, levels: int = 1) -> None:
        """Push the current context of the given number of levels.

        :type levels: int
        """
        raise NotImplementedError

    def pop(self, levels: int = 1) -> None:
        """Pop the context of the given number of levels.

        :type levels: int
        """
        raise NotImplementedError

    def exit(self) -> None:
        """Exits from the solver and closes associated resources."""
        if not self._destroyed:
            self._exit()
            self._destroyed = True

    def _exit(self) -> None:
        """Exits from the solver and closes associated resources."""
        raise NotImplementedError

    def reset_assertions(self) -> None:
        """Removes all defined assertions."""
        raise NotImplementedError

    def add_assertion(self, formula: FNode, named: str | None = None) -> None:
        """Add assertion to the solver.

        The optional ``named`` argument labels the assertion, so that
        :py:func:`UnsatCoreSolver.get_named_unsat_core` reports it under
        that name. The label is honored only if the solver was created
        with the ``unsat_cores_mode="named"`` option; with the other
        modes some solvers keep it and others replace it with a
        generated name, so do not rely on it.

        :param formula: The Boolean formula to assert
        :param named: The name to label this assertion with, if any
        """
        raise NotImplementedError

    def add_assertions(self, formulae: Iterable[FNode]) -> None:
        for formula in formulae:
            self.add_assertion(formula)

    def print_model(self, name_filter: Callable[[FNode], bool] | None = None) -> None:
        """Prints the model (if one exists).

        An optional function can be passed, that will be called on each symbol
        to decide whether to print it.
        """
        raise NotImplementedError

    def get_value(self, formula: FNode) -> FNode:
        """Returns the value of formula in the current model (if one exists).

        This is a simplified version of the SMT-LIB function get_values
        """
        raise NotImplementedError

    def get_py_value(self, formula: FNode) -> ConstantValue:
        """Returns the value of formula as a python type.

        E.g., Bool(True) is translated into True.
        This simplifies writing code that branches on values in the model.
        """
        res = self.get_value(formula)
        assert res.is_constant()
        return res.constant_value()

    def get_py_values(self, formulae: Iterable[FNode]) -> dict[FNode, ConstantValue]:
        """Returns the values of the formulae as python types.

        Returns a dictionary mapping each formula to its python value.
        """
        res = {}
        for f in formulae:
            v = self.get_py_value(f)
            res[f] = v
        return res

    def __enter__(self) -> Solver:
        """Manages entering a Context (i.e., with statement)"""
        return self

    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc_val: BaseException | None,
        exc_tb: TracebackType | None,
    ) -> None:
        """Manages exiting from Context (i.e., with statement)

        The default behaviour is "close" the solver by calling the
        py:func:`exit` method.
        """
        self.exit()

    def _assert_no_function_type(self, item: FNode) -> None:
        """Enforces that argument 'item' cannot be a FunctionType.

        Raises TypeError.
        """
        if item.is_symbol() and item.symbol_type().is_function_type():
            raise PysmtTypeError("Cannot call get_value() on a FunctionType")

    def _assert_is_boolean(self, formula: FNode) -> None:
        """Enforces that argument 'formula' is of type Boolean.

        Raises TypeError.
        """
        if self.environment.stc.get_type(formula) != BOOL:
            raise PysmtTypeError(f"Argument '{formula}' must be boolean.")


class IncrementalTrackingSolver(Solver):
    """A solver that keeps track of the asserted formulae

    This class provides tracking of the assertions that are stored
    inside the solver, the last executed command and the last solving
    result.

    It requires the extending class to implement the following proxy
    methods:

    * _reset_assertions
    * _add_assertion
    * _solve
    * _push
    * _pop

    The semantics of each function is the same as the non-proxy
    version except for _add_assertion that is supposed to return a
    result (of any type) that will constitute the elements of the
    self.assertions list.
    """

    def __init__(self, environment: Environment, logic: Logic, **options: Any):
        """See py:func:`Solver.__init__()`."""
        Solver.__init__(self, environment, logic, **options)

        self._last_result: bool | str | None = None
        self._last_command: str | None = None

        self._assertion_stack: list[Any] = []
        self._backtrack_points: list[int] = []

    @property
    def last_command(self) -> str | None:
        """Returns the name of the last executed command"""
        return self._last_command

    @property
    def last_result(self) -> bool | str | None:
        """Returns the result of the last call to solve().

        Returns True, False or "unknown": the last result of the last
        call to solve(). If solve has never been called, None is
        returned
        """
        return self._last_result

    @property
    @clear_pending_pop
    def assertions(self) -> list[Any]:
        """Returns the list of assertions that are still in the solver.

        Returns the list of results of calls to _add_assertion() that
        are still asserted in the solver
        """
        return self._assertion_stack

    def _reset_assertions(self) -> None:
        raise NotImplementedError

    def reset_assertions(self) -> None:
        self._reset_assertions()
        self._assertion_stack = []
        self._last_command = "reset_assertions"

    # Any: MathSAT also tracks the name and the label of named assertions
    def _add_assertion(self, formula: FNode, named: str | None = None) -> Any:
        """Assert the formula in the solver.

        This must return the asserted formula (as an FNode) exactly as
        it was asserted in the solver, thus accounting for rewritings,
        simplifications, etc.

        :returns: The asserted formula
        :rtype: :py:class:
        """
        raise NotImplementedError

    def add_assertion(self, formula: FNode, named: str | None = None) -> None:
        tracked = self._add_assertion(formula, named=named)
        self._assertion_stack.append(tracked)
        self._last_command = "assert"

    def _solve(self, assumptions: Iterable[FNode] | None = None) -> bool:
        raise NotImplementedError

    def solve(self, assumptions: Iterable[FNode] | None = None) -> bool:
        try:
            res = self._solve(assumptions=assumptions)
            self._last_result = res
            return res
        except SolverReturnedUnknownResultError:
            self._last_result = "unknown"
            raise

        finally:
            self._last_command = "solve"

    def _push(self, levels: int = 1) -> None:
        raise NotImplementedError

    def push(self, levels: int = 1) -> None:
        self._push(levels=levels)
        point = len(self._assertion_stack)
        for _ in range(levels):
            self._backtrack_points.append(point)
        self._last_command = "push"

    def _pop(self, levels: int = 1) -> None:
        raise NotImplementedError

    def pop(self, levels: int = 1) -> None:
        self._pop(levels=levels)
        for _ in range(levels):
            point = self._backtrack_points.pop()
            self._assertion_stack = self._assertion_stack[0:point]
        self._last_command = "pop"


class UnsatCoreSolver(Solver):
    """A solver supporting unsat core extraction"""

    UNSAT_CORE_SUPPORT = True

    if TYPE_CHECKING:
        # Provided by IncrementalTrackingSolver, which every unsat-core solver extends
        @property
        def last_result(self) -> bool | str | None: ...
        @property
        def last_command(self) -> str | None: ...

    def _check_unsat_core_config(self) -> None:
        if self.options.unsat_cores_mode is None:
            raise SolverNotConfiguredForUnsatCoresError

        if self.last_result is None or self.last_result:
            raise SolverStatusError("The last call to solve() was not unsatisfiable")

        if self.last_command != "solve":
            raise SolverStatusError(
                "The solver status has been modified by a"
                f" '{self.last_command}' command after the last call to"
                " solve()"
            )

    def get_unsat_core(self) -> set[FNode]:
        """Returns the unsat core as a set of formulae.

        After a call to solve() yielding UNSAT, returns the unsat core
        as a set of formulae.

        The core contains the assertions that caused the
        unsatisfiability, together with the assumptions passed to the
        failing :py:func:`Solver.solve` call, if any. Both are reported
        in either unsat cores mode. In ``"named"`` mode only named
        assertions are considered, so the core is made of the named
        assertions and of the assumptions.

        :returns: The unsat core, as a set of formulae
        """
        raise NotImplementedError

    def get_named_unsat_core(self) -> dict[str, FNode]:
        """Returns the unsat core as a dict of names to formulae.

        After a call to solve() yielding UNSAT, returns the unsat core as a
        dict of names to formulae.

        Only assertions added with a ``named`` argument can be reported
        here. Assumptions passed to :py:func:`Solver.solve` carry no
        name and are therefore omitted: use
        :py:func:`get_unsat_core` to obtain them.

        :returns: The unsat core, as a map from assertion name to formula
        """
        raise NotImplementedError

    def __enter__(self) -> UnsatCoreSolver:
        return cast("UnsatCoreSolver", super().__enter__())


class Model:
    """An abstract Model for a Solver.

    This class provides basic services to operate on a model returned
    by a solver. This class is used as superclass for more specific
    Models, that are solver dependent or by the EagerModel class.
    """

    def __init__(self, environment: Environment):
        self.environment = environment
        # Any: each model keeps the converter of its solver, EagerModel keeps None
        self._converter: Any = None

    def get_value(self, formula: FNode, model_completion: bool = True) -> FNode:
        """Returns the value of formula in the current model (if one exists).

        If model_completion is True, then variables not appearing in the
        assignment are given a default value, otherwise an error is generated.

        This is a simplified version of the SMT-LIB function get_values .
        """
        raise NotImplementedError

    def get_values(
        self, formulae: Iterable[FNode], model_completion: bool = True
    ) -> dict[FNode, FNode]:
        """Evaluates the values of the formulae in the current model.

        Evaluates the values of the formulae in the current model
        returning a dictionary.
        """
        res = {}
        for f in formulae:
            v = self.get_value(f, model_completion=model_completion)
            res[f] = v
        return res

    def get_py_value(
        self, formula: FNode, model_completion: bool = True
    ) -> ConstantValue:
        """Returns the value of formula as a python type.

        E.g., Bool(True) is translated into True.
        This simplifies writing code that branches on values in the model.
        """
        res = self.get_value(formula, model_completion=model_completion)
        assert res.is_constant()
        return res.constant_value()

    def get_py_values(
        self, formulae: Iterable[FNode], model_completion: bool = True
    ) -> dict[FNode, ConstantValue]:
        """Returns the values of the formulae as python types.

        Returns the values of the formulae as python types. in the
        current model returning a dictionary.
        """
        return {
            f: self.get_py_value(f, model_completion=model_completion) for f in formulae
        }

    def satisfies(self, formula: FNode, solver: Solver | None = None) -> bool:
        """Checks whether the model satisfies the formula.

        The optional solver argument is used to complete partial
        models.
        """

        env = self.environment
        get_free_vars = env.fvo.get_free_variables
        subs = self.get_values(get_free_vars(formula))
        simp = env.simplifier.simplify(env.substituter.substitute(formula, subs))
        if simp.is_true():
            return True
        if simp.is_false():
            return False

        free_vars = get_free_vars(simp)
        if len(free_vars) > 0:
            # Partial model
            return False

        if self.environment.enable_div_by_0 and solver is not None:
            # Models might not be simplified to a constant value
            # if there is a division by zero. We find the
            # division(s) and ask the solver for a replacement
            # expression.
            stack = [simp]
            div_0 = []
            while stack:
                x = stack.pop()
                if x.is_constant():
                    pass
                elif x.is_div() and x.arg(1).is_zero():
                    div_0.append(x)
                stack += x.args()

            subs = self.get_values(div_0)
            simp = env.simplifier.simplify(env.substituter.substitute(simp, subs))
            return simp.is_true()
        return False

    @property
    def converter(self) -> Any:
        """Get the Converter associated with the Solver."""
        return self._converter

    @converter.setter
    def converter(self, value: Any) -> None:
        self._converter = value

    def __getitem__(self, idx: FNode) -> FNode:
        return self.get_value(idx, model_completion=True)

    def __str__(self) -> str:
        return "\n".join([f"{var} := {value}" for (var, value) in self])

    def __iter__(self) -> Iterator[tuple[FNode, FNode]]:
        """This method must be implemented by subclasses"""
        raise NotImplementedError()

    def __contains__(self, x: object) -> bool:
        """This method must be implemented by subclasses"""
        raise NotImplementedError()


class Converter:
    """A Converter implements functionalities to convert expressions.

    There are two key methods: convert() and back().
    The first performs the forward conversion (pySMT -> Solver API),
    the second performs the backwards conversion (Solver API -> pySMT)
    """

    def convert(self, formula: FNode) -> Any:
        """Convert a PySMT formula into a Solver term."""
        raise NotImplementedError

    def back(self, expr: Any, *args: Any, **kwargs: Any) -> FNode:
        """Convert an expression of the Solver into a PySMT term."""
        raise NotImplementedError

    # SMT-LIB allows a symbol with the empty name (`||`), but some
    # solvers refuse to declare it (MathSAT) or cannot print it back
    # (Z3). Those converters rename it to a fresh, unused name on the
    # way in and undo the renaming on the way out.
    _empty_name_subst: str | None = None
    mgr: FormulaManager

    def _rename_empty(self, name: str) -> str:
        """Map a pySMT symbol name to the name used by the solver."""
        if name != "":
            return name
        if self._empty_name_subst is None:
            i = 0
            while f"__pysmt_empty_name_{i}" in self.mgr.symbols:
                i += 1
            self._empty_name_subst = f"__pysmt_empty_name_{i}"
        return self._empty_name_subst

    def _restore_empty(self, name: str) -> str:
        """Inverse of _rename_empty()."""
        return "" if name == self._empty_name_subst else name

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

from typing import TYPE_CHECKING, Any, cast

from pysmt.environment import Environment, get_env
from pysmt.exceptions import PysmtValueError
from pysmt.fnode import FNode
from pysmt.logics import BV, LIA, LRA, Logic
from pysmt.oracles import get_logic

if TYPE_CHECKING:
    from collections.abc import Callable

    from pysmt.constants import Fraction


class Goal:
    """
    This class defines goals for solvers.
    Warning: this class is not instantiable

    Examples:

        example of minimization:
        ```
        with Optimizer(name = "z3") as opt:
            x = Symbol("x", INT)
            min = MinimizationGoal(x)
            formula = GE(y, Int(5))
            opt.add_assertion(formula)
            model, cost = opt.optimize(min)
        ```

        example of maximization:
        ```
        with Optimizer(name = "z3") as opt:
            max = MaximizationGoal(x)
            formula = LE(y, Int(5))
            opt.add_assertion(formula)
            model, cost = opt.optimize(max)
        ```
    """

    # The class-level default keeps subclasses that do not call Goal.__init__
    # working against the global environment, as they did before.
    _env: Environment | None = None

    def __init__(self, env: Environment | None = None):
        """
        :param env: The environment the goal lives in; the global one if None
        """
        self._env = env if env is not None else get_env()

    @property
    def env(self) -> Environment:
        """The environment this goal lives in."""
        if self._env is None:
            self._env = get_env()
        return self._env

    def is_maximization_goal(self) -> bool:
        return False

    def is_minimization_goal(self) -> bool:
        return False

    def is_minmax_goal(self) -> bool:
        return False

    def is_maxmin_goal(self) -> bool:
        return False

    def is_maxsmt_goal(self) -> bool:
        return False

    def get_logic(self) -> Logic:
        logic = get_logic(self.term(), env=self.env)
        if logic <= LIA:
            return LIA
        elif logic <= LRA:
            return LRA
        elif logic <= BV:
            return BV
        else:
            return logic

    @property
    def signed(self):
        return self._bv_signed

    @signed.setter
    def signed(self, value):
        self._bv_signed = value

    def term(self) -> FNode:
        raise NotImplementedError

    def opt(self) -> type[Goal]:
        raise NotImplementedError


class MaximizationGoal(Goal):
    """
    Maximization goal common to all solvers.
    The object can be passed as an argument to the optimize method of any Optimizer
    Warning: some Optimizer may not support this goal
    """

    def __init__(
        self, formula: FNode, signed: bool = False, env: Environment | None = None
    ):
        """
        :param formula: The target formula
        :type  formula: FNode
        :param env: The environment the goal lives in; the global one if None
        """
        Goal.__init__(self, env)
        self.formula = formula
        self._bv_signed = signed

    def opt(self) -> type[Goal]:
        return MaximizationGoal

    def term(self) -> FNode:
        return self.formula

    def is_maximization_goal(self) -> bool:
        return True

    def __repr__(self) -> str:
        return f"Maximize{{{self.formula.serialize()}}}"


class MinimizationGoal(Goal):
    """
    Minimization goal common to all solvers.
    The object can be passed as an argument to the optimize method of any Optimizer
    Warning: some Optimizer may not support this goal
    """

    def __init__(
        self, formula: FNode, sign: bool = False, env: Environment | None = None
    ):
        """
        :param formula: The target formula
        :type  formula: FNode
        :param env: The environment the goal lives in; the global one if None
        """
        Goal.__init__(self, env)
        self.formula = formula
        self._bv_signed = sign

    def opt(self) -> type[Goal]:
        return MinimizationGoal

    def term(self) -> FNode:
        return self.formula

    def is_minimization_goal(self) -> bool:
        return True

    def __repr__(self) -> str:
        return f"Minimize{{{self.formula.serialize()}}}"


class MinMaxGoal(MinimizationGoal):
    """
    Minimize the maximum expression within 'terms'
    This goal is common to all solvers.
    The object can be passed as an argument to the optimize method of any Optimizer
    Warning: some Optimizer may not support this goal
    """

    def __init__(
        self, terms: list[FNode], sign: bool = False, env: Environment | None = None
    ):
        """
        :param terms: List of FNode
        :param env: The environment the goal lives in; the global one if None
        """
        if env is None:
            env = get_env()
        if len(terms) == 0:
            raise PysmtValueError("MinMaxGoal requires at least one term")
        elif env.stc.get_type(terms[0]).is_bv_type():
            formula = env.formula_manager.MaxBV(sign, terms)
        else:
            formula = env.formula_manager.Max(terms)
        MinimizationGoal.__init__(self, formula, sign, env=env)
        self.terms = terms

    def is_minmax_goal(self) -> bool:
        return True

    def __repr__(self) -> str:
        return "Minimize{{Max{{{}}}}}".format(
            ", ".join(x.serialize() for x in self.terms)
        )


class MaxMinGoal(MaximizationGoal):
    """
    Maximize the minimum expression within 'terms'
    This goal is common to all solvers.
    The object can be passed as an argument to the optimize method of any Optimizer
    Warning: some Optimizer may not support this goal
    """

    def __init__(
        self, terms: list[FNode], sign: bool = False, env: Environment | None = None
    ):
        """
        :param terms: List of FNode
        :param env: The environment the goal lives in; the global one if None
        """
        if env is None:
            env = get_env()
        if len(terms) == 0:
            raise PysmtValueError("MaxMinGoal requires at least one term")
        elif env.stc.get_type(terms[0]).is_bv_type():
            formula = env.formula_manager.MinBV(sign, terms)
        else:
            formula = env.formula_manager.Min(terms)
        MaximizationGoal.__init__(self, formula, sign, env=env)
        self.terms = terms

    def is_maxmin_goal(self) -> bool:
        return True

    def __repr__(self) -> str:
        return "Maximize{{Min{{{}}}}}".format(
            ", ".join(x.serialize() for x in self.terms)
        )


class MaxSMTGoal(Goal):
    """
    MaxSMT goal common to all solvers.
    """

    def __init__(self, real_weights: bool = True, env: Environment | None = None):
        """Accepts soft clauses and the relative weights

        :param env: The environment the goal lives in; the global one if None
        """
        Goal.__init__(self, env)
        self.soft: list[tuple[FNode, FNode]] = []
        self._bv_signed = False
        self._real_weights = real_weights

    def add_soft_clause(self, clause: FNode, weight: FNode | int | float | Fraction):
        """Accepts soft clauses and the relative weights"""
        mgr = self.env.formula_manager
        get_type = self.env.stc.get_type
        if not get_type(clause).is_bool_type():
            raise PysmtValueError(
                f"Clause '{clause!s}' has to be a boolean formula; given type is: '{get_type(clause)!s}'"
            )
        if isinstance(weight, FNode):
            if not weight.is_constant():
                raise PysmtValueError(
                    f"Weight '{weight!s}' has to be a constant; given type is: '{get_type(weight)!s}'"
                )
            weight_type = get_type(weight)
            if not weight_type.is_real_type() and not weight_type.is_int_type():
                raise PysmtValueError(
                    f"Weight '{weight!s}' has to be a real or integer type; given type is: '{weight_type!s}'"
                )
            if weight_type.is_real_type() and not self._real_weights:
                raise PysmtValueError(
                    f"Weight '{weight!s}' has to be an integer because the flag 'real_weights' is set to 'False'; given type is: '{weight_type!s}'"
                )
            if weight_type.is_int_type() and self._real_weights:
                weight = mgr.Real(cast("int", weight.constant_value()))
            self.soft.append((clause, weight))
        else:
            # Int and Real check the Python type of the weight at runtime
            WeightFnodeClass: Callable[[Any], FNode] = (
                mgr.Real if self.real_weights() else mgr.Int
            )
            self.soft.append((clause, WeightFnodeClass(weight)))

    def is_maxsmt_goal(self) -> bool:
        return True

    def is_maximization_goal(self) -> bool:
        return True

    def real_weights(self) -> bool:
        return self._real_weights

    def term(self) -> FNode:
        formula = None
        mgr = self.env.formula_manager
        zero = mgr.Real(0) if self.real_weights() else mgr.Int(0)
        for c, w in self.soft:
            if formula is not None:
                formula = mgr.Plus(formula, mgr.Ite(c, w, zero))
            else:
                formula = mgr.Ite(c, w, zero)
        assert formula is not None, "Empty MaxSMT goal passed"
        return formula

    def opt(self) -> type[Goal]:
        return MaximizationGoal

    def __repr__(self) -> str:
        return "MaxSMT{{{}}}".format(
            ", ".join((f"{x.serialize()}: {w.serialize()}" for x, w in self.soft))
        )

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
    cast,
)

from pysmt.decorators import clear_pending_pop
from pysmt.exceptions import (
    GoalNotSupportedError,
    PysmtInfinitesimalError,
    PysmtInfinityError,
    PysmtUnboundedOptimizationError,
    SolverAPINotFound,
)
from pysmt.optimization.goal import Goal, MaxSMTGoal
from pysmt.optimization.optimizer import (
    IncrementalOptimizerMixin,
    Optimizer,
    SUAOptimizerMixin,
)
from pysmt.solvers.z3 import Z3Model, Z3Solver

if TYPE_CHECKING:
    from collections.abc import Iterable, Iterator, Sequence

    from z3.z3 import OptimizeObjective

    from pysmt.environment import Environment
    from pysmt.fnode import FNode
    from pysmt.logics import Logic
    from pysmt.solvers.solver import Model
    from pysmt.typing import _BVType

try:
    import z3
except ImportError as ex:
    raise SolverAPINotFound from ex


class Z3NativeOptimizer(Optimizer, Z3Solver):
    # remove all theories that are not linear
    LOGICS: Iterable[Logic] = set(filter(lambda x: x.theory.linear, Z3Solver.LOGICS))

    def __init__(self, environment: Environment, logic: Logic, **options):
        Z3Solver.__init__(self, environment=environment, logic=logic, **options)
        self.z3 = z3.Optimize()

    def _assert_z3_goal(
        self, goal: Goal, goal_id: int | None = None
    ) -> OptimizeObjective:
        h = None
        if goal.is_maxsmt_goal():
            assert goal_id is not None
            assert isinstance(goal, MaxSMTGoal)
            for soft, weight_exp in goal.soft:
                obj_soft = self.converter.convert(soft)
                # str() yields an exact rational numeral ("1/3", "8") for every
                # backend (int/Fraction and gmpy2 mpz/mpq); z3 add_soft parses it,
                # avoiding the precision loss of float() on fractional weights.
                w = str(weight_exp.constant_value())
                h = self.z3.add_soft(obj_soft, w, "__pysmt_" + str(goal_id))
        else:
            term = goal.term()
            ty = self.environment.stc.get_type(term)
            if goal.signed and ty.is_bv_type():
                width = cast("_BVType", ty).width
                term = self.mgr.BVAdd(term, self.mgr.BV(2 ** (width - 1), width))
            obj = self.converter.convert(term)
            if goal.is_minimization_goal():
                h = self.z3.minimize(obj)
            elif goal.is_maximization_goal():
                h = self.z3.maximize(obj)
            else:
                raise GoalNotSupportedError(self, goal)
        return h

    @clear_pending_pop
    def optimize(self, goal: Goal, **kwargs) -> tuple[Model, FNode] | None:
        self.push()
        try:
            h = self._assert_z3_goal(goal, 0)

            res = self.z3.check()
            if res == z3.sat:
                try:
                    if goal.is_maxsmt_goal():
                        model = Z3Model(self.environment, self.z3.model())
                        return model, self._compute_max_smt_cost(model, goal)
                    else:
                        opt_value = self.z3.lower(h)
                        self.converter.back(opt_value)
                        model = Z3Model(self.environment, self.z3.model())
                        return model, model.get_value(goal.term())
                except PysmtInfinityError as ex:
                    raise PysmtUnboundedOptimizationError(
                        "The optimal value is unbounded"
                    ) from ex
                except PysmtInfinitesimalError as ex:
                    raise PysmtInfinitesimalError(
                        "The optimal value is infinitesimal"
                    ) from ex
            else:
                return None
        finally:
            self.pop()

    @clear_pending_pop
    def pareto_optimize(
        self, goals: Sequence[Goal]
    ) -> Iterator[tuple[Model, list[FNode]]]:
        self._check_pareto_lexicographic_goals(goals, "pareto")
        self.push()
        try:
            self.z3.set(priority="pareto")
            for goal in goals:
                self._assert_z3_goal(goal)
            while self.z3.check() == z3.sat:
                model = Z3Model(self.environment, self.z3.model())
                yield model, [model.get_value(x.term()) for x in goals]
        finally:
            self.pop()

    def can_diverge_for_unbounded_cases(self) -> bool:
        return False

    @clear_pending_pop
    def boxed_optimize(
        self, goals: Sequence[Goal]
    ) -> dict[Goal, tuple[Model, FNode]] | None:
        self.push()
        try:
            self.z3.set(priority="box")
            handles = [
                self._assert_z3_goal(goal, goal_id)
                for goal_id, goal in enumerate(goals)
            ]
            # In box mode, each call to check() yields the optimal model
            # of the next objective, in the order they were asserted
            models: dict[Goal, tuple[Model, FNode]] = {}
            for goal, h in zip(goals, handles, strict=True):
                if self.z3.check() != z3.sat:
                    return None
                try:
                    model = Z3Model(self.environment, self.z3.model())
                    if goal.is_maxsmt_goal():
                        models[goal] = (model, self._compute_max_smt_cost(model, goal))
                    else:
                        self.converter.back(self.z3.lower(h))
                        models[goal] = (model, model.get_value(goal.term()))
                except PysmtInfinityError as ex:
                    raise PysmtUnboundedOptimizationError(
                        "The optimal value is unbounded"
                    ) from ex
                except PysmtInfinitesimalError as ex:
                    raise PysmtInfinitesimalError(
                        "The optimal value is infinitesimal"
                    ) from ex
            return models
        finally:
            self.pop()

    @clear_pending_pop
    def lexicographic_optimize(
        self, goals: Sequence[Goal]
    ) -> tuple[Model, list[FNode]] | None:
        self._check_pareto_lexicographic_goals(goals, "lexicographic")
        self.push()
        try:
            self.z3.set(priority="lex")
            for goal in goals:
                self._assert_z3_goal(goal)

            if self.z3.check() == z3.sat:
                model = Z3Model(self.environment, self.z3.model())
                costs = []
                for goal in goals:
                    if goal.is_maxsmt_goal():
                        costs.append(self._compute_max_smt_cost(model, goal))
                    else:
                        costs.append(model.get_value(goal.term()))
                return model, costs
            else:
                return None
        finally:
            self.pop()


class Z3SUAOptimizer(Z3Solver, SUAOptimizerMixin):
    def can_diverge_for_unbounded_cases(self) -> bool:
        return True


class Z3IncrementalOptimizer(Z3Solver, IncrementalOptimizerMixin):
    def can_diverge_for_unbounded_cases(self) -> bool:
        return True

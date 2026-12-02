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

from typing import TYPE_CHECKING

import pysmt
import pysmt.logics
from pysmt.exceptions import InternalSolverError
from pysmt.utils import all_assignments
from pysmt.walkers.identitydag import IdentityDagWalker

if TYPE_CHECKING:
    from collections.abc import Iterable, Sequence

    from pysmt.environment import Environment
    from pysmt.fnode import FNode
    from pysmt.logics import Logic


class QuantifierEliminator:
    LOGICS: Iterable[Logic] = []

    def __init__(self):
        self._destroyed = False

    def eliminate_quantifiers(self, formula: FNode):
        """
        Returns a quantifier-free equivalent formula of the given
        formula

        If explicit_vars is specified, an explicit enumeration of all
        the possible models for such variables is computed and
        quantifier elimination is performed on each disjunct
        separately.
        """
        raise NotImplementedError

    def __enter__(self):
        """Manage entering a Context (i.e., with statement)"""
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        """Manage exiting from Context (i.e., with statement)

        The default behaviour is to explicitly destroy the qelim to free
        the associated resources.
        """
        self.exit()

    def exit(self):
        """Destroys the solver and closes associated resources."""
        if not self._destroyed:
            self._exit()
            self._destroyed = True

    def _exit(self):
        """Destroys the solver and closes associated resources."""
        raise NotImplementedError


class ShannonQuantifierEliminator(QuantifierEliminator, IdentityDagWalker):
    """Quantifier Elimination using Shannon Expansion."""

    LOGICS = (pysmt.logics.BOOL,)

    def __init__(
        self,
        environment: Environment,
        logic: Logic | None = None,
    ):
        IdentityDagWalker.__init__(self, env=environment)
        QuantifierEliminator.__init__(self)
        self.logic = logic

    def eliminate_quantifiers(self, formula: FNode) -> FNode:
        return self.walk(formula)

    def _assert_vars_boolean(self, var_set):
        for v in var_set:
            if not v.symbol_type().is_bool_type():
                raise InternalSolverError(
                    "Shannon Quantifier Elimination only supports "
                    "quantification over Boolean variables: "
                    f"({v} is {v.symbol_type()})"
                )

    def _expand(self, formula: FNode, args: Sequence[FNode]) -> list[FNode]:
        """Returns the list of elements from the Shannon expansion."""
        qvars = formula.quantifier_vars()
        self._assert_vars_boolean(qvars)
        f = args[0]
        substitute = self.env.substituter.substitute
        return [substitute(f, subs) for subs in all_assignments(qvars, self.env)]

    def walk_forall(self, formula: FNode, args: Sequence[FNode], **kwargs) -> FNode:
        return self.mgr.And(self._expand(formula, args))

    def walk_exists(self, formula: FNode, args: Sequence[FNode], **kwargs) -> FNode:
        return self.mgr.Or(self._expand(formula, args))

    def _exit(self):
        pass


# EOC ShannonQuantifierEliminator


class SelfSubstitutionQuantifierEliminator(QuantifierEliminator, IdentityDagWalker):
    """Boolean Quantifier Elimination based on Self-Substitution.

    Described in :
     "BDD-Based Boolean Functional Synthesis",
     Dror Fried, Lucas M. Tabajara, and Moshe Y. Vardi,
     CAV 2016
    """

    LOGICS = (pysmt.logics.BOOL,)

    def __init__(
        self,
        environment: Environment,
        logic: Logic | None = None,
    ):
        IdentityDagWalker.__init__(self, env=environment)
        QuantifierEliminator.__init__(self)
        self.logic = logic

    def eliminate_quantifiers(self, formula: FNode) -> FNode:
        return self.walk(formula)

    def self_substitute(
        self, formula: FNode, qvars: Sequence[FNode], token: FNode
    ) -> FNode:
        substitute = self.env.substituter.substitute
        for v in qvars[::-1]:
            inner_sub = substitute(formula, {v: token})
            formula = substitute(formula, {v: inner_sub})
        return formula

    def walk_forall(self, formula: FNode, args: Sequence[FNode], **kwargs) -> FNode:
        """Forall y . f(x, y) =>  f(x, f(x, 0))"""
        qvars = formula.quantifier_vars()
        f = args[0]
        token = self.env.formula_manager.FALSE()
        qf_f = self.self_substitute(f, qvars, token)
        return qf_f

    def walk_exists(self, formula: FNode, args: Sequence[FNode], **kwargs) -> FNode:
        """Exists y . f(x, y) =>  f(x, f(x, 1))"""
        qvars = formula.quantifier_vars()
        f = args[0]
        token = self.env.formula_manager.TRUE()
        qf_f = self.self_substitute(f, qvars, token)
        return qf_f

    def _exit(self):
        pass

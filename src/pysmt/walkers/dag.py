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

from typing import TYPE_CHECKING, Any, Generic, TypeVar

from pysmt.walkers.generic import Walker

if TYPE_CHECKING:
    from collections.abc import Sequence

    from pysmt.environment import Environment
    from pysmt.fnode import FNode

R = TypeVar("R")


class DagWalker(Walker, Generic[R]):
    """DagWalker treats the formula as a DAG and performs memoization of the
    intermediate results.

    This should be used when the result of applying the function to a
    formula is always the same, independently of where the formula has
    been found; examples include substitution and solving.

    Due to memoization, a few more things need to be taken into
    account when using the DagWalker.

    :func _get_key needs to be defined if additional arguments via
    keywords need to be shared. This function should return the key to
    be used in memoization. See substituter for an example.
    """

    def __init__(
        self,
        env: Environment | None = None,
        invalidate_memoization: bool = False,
    ):
        """The flag ``invalidate_memoization`` can be used to clear the cache
        after the walk has been completed: the cache is one-time use.
        """
        Walker.__init__(self, env)

        self.memoization: dict[FNode, R] = {}
        self.invalidate_memoization = invalidate_memoization
        # Subclasses may push extra items, e.g. the polarity in rewritings
        self.stack: list[tuple[Any, ...]] = []

    def _get_children(self, formula: FNode) -> Any:
        return formula.args()

    def _push_with_children_to_stack(self, formula: FNode, **kwargs):
        """Add children to the stack."""
        self.stack.append((True, formula))
        for s in self._get_children(formula):
            # Add only if not memoized already
            key = self._get_key(s, **kwargs)
            if key not in self.memoization:
                self.stack.append((False, s))

    def _compute_node_result(self, formula: FNode, **kwargs):
        """Apply function to the node and memoize the result.

        Note: This function assumes that the results for the children
              are already available.
        """
        key = self._get_key(formula, **kwargs)
        if key not in self.memoization:
            args = [
                self.memoization[self._get_key(s, **kwargs)]
                for s in self._get_children(formula)
            ]
            self.memoization[key] = self.__class__.super(
                self, formula, args=args, **kwargs
            )
        else:
            pass

    def _process_stack(self, **kwargs):
        """Empties the stack by processing every node in it.

        Processing is performed in two steps.
        1- A node is expanded and all its children are push to the stack
        2- Once all children have been processed, the result for the node
           is computed and memoized.
        """

        while self.stack:
            (was_expanded, formula) = self.stack.pop()
            if was_expanded:
                self._compute_node_result(formula, **kwargs)
            else:
                self._push_with_children_to_stack(formula, **kwargs)

    def iter_walk(self, formula: FNode, **kwargs: Any) -> R:
        """Performs an iterative walk of the DAG"""
        self.stack.append((False, formula))
        self._process_stack(**kwargs)
        res_key = self._get_key(formula, **kwargs)
        return self.memoization[res_key]

    def walk(self, formula: FNode, **kwargs: Any) -> R:
        if formula in self.memoization:
            return self.memoization[formula]

        try:
            return self.iter_walk(formula, **kwargs)
        finally:
            # After an exception, the next walk must not find the nodes and
            # the results of this one
            self.stack.clear()
            if self.invalidate_memoization:
                self.memoization.clear()

    def _get_key(self, formula: FNode, **kwargs: Any) -> FNode:
        if not kwargs:
            return formula
        raise NotImplementedError(
            "DagWalker should redefine '_get_key'" + " when using keywords arguments"
        )

    # The helpers below have fixed results, which do not depend on R

    def walk_true(self, formula: FNode, args: Sequence[R], **kwargs: Any) -> Any:
        # pylint: disable=unused-argument
        """Returns True, independently from the children's value."""
        return True

    def walk_false(self, formula: FNode, args: Sequence[R], **kwargs: Any) -> Any:
        # pylint: disable=unused-argument
        """Returns False, independently from the children's value."""
        return False

    def walk_none(self, formula: FNode, args: Sequence[R], **kwargs: Any) -> Any:
        # pylint: disable=unused-argument
        """Returns None, independently from the children's value."""
        return None

    def walk_identity(self, formula: FNode, **kwargs: Any) -> Any:
        # pylint: disable=unused-argument
        """Returns formula, independently from the childrens's value."""
        return formula

    def walk_any(self, formula: FNode, args: Sequence[R], **kwargs: Any) -> Any:
        # pylint: disable=unused-argument
        """Returns True if any of the children returned True."""
        return any(args)

    def walk_all(self, formula: FNode, args: Sequence[R], **kwargs: Any) -> Any:
        # pylint: disable=unused-argument
        """Returns True if all the children returned True."""
        return all(args)

    if TYPE_CHECKING:
        # Set to Walker.walk_error by MetaNodeTypeHandler; declared to check the overrides
        def walk_forall(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_exists(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_and(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_or(self, formula: FNode, *, args: Sequence[R], **kwargs: Any) -> R: ...
        def walk_not(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_implies(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_iff(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_symbol(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_function(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_real_constant(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bool_constant(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_int_constant(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_str_constant(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_plus(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_minus(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_times(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_le(self, formula: FNode, *, args: Sequence[R], **kwargs: Any) -> R: ...
        def walk_lt(self, formula: FNode, *, args: Sequence[R], **kwargs: Any) -> R: ...
        def walk_equals(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_ite(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_toreal(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_constant(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_not(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_and(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_or(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_xor(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_concat(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_extract(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_ult(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_ule(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_neg(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_add(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_sub(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_mul(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_udiv(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_urem(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_lshl(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_lshr(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_rol(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_ror(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_zext(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_sext(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_slt(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_sle(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_comp(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_sdiv(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_srem(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_ashr(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_str_length(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_str_concat(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_str_contains(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_str_indexof(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_str_replace(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_str_substr(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_str_prefixof(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_str_suffixof(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_str_to_int(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_int_to_str(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_str_charat(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_array_select(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_array_store(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_array_value(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_div(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_pow(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_algebraic_constant(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_bv_tonatural(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...
        def walk_toint(
            self, formula: FNode, *, args: Sequence[R], **kwargs: Any
        ) -> R: ...


# EOC DagWalker

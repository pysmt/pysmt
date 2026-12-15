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

from typing import TYPE_CHECKING, Any

import pysmt
import pysmt.operators as op
import pysmt.walkers
from pysmt.exceptions import PysmtTypeError, PysmtValueError
from pysmt.walkers.generic import handles

if TYPE_CHECKING:
    from collections.abc import Sequence

    from pysmt.environment import Environment
    from pysmt.fnode import FNode


class FunctionInterpretation:
    """This class represents the interpretation of an uninterpreted
    function symbol and is intended to be used in substitutions.

    For example, let `phi` be the formula `phi = Equals(Function(f,
    [Int(2), Int(3)]), a)` where `a` is a Symbol of type INT and `f`
    is an uninterpreted function with two INT parameters that returns
    INT. A possible interpretation for `f` could be `f(x, y) = x + y`
    and a model for `a` could be `5`.

    To represent a model in pysmt we simply use a dict from symbols to
    constant values, but for interpretations we need a map from
    symbols to instances of FunctionInterpretation. Each instance of
    FunctionInterpretation represents the interpretation of a
    function.

    A FunctionInterpretation is represented as a list of symbols, each
    having the type corresponding to the parameter types of the
    function to be interpreted, plus a function body that is an
    expression that can only depend on the formal parameters. So to
    represent the interpretation `f(x, y) = x + y` we construct the
    instance as follows:

    ```
    x, y = Symbol('x', INT), Symbol('y', INT)
    FunctionInterpretation([x, y], Plus(x, y))
    ```
    """

    def __init__(
        self,
        formal_params: list[FNode],
        function_body: FNode,
        allow_free_vars: bool = False,
    ):
        """Constructor, taking in input the list of formal parameters and the
        function body.

        The parameter `allow_free_vars` is used to skip the check that
        the function body has no free variables other than formal
        parameter and is used in the SmtLib model-validation utility
        because functions with uninterpreted return value return
        special symbols (e.g. @val1) in SmtLib.
        """
        if any(not x.is_symbol() or not x.is_term() for x in formal_params):
            raise PysmtValueError(
                "Formal parameters of a function "
                "interpretation must be non-function symbols"
            )
        if not allow_free_vars and not function_body.get_free_variables().issubset(
            set(formal_params)
        ):
            raise PysmtValueError(
                "the body of a function interpretation cannot"
                " contain free variables other than formal "
                "parameters"
            )
        self.formal_params = list(formal_params)
        self.function_body = function_body

    def interpret(self, env: Environment, actual_params: list[FNode]) -> FNode:
        """Given a set of actual parameter, returns the 'value' of the
        function by substituting formal parameters with their actual
        values.
        """
        if len(actual_params) != len(self.formal_params):
            raise ValueError(
                "The number of actual parameters does not match "
                "with the number of formal parameters"
            )
        subs = dict(zip(self.formal_params, actual_params, strict=True))
        SubsClass = type(env.substituter)
        return SubsClass(env).substitute(self.function_body, subs)


class Substituter(pysmt.walkers.IdentityDagWalker):
    """Performs substitution of a set of terms within a formula.

    Let f be a formula ans subs be a map from formula to formula.
    Substitution returns a formula f' in which all occurrences of the
    keys of the map have been replaced by their value.

    There are a few considerations to take into account:
      - In which order to apply the substitution
      - How to deal with quantified subformulas

    The order in which we apply the substitutions gives raise to two
    different approaches: Most General Substitution and Most Specific
    Substitution. Lets consider the example:

      f = (a & b)
      subs = {a -> c, (c & b) -> d, (a & b) -> c}

    With the Most General Substitution (MGS) we obtain:
      f' = c
    with the Most Specific Substitution (MSS) we obtain:
      f' = d

    The default behavior before version 0.5 was MSS. However, this
    leads to unexpected results when dealing with literals, i.e.,
    substitutions in which both x and Not(x) appear, do not work as
    expected.  In case of doubt, it is recommended to issue two
    separate calls to the substitution procedure.
    """

    def __init__(self, env: Environment):
        pysmt.walkers.IdentityDagWalker.__init__(
            self, env=env, invalidate_memoization=True
        )
        self.manager = self.env.formula_manager
        if self.__class__ == Substituter:
            raise NotImplementedError(
                "Cannot instantiate abstract Substituter class directly. "
                "Use MSSubstituter or MGSubstituter instead."
            )

    def _get_key(self, formula: FNode, **kwargs) -> FNode:
        return formula

    def _push_with_children_to_stack(self, formula: FNode, **kwargs):
        """Add children to the stack."""

        # Deal with quantifiers
        if formula.is_quantifier():
            # 1. We create a new substitution in which we remove the
            #    bound variables from the substitution map
            substitutions = kwargs["substitutions"]
            get_free_vars = self.env.fvo.get_free_variables
            # If at least one bound variable is in the cone of k,
            # we do not consider this substitution in the body of
            # the quantifier.
            new_subs = {
                k: v
                for k, v in substitutions.items()
                if all(m not in formula.quantifier_vars() for m in get_free_vars(k))
            }

            # 2. We rename the bound variables that would capture a free
            #    variable of the terms being inserted
            renaming = self._get_renaming(formula, new_subs)
            body = formula.arg(0)
            if renaming:
                body = self.__class__(self.env).substitute(body, subs=renaming)

            # 3. We apply the substitution on the quantifier body with
            #    the new 'reduced' map
            sub = self.__class__(self.env)
            res_formula = sub.substitute(
                body,
                subs=new_subs,
                interpretations=kwargs.get("interpretations"),
            )

            # 4. We undo the renamings that turned out to be unnecessary,
            #    since _get_renaming over-approximates the inserted terms
            res_vars = get_free_vars(res_formula)
            undo = {f: v for v, f in renaming.items() if v not in res_vars}
            if undo:
                res_formula = self.__class__(self.env).substitute(
                    res_formula, subs=undo
                )
            renaming = {v: f for v, f in renaming.items() if f not in undo}
            renamed = formula
            if renaming:
                mk_quantifier = (
                    self.mgr.ForAll if formula.is_forall() else self.mgr.Exists
                )
                renamed = mk_quantifier(
                    [renaming.get(v, v) for v in formula.quantifier_vars()],
                    res_formula,
                )

            # 5. We invoke the relevant function (walk_exists or
            #    walk_forall) to compute the substitution
            res = self.__class__.super(self, renamed, args=[res_formula], **kwargs)

            # 6. We memoize the result
            key = self._get_key(formula, **kwargs)
            self.memoization[key] = res
        else:
            pysmt.walkers.IdentityDagWalker._push_with_children_to_stack(
                self, formula, **kwargs
            )

    def _get_renaming(
        self, formula: FNode, substitutions: dict[FNode, FNode]
    ) -> dict[FNode, FNode]:
        """Maps the bound variables of formula to fresh symbols, if needed.

        A bound variable is renamed if it occurs free in a term that
        the substitutions can insert in the body of the quantifier.
        """
        get_free_vars = self.env.fvo.get_free_variables
        reachable = set(get_free_vars(formula.arg(0)))
        inserted: set[FNode] = set()
        pending = {
            k: (get_free_vars(k), get_free_vars(v)) for k, v in substitutions.items()
        }
        # A replacement can enable other ones (in MSSubstituter)
        while applicable := [k for k, (fv, _) in pending.items() if fv <= reachable]:
            for k in applicable:
                inserted |= pending.pop(k)[1]
            reachable |= inserted
        return {
            v: self.mgr.FreshSymbol(v.symbol_type())
            for v in formula.quantifier_vars()
            if v in inserted
        }

    def substitute(
        self,
        formula: FNode,
        subs: dict[FNode, FNode] | None = None,
        interpretations: dict[FNode, FunctionInterpretation] | None = None,
    ) -> FNode:
        """Replaces any subformula in formula with the definition in subs (if
        any) and interprets function symbols with the interpretations
        in `interpretations`

        For example, let `phi` be the formula `phi = Equals(Function(f,
        [Int(2), Int(3)]), Plus(a, Int(1)))` where `a` is a Symbol of type INT and `f`
        is an uninterpreted function with two INT parameters that returns
        INT.

        Examples:

        - Basic substitution:
        `self.substitute(phi, {a: Int(5)})`
        will give `Equals(Function(f, [Int(2), Int(3)]), Plus(Int(5), Int(1)))`

        - Interpretation:
        ```
        x, y = Symbol('x', INT), Symbol('y', INT)
        i = FunctionInterpretation([x, y], Plus(x, y))
        self.substitute(phi, interpretations={f:i})
        ```
        will give `Equals(Int(5), Plus(a, Int(1)))`

        - Term substitution
        `self.substitute(phi, {Plus(a, Int(1)): Int(5)})`
        will give `Equals(Function(f, [Int(2), Int(3)]), Int(6))`
        """

        # Check that formula is a term
        if not formula.is_term():
            raise PysmtTypeError("substitute() can only be used on terms.")

        if subs is None:
            subs = {}
        if interpretations is None:
            interpretations = {}

        for i, (k, v) in enumerate(subs.items()):
            # Check that substitutions are terms
            if not k.is_term():
                raise PysmtTypeError(
                    "Only terms should be provided as substitutions."
                    + f" Non-term '{k}' found."
                )
            if not v.is_term():
                raise PysmtTypeError(
                    "Only terms should be provided as substitutions."
                    + f" Non-term '{v}' found."
                )
            # Check that substitutions belong to the current formula manager
            if k not in self.manager:
                raise PysmtTypeError(f"Key {i} does not belong to the Formula Manager.")
            if v not in self.manager:
                raise PysmtTypeError(
                    f"Value {i} does not belong to the Formula Manager."
                )

        for i, (k, f) in enumerate(interpretations.items()):
            # Check that interpretations are terms
            if not k.is_symbol() or k.is_term():
                raise PysmtTypeError(
                    "Only function symbols should be provided as interpretation"
                    f" keys. Non-function '{k}' found."
                )
            if not isinstance(f, FunctionInterpretation):
                raise PysmtTypeError(
                    "Only FunctionInterpretation objects should be provided as "
                    f"interpretation values. Object '{f}' of type {type(f)} "
                    "found."
                )
            # Check that interpretations belong to the current formula manager
            if k not in self.manager:
                raise PysmtTypeError(f"Key {i} does not belong to the Formula Manager.")

        res = self.walk(formula, substitutions=subs, interpretations=interpretations)
        return res

    def walk_function(self, formula: FNode, args: Sequence[FNode], **kwargs) -> FNode:
        f = formula.function_name()
        interpretations = kwargs["interpretations"]
        if f in interpretations:
            res = interpretations[f].interpret(self.env, args)
        else:
            res = pysmt.walkers.IdentityDagWalker.super(
                self, formula, args=args, **kwargs
            )
        return res


class MGSubstituter(Substituter):
    """Performs Most Generic Substitution.

    This is the default behavior since version 0.5
    """

    def __init__(self, env: Environment):
        Substituter.__init__(self, env=env)

    def _push_with_children_to_stack(self, formula: FNode, **kwargs):
        # A quantifier that is a key is replaced as a whole: its body is not visited
        substitutions = kwargs["substitutions"]
        if formula.is_quantifier() and formula in substitutions:
            self.memoization[self._get_key(formula, **kwargs)] = substitutions[formula]
        else:
            Substituter._push_with_children_to_stack(self, formula, **kwargs)

    @handles(set(op.ALL_TYPES) - op.QUANTIFIERS)
    def walk_identity_or_replace(
        self, formula: FNode, args: Sequence[Any | FNode], **kwargs
    ) -> FNode:
        """
        If the formula appears in the substitution, return the substitution.
        Otherwise, rebuild the formula by calling the IdentityWalker.
        """
        substitutions = kwargs["substitutions"]
        res = substitutions.get(formula, None)
        if res is None:
            res = Substituter.super(self, formula, args=args, **kwargs)
        return res

    def walk_forall(self, formula: FNode, args: Sequence[FNode], **kwargs) -> FNode:
        substitutions = kwargs["substitutions"]
        res = substitutions.get(formula, None)
        if res is None:
            qvars = [
                pysmt.walkers.IdentityDagWalker.walk_symbol(self, v, args, **kwargs)
                for v in formula.quantifier_vars()
            ]
            res = self.mgr.ForAll(qvars, args[0])
        return res

    def walk_exists(self, formula: FNode, args: Sequence[FNode], **kwargs) -> FNode:
        substitutions = kwargs["substitutions"]
        res = substitutions.get(formula, None)
        if res is None:
            qvars = [
                pysmt.walkers.IdentityDagWalker.walk_symbol(self, v, args, **kwargs)
                for v in formula.quantifier_vars()
            ]
            res = self.mgr.Exists(qvars, args[0])
        return res


# EOC MGSubstituter


class MSSubstituter(Substituter):
    """Performs Most Specific Substitution.

    This was the default behavior before version 0.5
    """

    def __init__(self, env):
        Substituter.__init__(self, env=env)

    def substitute(self, formula, subs=None, interpretations=None):
        return Substituter.substitute(
            self, formula, subs, interpretations=interpretations
        )

    def _substitute(self, formula, substitutions):
        """Returns the substitution for formula, if one is defined, otherwise
        returns the formula unchanged.

        This is an helper function, to simplify the implementation of
        the walk_* functions.
        """
        return substitutions.get(formula, formula)

    @handles(set(op.ALL_TYPES) - op.QUANTIFIERS)
    def walk_replace(self, formula, args, **kwargs):
        new_f = Substituter.super(self, formula, args=args, **kwargs)
        return self._substitute(new_f, kwargs["substitutions"])

    def walk_forall(self, formula, args, **kwargs):
        substitutions = kwargs["substitutions"]
        qvars = [
            pysmt.walkers.IdentityDagWalker.walk_symbol(self, v, args, **kwargs)
            for v in formula.quantifier_vars()
        ]
        new_f = self.mgr.ForAll(qvars, args[0])
        return self._substitute(new_f, substitutions)

    def walk_exists(self, formula, args, **kwargs):
        substitutions = kwargs["substitutions"]
        qvars = [
            pysmt.walkers.IdentityDagWalker.walk_symbol(self, v, args, **kwargs)
            for v in formula.quantifier_vars()
        ]
        new_f = self.mgr.Exists(qvars, args[0])
        return self._substitute(new_f, substitutions)


# EOC MSSSubstituter

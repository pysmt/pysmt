"""assert_type checks of the public API, for mypy only.

pytest does not collect this file (its name does not start with test_), and
the checks are under TYPE_CHECKING, so that nothing runs if it is imported.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from fractions import Fraction

    from typing_extensions import assert_type  # noqa: TID251

    from pysmt.constants import ConstantValue
    from pysmt.fnode import FNode
    from pysmt.shortcuts import BVType, Solver, get_model
    from pysmt.simplifier import Simplifier
    from pysmt.solvers.solver import Model
    from pysmt.typing import PySMTType, _ArrayType, is_array_type, is_bv_type

    def check_walkers(f: FNode) -> None:
        assert_type(Simplifier().walk(f), FNode)
        assert_type(Simplifier().simplify(f), FNode)

    def check_solving(f: FNode, x: FNode) -> None:
        assert_type(get_model(f), Model | None)
        with Solver() as solver:
            solver.add_assertion(f)
            assert_type(solver.solve(), bool)
            assert_type(solver.get_value(x), FNode)
            assert_type(solver.get_py_value(x), ConstantValue)

    def check_constants(f: FNode) -> None:
        assert_type(f.constant_value(), ConstantValue)
        assert_type(f.bool_constant_value(), bool)
        assert_type(f.int_constant_value(), int)
        assert_type(f.real_constant_value(), Fraction)
        assert_type(f.string_constant_value(), str)
        assert_type(f.bv_unsigned_value(), int)

    def check_type_narrowing(t: PySMTType) -> None:
        assert_type(BVType(8).width, int)
        if is_bv_type(t):
            assert_type(t.width, int)
        if is_array_type(t):
            assert_type(t, _ArrayType)
            assert_type(t.elem_type, PySMTType)

    def check_infix(f: FNode) -> None:
        # assert_infix_enabled keeps the signature of the decorated method
        assert_type(f.Ite(f, f), FNode)
        assert_type(f + 1, FNode)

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

import importlib

from tests import TestCase, main

# The star import before __all__, minus the modules and typing helpers it leaked
SHORTCUTS_NAMES = [
    "Abs",
    "AllDifferent",
    "And",
    "Array",
    "ArrayType",
    "AtMostOne",
    "BOOL",
    "BV",
    "BVAShr",
    "BVAdd",
    "BVAnd",
    "BVComp",
    "BVConcat",
    "BVExtract",
    "BVLShl",
    "BVLShr",
    "BVMul",
    "BVNeg",
    "BVNot",
    "BVOne",
    "BVOr",
    "BVRol",
    "BVRor",
    "BVSDiv",
    "BVSExt",
    "BVSGE",
    "BVSGT",
    "BVSLE",
    "BVSLT",
    "BVSRem",
    "BVSub",
    "BVToNatural",
    "BVType",
    "BVUDiv",
    "BVUGE",
    "BVUGT",
    "BVULE",
    "BVULT",
    "BVURem",
    "BVXor",
    "BVZExt",
    "BVZero",
    "Bool",
    "Div",
    "Equals",
    "EqualsOrIff",
    "ExactlyOne",
    "Exists",
    "FALSE",
    "FNode",
    "ForAll",
    "Fraction",
    "FreshSymbol",
    "Function",
    "FunctionInterpretation",
    "FunctionType",
    "GE",
    "GT",
    "INT",
    "Iff",
    "Implies",
    "Int",
    "IntToStr",
    "Interpolator",
    "IsInt",
    "Ite",
    "LE",
    "LT",
    "Logic",
    "Max",
    "Min",
    "Minus",
    "Not",
    "NotEquals",
    "Optimizer",
    "Or",
    "Plus",
    "Portfolio",
    "Pow",
    "PySMTType",
    "QuantifierEliminator",
    "REAL",
    "Real",
    "SBV",
    "Select",
    "Solver",
    "Store",
    "StrCharAt",
    "StrConcat",
    "StrContains",
    "StrIndexOf",
    "StrLength",
    "StrPrefixOf",
    "StrReplace",
    "StrSubstr",
    "StrSuffixOf",
    "StrToInt",
    "String",
    "Symbol",
    "TRUE",
    "Times",
    "ToInt",
    "ToReal",
    "Type",
    "UnsatCoreSolver",
    "Xor",
    "binary_interpolant",
    "get_atoms",
    "get_env",
    "get_formula_size",
    "get_free_variables",
    "get_implicant",
    "get_model",
    "get_type",
    "get_unsat_core",
    "is_sat",
    "is_unsat",
    "is_valid",
    "qelim",
    "read_configuration",
    "read_smtlib",
    "reset_env",
    "sequence_interpolant",
    "serialize",
    "simplify",
    "substitute",
    "to_smtlib",
    "write_configuration",
    "write_smtlib",
]


class TestExports(TestCase):
    def test_shortcuts_star_import(self):
        namespace: dict[str, object] = {}
        exec("from pysmt.shortcuts import *", namespace)
        exported = set(namespace) - {"__builtins__"}
        self.assertEqual(exported, set(SHORTCUTS_NAMES))

    def test_all_names_exist(self):
        for module_name in [
            "pysmt.shortcuts",
            "pysmt.walkers",
            "pysmt.solvers.solver",
            "pysmt.smtlib.parser",
            "pysmt.cmd.shell",
        ]:
            module = importlib.import_module(module_name)
            for name in module.__all__:
                self.assertTrue(hasattr(module, name), f"{module_name}.{name}")


if __name__ == "__main__":
    main()

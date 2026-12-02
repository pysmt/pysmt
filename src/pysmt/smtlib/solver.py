# Copyright 2014 Andrea Micheli and Marco Gario
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

from __future__ import annotations

import time
from io import TextIOWrapper
from subprocess import PIPE, Popen
from typing import TYPE_CHECKING

import pysmt.smtlib.commands as smtcmd
from pysmt.decorators import clear_pending_pop
from pysmt.exceptions import (
    PysmtValueError,
    SolverReturnedUnknownResultError,
    UnknownSolverAnswerError,
)
from pysmt.smtlib.parser import SmtLibParser
from pysmt.smtlib.script import SmtLibCommand
from pysmt.solvers.eager import EagerModel
from pysmt.solvers.solver import Solver, SolverOptions
from pysmt.utils import assert_not_none, is_smtlib_symbol, smtlib_quote

if TYPE_CHECKING:
    from pysmt.fnode import FNode
    from pysmt.typing import _TypeDecl


class SmtLibOptions(SolverOptions):
    """Options for the SmtLib Solver.

    * debug_interaction: True, False
      Print the communication between pySMT and the wrapped executable
    """

    def __init__(self, **base_options):
        SolverOptions.__init__(self, **base_options)
        if self.unsat_cores_mode is not None:
            raise PysmtValueError("'unsat_cores_mode' option not supported.")
        self.debug_interaction = False

        if "debug_interaction" in self.solver_options:
            self.debug_interaction = self.solver_options["debug_interaction"]
            del self.solver_options["debug_interaction"]

    def __call__(self, solver):
        # These options are needed for the wrapper to work
        solver.set_option(":print-success", "true")
        solver.set_option(":diagnostic-output-channel", '"stdout"')

        if self.generate_models:
            solver.set_option(":produce-models", "true")
        else:
            solver.set_option(":produce-models", "false")

        if self.random_seed is not None:
            solver.set_option(":random-seed", str(self.random_seed))

        for k, v in self.solver_options.items():
            if k in (":print-success", "diagnostic-output-channel"):
                raise PysmtValueError(f"Cannot override {k}.")
            solver.set_option(k, str(v))


# EOC SmtLibOptions


class SmtLibSolver(
    Solver
):  # TODO this class is defined twice in pysmt. Here and in solvers.smtlib.py
    """Wrapper for using a solver via textual SMT-LIB interface.

    The solver is launched in a subprocess using args as arguments of
    the executable. Interaction with the solver occurs via pipe.
    """

    OptionsClass = SmtLibOptions
    options: SmtLibOptions

    def __init__(self, args, environment, logic, LOGICS=None, **options):
        Solver.__init__(self, environment, logic=logic, **options)
        self.to = self.environment.typeso
        if LOGICS is not None:
            self.LOGICS = LOGICS
        self.args = args
        self.declared_vars: list[set[FNode]] = [set()]
        self.declared_sorts: list[set[_TypeDecl]] = [set()]
        # Unquoted solver-side names; never shrinks so names are never reused
        self.solver_names: dict[FNode, str] = {}
        self.taken_names: set[str] = set()
        self.renamed: dict[str, FNode] = {}
        self.renamed_count = 0
        self.solver = Popen(args, stdout=PIPE, stderr=PIPE, stdin=PIPE, bufsize=-1)
        # Give time to the process to start-up
        time.sleep(0.01)
        self.parser = SmtLibParser(interactive=True)
        self.solver_stdin = TextIOWrapper(assert_not_none(self.solver.stdin))
        self.solver_stdout = TextIOWrapper(assert_not_none(self.solver.stdout))

        # Initialize solver
        self.options(self)
        self.set_logic(logic)

    def set_option(self, name, value):
        self._send_silent_command(SmtLibCommand(smtcmd.SET_OPTION, [name, value]))

    def set_logic(self, logic):
        self._send_silent_command(SmtLibCommand(smtcmd.SET_LOGIC, [logic]))

    def _debug(self, msg, *format_args):
        if self.options.debug_interaction:
            print(msg % format_args)

    def _symbol_name(self, symbol):
        """Returns the quoted name used for symbol in the solver, renaming
        symbols whose name is not valid SMT-LIB or is already taken."""
        name = self.solver_names.get(symbol)
        if name is None:
            name = symbol.symbol_name()
            if not is_smtlib_symbol(name) or name in self.taken_names:
                symbols = self.environment.formula_manager.symbols
                while True:
                    name = f"pysmt_renamed_{self.renamed_count}"
                    self.renamed_count += 1
                    if name not in self.taken_names and name not in symbols:
                        break
                self.renamed[name] = symbol
            self.solver_names[symbol] = name
            self.taken_names.add(name)
        return smtlib_quote(name)

    def _send_command(self, cmd):
        """Sends a command to the STDIN pipe."""
        self._debug(
            "Sending: %s", cmd.serialize_to_string(symbol_name=self._symbol_name)
        )
        cmd.serialize(self.solver_stdin, daggify=True, symbol_name=self._symbol_name)
        self.solver_stdin.write("\n")
        self.solver_stdin.flush()

    def _send_silent_command(self, cmd):
        """Sends a command to the STDIN pipe and awaits for acknowledgment."""
        self._send_command(cmd)
        self._check_success()

    def _get_answer(self):
        """Reads a line from STDOUT pipe"""
        res = self.solver_stdout.readline().strip()
        self._debug("Read: %s", res)
        return res

    def _get_value_answer(self):
        """Reads and parses an assignment from the STDOUT pipe"""
        lst = self.parser.get_assignment_list(self.solver_stdout, symbols=self.renamed)
        self._debug("Read: %s", lst)
        return lst

    def _declare_sort(self, sort):
        cmd = SmtLibCommand(smtcmd.DECLARE_SORT, [sort])
        self._send_silent_command(cmd)
        self.declared_sorts[-1].add(sort)

    def _declare_variable(self, symbol):
        cmd = SmtLibCommand(smtcmd.DECLARE_FUN, [symbol])
        self._send_silent_command(cmd)
        self.declared_vars[-1].add(symbol)

    def _check_success(self):
        res = self._get_answer()
        if res != "success":
            raise UnknownSolverAnswerError(f"Solver returned: '{res}'")

    @clear_pending_pop
    def solve(self, assumptions=None):
        assert assumptions is None
        self._send_command(SmtLibCommand(smtcmd.CHECK_SAT, []))
        ans = self._get_answer()
        if ans == "sat":
            return True
        elif ans == "unsat":
            return False
        elif ans == "unknown":
            raise SolverReturnedUnknownResultError
        else:
            raise UnknownSolverAnswerError("Solver returned: " + ans)

    @clear_pending_pop
    def reset_assertions(self):
        self._send_silent_command(SmtLibCommand(smtcmd.RESET_ASSERTIONS, []))
        return

    @clear_pending_pop
    def add_assertion(self, formula, named=None):
        # This is needed because Z3 (and possibly other solvers) incorrectly
        # recognize N * M * x as a non-linear term
        formula = self.environment.simplifier.simplify(formula)
        # Declare the sort declarations, since parametric sorts are instantiated
        decls = {s.decl for s in self.to.get_types(formula, custom_only=True)}
        for d in decls:
            if all(d not in ds for ds in self.declared_sorts):
                self._declare_sort(d)
        deps = self.environment.fvo.get_free_variables(formula)
        for v in deps:
            if all(v not in dv for dv in self.declared_vars):
                self._declare_variable(v)
        self._send_silent_command(SmtLibCommand(smtcmd.ASSERT, [formula]))

    @clear_pending_pop
    def push(self, levels=1):
        self.declared_vars.append(set())
        self.declared_sorts.append(set())
        self._send_silent_command(SmtLibCommand(smtcmd.PUSH, [levels]))

    @clear_pending_pop
    def pop(self, levels=1):
        self.declared_vars.pop()
        self.declared_sorts.pop()
        self._send_silent_command(SmtLibCommand(smtcmd.POP, [levels]))

    def get_value(self, item):
        self._send_command(SmtLibCommand(smtcmd.GET_VALUE, [item]))
        lst = self._get_value_answer()
        assert len(lst) == 1
        assert len(lst[0]) == 2
        return lst[0][1]

    def print_model(self, name_filter=None):
        if name_filter is not None:
            raise NotImplementedError
        for v in self.declared_vars:
            print(f"{v} = {self.get_value(v)}")

    def get_model(self):
        assignment = {}
        for s in self.declared_vars[-1]:
            if s.is_term():
                v = self.get_value(s)
                assignment[s] = v
        return EagerModel(assignment=assignment, environment=self.environment)

    def _exit(self):
        self._send_command(SmtLibCommand(smtcmd.EXIT, []))
        self.solver_stdin.close()
        self.solver_stdout.close()
        assert_not_none(self.solver.stderr).close()
        self.solver.terminate()
        return

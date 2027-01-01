Change Log
==========

0.11.0: unreleased
------------------

**Backwards Incompatible Changes**:

The following changes affect users upgrading from 0.10:

* Python 3.10 or later is now required (#863).

* ``pysmt.VERSION`` has been removed. Use ``pysmt.__version__``, which
  is now read from the installed package metadata (#863).

* The CVC4 solver has been removed, since CVC4 is archived upstream.
  Use cvc5 instead (#864).

* ``pysmt.test`` (the test helpers and the test suite) is no longer
  shipped in the package. The sources now use the ``src/`` layout and
  the tests live in the top-level ``tests/`` directory of the
  repository (#865).

* ``pysmt-install`` installs the solvers with pip into the Python
  interpreter running it, or with ``uv pip`` when pip is not available.
  Z3, cvc5, Boolector and CUDD are installed as regular packages that
  pip can upgrade or uninstall. The options ``--bindings-path``,
  ``--env`` and ``--powershell`` have been removed. Use ``--target DIR``
  to install the solvers into a directory of your choice. ``--install-path``
  is only used to download and build MathSAT, OptiMathSAT, Yices and
  PicoSAT (#867).

* ``pysmt-install`` no longer reads ``PYSMT_INSTALL_MIRROR``, since the
  CI caches the downloads (#870).

* The ``install.py`` script in the sources has been removed. Use
  ``pysmt-install`` or ``python -m pysmt install`` (#863).

* pySMT no longer depends on setuptools. Install it explicitly if your
  code needs it (#867).

* The ``LOGICS`` class attributes that were lists (in the Boolector,
  PicoSAT and BDD solvers and in several quantifier eliminators and
  interpolators) are now tuples. Code that appends to them or
  concatenates them with a list needs to use tuples (#873).

* Development builds on PyPI are now numbered by the total number of
  commits (e.g., ``0.11.0.dev2047``) instead of the number of commits
  since the last tag (#863).

* The SMT-LIB printers raise ``PysmtValueError`` for symbol names that
  contain ``|``, ``\`` or non-printable characters, instead of producing
  invalid escaped output. ``SmtLibSolver`` renames such symbols
  transparently. The SMT-LIB parser no longer accepts ``\`` inside
  quoted symbols. ``pysmt.utils.quote`` has been replaced by
  ``pysmt.utils.smtlib_quote`` and by a quote function used only by the
  HR printer, which no longer escapes (#885).

* Custom sort names (``Type`` and ``PartialType``) that cannot be
  written as SMT-LIB 2.6 symbols (containing ``|``, ``\`` or
  non-printable characters) raise ``PysmtValueError`` when the sort is
  created. Valid sort names are quoted with ``|...|`` when needed in
  SMT-LIB output (#899).

**General**:

* Packaging moved from ``setup.py`` to ``pyproject.toml`` with hatchling;
  the development environment is managed with uv and common tasks with
  just (#863).

* ``pysmt-install`` no longer prints a setuptools deprecation warning, and
  its confirmation prompt accepts ``y`` and ``yes`` in any case (#867).

* The code is linted and formatted with ruff, and pre-commit hooks run
  the linter and the type checker before each commit (#866).

* The code uses the Python 3.10 syntax enforced by the ruff ``UP``
  rules, e.g., ``list[int]`` and ``int | None`` in annotations and
  f-strings instead of ``%``-formatting (#873).

* The ruff ``B`` (flake8-bugbear) rules are enabled (#873). Exceptions
  raised while handling another exception are now chained with
  ``from``, so tracebacks show the original error as the direct cause
  (or hide it, where it only repeats the new message). Warnings issued
  by pySMT report the calling function as their location (for the
  ``shortcuts`` functions, the user's call) instead of the ``warn``
  call. Internal ``zip`` calls over sequences that must have the same
  length raise ``ValueError`` on a mismatch instead of truncating.

* The ruff ``C4`` (flake8-comprehensions) rules are enabled, so the code
  uses literals and comprehensions instead of ``set``, ``dict``,
  ``list`` and ``tuple`` calls where possible (#873).

* The ruff ``PIE`` (flake8-pie) rules are enabled, so the code has no
  redundant ``pass`` statements or ``range`` start arguments (#873).

* The ruff ``PERF`` (Perflint) rules are enabled, so the code builds
  lists and dicts with comprehensions and ``extend`` instead of adding
  one element per loop iteration (#873).

* The ruff ``SIM`` (flake8-simplify) rules are enabled, so the code
  merges nested ``if`` and ``with`` statements and ``if`` branches with
  the same body, and opens files with context managers (#873).

* The ruff ``RUF`` (Ruff-specific) rules are enabled, so the code uses
  conversion flags instead of ``str`` and ``repr`` calls in f-strings,
  unpacking instead of list and tuple concatenation, and tuples instead
  of mutable lists for class-level constants such as ``LOGICS`` (#873).

* CI: the GitHub Actions workflows are split into ``ci-pr.yml`` (PRs),
  ``build-and-release.yml`` (master and tags) and the reusable
  ``test.yml``, and use uv and just instead of the ``ci/*.sh`` scripts.
  ``just install-solver NAME`` installs and checks a solver as the CI
  does. The solvers are tested with Python 3.14, and Python 3.10 to 3.13
  without solvers. The ``z3_wrap`` and ``msat_wrap`` jobs install the
  Z3 and MathSAT executables again, so the tests of the generic SMT-LIB
  wrapper are no longer skipped. Pushing a ``v*`` tag publishes the
  release to PyPI and creates the GitHub release, while master only
  publishes ``.devN`` builds (#870).

* CI: a weekly ``bump-solvers`` workflow opens a pull request that bumps
  the PyPI-backed solver pins of ``pysmt-install`` and lists newer
  MathSAT, OptiMathSAT, Yices and PicoSAT releases. ``just solver-updates``
  prints the same report locally (#871).

* pySMT ships its type information (``py.typed``), so type checkers use
  the annotations of the installed package. The public API
  (``pysmt.shortcuts``, ``pysmt.fnode``, ``pysmt.formula``,
  ``pysmt.typing``, ``pysmt.environment``, ``pysmt.exceptions`` and
  ``pysmt.solvers.solver``) is checked with mypy in strict mode.
  ``DagWalker`` is generic in the result of the walk (e.g.
  ``Simplifier`` is a ``DagWalker[FNode]``). ``pysmt.typing`` has the
  functions ``is_bool_type``, ``is_int_type``, ``is_real_type``,
  ``is_string_type``, ``is_bv_type``, ``is_array_type`` and
  ``is_function_type``, which narrow a ``PySMTType`` to its class, so
  that type checkers accept ``t.width`` after ``is_bv_type(t)`` (#804),
  and ``BVType`` and ``ArrayType`` return the concrete classes.
  ``FNode`` has the accessors ``bool_constant_value``,
  ``int_constant_value``, ``real_constant_value`` and
  ``string_constant_value``, and ``pysmt.constants.ConstantValue`` is
  the type of the values returned by ``constant_value()`` and
  ``get_py_value()``. ``from pysmt.shortcuts import *`` no longer
  imports the modules and typing helpers that it exposed by accident
  (``os``, ``types``, ``config``, ``warnings``, ``pysmt``, ``Any``,
  ``Optional``, ``Iterable``, ``Sequence`` and ``TYPE_CHECKING``).
  ``just verifytypes`` checks the type completeness reported by
  ``pyright --verifytypes`` (#780).

**Solvers**:

* cvc5 upgraded to 1.5.0 (#867, #914). The wrapper builds terms and sorts
  through a ``cvc5.TermManager``, since cvc5 1.5 removed the
  no-argument ``cvc5.Solver()`` constructor (#914).

* Z3 upgraded to 5.4.1. The Z3 SMT-LIB parser now also accepts ``**``,
  which Z3 5.4.0 and later print for the power operator (#867).

* Boolector upgraded to 3.2.4 and installed from the ``pyboolector`` wheels
  on PyPI instead of being built from source. PyPI has no Windows wheels,
  so on Windows pip builds it from the source distribution (#867).

* Yices upgraded to 2.8.0 with version 1.1.6 of its Python API.
  ``pysmt-install --yices`` downloads SRI's prebuilt ``libyices`` on
  Linux x86_64 and macOS, so it no longer needs a compiler there, and
  builds it from source on other platforms. The library is copied next
  to the ``yices`` Python API, and pySMT loads it from there when no
  system ``libyices`` is found, instead of patching ``yices_api.py``. If
  ``libyices`` cannot be loaded, Yices is reported as not available
  instead of raising an error (#868).

* MathSAT upgraded to 5.6.20 (#869).

* ``pysmt-install`` builds and installs the MathSAT and OptiMathSAT
  Python bindings with pip (or ``uv pip``) from the ``python/`` directory
  of the release archive, instead of running ``setup.py build_ext`` and
  copying the files. The bindings are installed as the ``mathsat`` and
  ``optimathsat`` packages, whose version is the solver version, so
  ``pip uninstall mathsat`` removes them and ``--check`` reads their
  version from the package metadata (#869).

* BDD: upgraded to repycudd 3.1.0, the first release on PyPI, which has
  wheels for Linux (x86_64 and aarch64), macOS (x86_64 and arm64) and
  Windows (x86_64). ``pysmt-install --bdd`` installs the wheel, so it no
  longer needs a compiler or swig, and works on Windows without the
  Microsoft C++ Build Tools. The CI now also tests BDD on macOS (#872,
  fixes #856).

**Bugfix**:

* cvc5: conversions of terms over custom sorts use the same cvc5 uninterpreted
  sort for each custom type instead of creating a new one on every conversion,
  which made function applications over custom sorts fail (#917).

* ``SmtLibScript`` serializes ``declare-const`` commands as
  ``(declare-const x Int)`` instead of ``(declare-const x () Int)`` (#736).

* cvc5: the ``arrays-exp`` option is now enabled only for logics with
  constant arrays. It slowed down every other logic (a QF_LRA benchmark
  went from 2 s to 22 s with cvc5 1.3.3) and made cvc5 1.4 hang (#880).

* ``examples/parallel.py`` and ``examples/portfolio.py`` start their
  worker processes only when run as scripts. Python 3.14 starts the
  workers with ``forkserver`` on Linux, which re-imports the example,
  so they failed (#870).

* Setting ``use_infix_notation`` to ``false`` in a configuration file
  now disables infix notation. It used to enable it (#873).

* The SMT-LIB printers write integer division (``Div`` over ``Int``
  arguments) as ``div`` instead of ``/``, which is defined only on
  Reals. The output used to be ill-sorted and rejected by other
  SMT-LIB tools (#838).

* The SMT-LIB parser gives priority to a declared symbol over a built-in
  operator with the same name, so a function such as ``|<->|`` is parsed as
  declared instead of being treated as ``<->`` (#701).

* The CNF conversion returns an unsatisfiable CNF when all the literals
  of a clause are ``FALSE``. The clause used to be dropped, so ``cnf()``
  could turn an unsatisfiable formula into a satisfiable one (#910).

* ``simplify()`` computes the division of integer constants exactly. It
  used floats, which gave wrong results above 2**53 and raised
  ``OverflowError`` for very large numerators (#911).

* ``Pow()`` and ``simplify()`` compute powers of constants exactly and as
  Reals. Negative powers of integers and roots used floats, so
  ``3 ^ -1 * 3 = 1`` became ``FALSE``. Powers without a rational value,
  such as ``2 ^ 1/2`` or ``0 ^ -1``, are not simplified; the latter raised
  ``ZeroDivisionError`` (#928).

* ``simplify()`` follows SMT-LIB for string constants with a negative
  index in ``str.at``, ``str.substr`` and ``str.indexof``, which was
  counted from the end of the string as in Python, and for signs, spaces
  and underscores in ``str.to_int``, which now gives -1 (#926).

* ``substitute()`` renames the bound variables of a quantifier that occur
  free in the inserted terms, instead of capturing them: replacing ``y``
  with ``x`` in ``Exists x. x != y`` used to give ``Exists x. x != x``
  (#774).

* The SMT-LIB logics ``BV``, ``UF``, ``UFBV`` and ``QF_LIRA`` are in
  ``pysmt.logics.LOGICS`` and ``SMTLIB2_LOGICS``, so ``get_logic()``,
  ``get_logic_by_name()``, ``Solver(logic=...)``, ``Portfolio`` and the
  solver configuration file accept them. The SMT-LIB parser keeps
  ``(set-logic ...)`` with these names instead of ignoring it with a
  warning and printing it back as ``(set-logic None)``. Under ``BV``,
  ``UF`` and ``UFBV`` it reads numerals as Reals, as under ``QF_BV`` and
  ``QF_UF``. Scripts generated from formulae use ``QF_LIRA`` instead of
  ``QF_UFLIRA``, and quantified bit-vector formulae no longer raise a
  warning about a non-standard logic (#811).

* ``UF`` is in ``PYSMT_LOGICS``: the logic detected for a quantified
  formula with only uninterpreted functions is ``UF`` (it was ``UFBV``),
  and ``Solver(logic="UF")`` uses ``UF`` (it used ``AUFLIA``) (#811).

* ``Solver.get_values()`` works again for Z3, MathSAT, cvc5, Yices and
  Boolector. Since 0.10.0 it raised ``RecursionError``, also for
  ``(get-value ...)`` in ``python -m pysmt shell`` (#904).

* The SMT-LIB parser rejects undeclared symbols instead of reading them as
  string constants (#915).

0.10.0: 2026-11-21 -- Optimization, type hints and upgraded solvers
---------------------------------------------------------------------

**Backwards Incompatible Changes**:

* Python 3.9 or later is now required (``python_requires=">=3.9"``).
  The CI tests Python 3.13.

* Instance-based walkers have been removed. ``Walker.functions`` no
  longer exists and ``Walker.set_function`` raises
  ``NotImplementedError``. Custom walkers must define ``walk_*``
  methods or use the ``@handles`` decorator. Dynamic walker functions
  (``add_dynamic_walker_function``) are now local to the environment
  where they are registered, and registering the same
  ``(nodetype, walker_class)`` pair twice in one environment fails an
  assertion (PR #849, supersedes #728, closes #410).

* ``get_unsat_core()`` now includes the assumptions passed to
  ``solve()`` (see Bugfix below). Code that relied on cores containing
  only assertions may see extra formulae (PR #680).

* Real constants are printed in SMT-LIB as ``(/ n.0 d.0)`` instead of
  ``(/ n d)``, so that stricter parsers read them as reals (PR #779,
  issue #778).

**General**:

* Optimization Modulo Theories: new ``pysmt.optimization`` package
  with a factory for optimizers, native optimizers for Z3 and
  OptiMathSAT, and two generic mixins that optimize with any
  incremental or assumption-based solver through a SAT-side loop
  (provided for MathSAT and Yices). Supports minimization,
  maximization, MinMax, MaxMin and MaxSMT goals, and lexicographic,
  Pareto and boxed multi-objective optimization (PR #439, tests in PR #793 by @Framba-Luca,
  boxed Z3 fix in PR #853).

* Type hints across the library, checked by mypy in CI (PR #813 by
  @Framba-Luca).

* Polarity-based CNF conversion (Plaisted and Greenbaum), and no more
  redundant labeling in the labeling CNF (PR #745 by @masinag, fixes
  #743 and #403).

* New ``ToInt`` and ``IsInt`` operators from the SMT-LIB Reals_Ints
  theory (``to_int`` and ``is_int``) (PR #836, fixes #835).

* New ``Abs`` shortcut, defined as ``Ite(x > 0, x, -x)`` (PR #797 by
  @aemartinez).

* The SMT-LIB parser accepts every left-associative,
  right-associative and chainable n-ary operator of the standard
  (PR #837, fixes #638, thanks @jhoenicke for reporting).

* ``minmax`` and ``maxmin`` SMT-LIB commands support the ``:id`` and
  ``:signed`` options (PR #832 by @lupodevelop).

* Symbols with an empty name (``||`` in SMT-LIB) are supported by all
  solvers when ``env.allow_empty_var_names`` is set (PR #848,
  supersedes #588).

* pySMT uses the environment passed to it instead of the global one
  in several places (PR #839, ports the correctness part of #700 by
  @enmag).

* Unsat cores are documented in the Getting Started guide, and the
  documentation snippets are run in CI (PR #854, fixes #851).

* Read the Docs configuration file (PR #775).

**Solvers**:

* Z3 upgraded to 5.1.0 (PR #808 by @Framba-Luca, PR #853).

* MathSAT upgraded to 5.6.16 (PR #827).

* cvc5 upgraded to 1.3.3 (PR #827). Constant arrays are supported, and the
  quantified array logics AUFLIRA, AUFLIA, AUFNIRA and ALIA are enabled
  in cvc5 and Z3 (PR #829 by @gianredondi, fixes #828). cvc5 is now
  tested on macOS (PR #841).

* CVC4: constant arrays are supported (PR #842, revives #546). CVC4 is
  no longer tested in CI (PR #789).

* MathSAT and OptiMathSAT support nonlinear integer and real
  arithmetic, including ``Pow`` and ``Div`` (PR #844).

* OptiMathSAT upgraded to 1.7.5 (PR #815 by @masinag, fixes #810).

* BDD: upgraded to repycudd 3.0.1, which bundles CUDD 3.0.0 in place of
  2.4.2 and builds with pip on Linux and 64-bit Windows.
  ``pysmt-install --bdd`` now works on Windows (it needs the Microsoft
  C++ Build Tools), and no longer needs ``make`` or a system SWIG on
  Linux. The repycudd API that pysmt uses is unchanged. Results that
  depend on CUDD's heuristics, such as BDD sizes after reordering, may
  differ (PR #845, PR #857, PR #858).

* Boolector builds with GCC 15 and CMake 4 (PR #800, PR #860).

* ``pysmt-install`` works when the Python interpreter or the install
  paths contain spaces, and ``setuptools`` is declared as a dependency
  because the installers import it at runtime (PR #855).

**Bugfix**:

* MathSAT segfaulted in ``get_unsat_core()`` after solving under a
  non-literal assumption, because reading the core popped the
  assumption level and left MathSAT's core with dangling terms. Z3 did
  not crash but reported an internal symbol in place of the
  assumption, and raised on a second core request. Both now report the
  assumption itself (PR #852).

* The assumptions passed to ``solve()`` were missing from the unsat
  core. ``get_unsat_core()`` now reports them alongside the
  assertions, in both the "all" and the "named" unsat cores mode.
  Assumptions carry no name, so they are *not* reported by
  ``get_named_unsat_core()``, which keeps returning only the
  assertions added via ``add_assertion(..., named=...)`` (PR #680).

* Boolector's ``get_unsat_core`` and ``get_named_unsat_core`` raised
  ``BoolectorException: 'exp' must be an assumption`` when solving
  under assumptions, and ``get_named_unsat_core`` could pair a name
  with the wrong assertion (PR #680).

* Boolector dropped the assumptions passed to ``solve()`` when they
  were given as an iterator rather than as a list (PR #680).

* The README listed Boolector as not supporting unsat cores; it does
  (PR #680).

* SMT-LIB model validation was wrong (PR #691, see
  SMT-COMP/postprocessors#10).

* Creating a node that already existed in the formula manager skipped
  type checking, so some ill-typed terms were accepted (PR #785 by
  @annabeks, fixes #784).

* The substituter did not handle function applications without
  interpretations (PR #768, fixes #767), and dropped interpretations
  inside quantifiers (PR #825 by @nafur).

* ``CNFizer`` raised on functions because of an undefined
  ``function_symbol`` (PR #803 by @Framba-Luca, fixes #801), and did
  not handle theory operations (PR #806 by @Framba-Luca, fixes #802).

* AllSMT with SMT atoms (not only Boolean variables) as important
  atoms failed to convert them in MathSAT (PR #756 by @masinag).

* The HR parser misparsed identifiers whose name starts with a keyword
  (PR #794).

* The SMT-LIB parser now parses value annotations containing ``:`` as
  keywords (PR #812 by @Framba-Luca, fixes #809).

* MathSAT quantifier elimination was not available by name even when
  installed (PR #821, fixes #819).

* n-ary bit-vector operations were converted incorrectly to Z3
  (PR #833, adapted from #772 by @nbailluet).

* The portfolio solver returned models that did not evaluate correctly
  with Z3 (PR #847 by @enmag, reported in #846).

* OMT weights and values were mishandled when ``gmpy2`` is installed
  (PR #850).

* The ackermannization test now uses a consistent logic (PR #732 by
  @marcogario, fixes #731).

**New Contributors**:

* @cespio made their first contribution in https://github.com/pysmt/pysmt/pull/722
* @annabeks made their first contribution in https://github.com/pysmt/pysmt/pull/785
* @Framba-Luca made their first contribution in https://github.com/pysmt/pysmt/pull/793
* @aemartinez made their first contribution in https://github.com/pysmt/pysmt/pull/797
* @gianredondi made their first contribution in https://github.com/pysmt/pysmt/pull/829
* @masinag made their first contribution in https://github.com/pysmt/pysmt/pull/815
* @lupodevelop made their first contribution in https://github.com/pysmt/pysmt/pull/832
* @nafur made their first contribution in https://github.com/pysmt/pysmt/pull/825

**Full Changelog**: https://github.com/pysmt/pysmt/compare/v0.9.6...v0.10.0


0.9.6: 2024-06-24 -- CVC5 and upgraded solvers
----------------------------------------------

**What's Changed**:

* Fixed issue #613 by @mikand in https://github.com/pysmt/pysmt/pull/710 - Thanks @ekiwi for reporting
* Fix missing file in Manifest by @marcogario in https://github.com/pysmt/pysmt/pull/718
* Upgrade MathSAT to 5.6.6 by @marcogario in https://github.com/pysmt/pysmt/pull/720
* CI: Avoid running on PR branch push by @marcogario in https://github.com/pysmt/pysmt/pull/721
* Upgrade MathSAT to 5.6.7 by @marcogario in https://github.com/pysmt/pysmt/pull/719
* Fix misspellings by @jayvdb in https://github.com/pysmt/pysmt/pull/724
* Upgrade Z3 to 4.8.17 by @marcogario in https://github.com/pysmt/pysmt/pull/723
* make FormulaContextualizer singleton in FormulaManager. by @enmag in https://github.com/pysmt/pysmt/pull/698
* README: Remove interpolants from Z3 by @marcogario in https://github.com/pysmt/pysmt/pull/727
* Parse logic str in Portfolio by @marcogario in https://github.com/pysmt/pysmt/pull/726
* Make sudoku.py Python3 compatible by @akumm2k in https://github.com/pysmt/pysmt/pull/734
* Fix the definition of BVXnor by @YikeZhou in https://github.com/pysmt/pysmt/pull/748
* Deterministic get_closer_logic by @marcogario in https://github.com/pysmt/pysmt/pull/733
* Grammar correction by @quantik-git in https://github.com/pysmt/pysmt/pull/750
* example/parallel.py: typo fix by @tias in https://github.com/pysmt/pysmt/pull/755
* Fix for pyximport by @marcogario in https://github.com/pysmt/pysmt/pull/766
* Remove deprecated distutils by @marcogario in https://github.com/pysmt/pysmt/pull/765
* Fixed removed imp module in Python 3.12 by @cybaol in https://github.com/pysmt/pysmt/pull/770
* [Boolector] Add support for const arrays and boolean indices/elements by @nbailluet in https://github.com/pysmt/pysmt/pull/771
* Update of all solvers  by @mikand in https://github.com/pysmt/pysmt/pull/761

**New Contributors**

* @jayvdb made their first contribution in https://github.com/pysmt/pysmt/pull/724
* @akumm2k made their first contribution in https://github.com/pysmt/pysmt/pull/734
* @YikeZhou made their first contribution in https://github.com/pysmt/pysmt/pull/748
* @quantik-git made their first contribution in https://github.com/pysmt/pysmt/pull/750
* @tias made their first contribution in https://github.com/pysmt/pysmt/pull/755
* @cybaol made their first contribution in https://github.com/pysmt/pysmt/pull/770
* @nbailluet made their first contribution in https://github.com/pysmt/pysmt/pull/771

**Full Changelog**: https://github.com/pysmt/pysmt/compare/v0.9.5...v0.9.6

0.9.5: 2022-05-28 -- 2 years of bugfixes
----------------------------------------

Intermediate release that collects 2 years of bugfixes and improvements.

Python 2 was deprecated in version 0.9.0, and this version removes the use of compatible code for that version.

**What's Changed**:

* Add support for boolean-typed array in the AtomsOracle by @mikand in https://github.com/pysmt/pysmt/pull/644
* Switched from nosetests to pytest by @mikand in https://github.com/pysmt/pysmt/pull/662
* Fixed a bug in yices quantifier support and added regression test by @mikand in https://github.com/pysmt/pysmt/pull/657
* Fix Boolector install script by @4tXJ7f in https://github.com/pysmt/pysmt/pull/656
* BUG: define UFNIA as logic with integer arithmetic by @johnyf in https://github.com/pysmt/pysmt/pull/659
* Handling of algebraic constants in simplify by @EnricoMagnago in https://github.com/pysmt/pysmt/pull/658
* Integer div by @EnricoMagnago in https://github.com/pysmt/pysmt/pull/667
* Fix CVC4 installation on macOS by @kammoh in https://github.com/pysmt/pysmt/pull/666
* Bug in times distributor by @EnricoMagnago in https://github.com/pysmt/pysmt/pull/671
* Fixed reset_assertion method for incremental-tracking solvers by @mikand in https://github.com/pysmt/pysmt/pull/672
* Minor Corrections by @mfarif in https://github.com/pysmt/pysmt/pull/673
* implement add_assertions method for solver. by @EnricoMagnago in https://github.com/pysmt/pysmt/pull/679
* Fix "get_model" when called from a generic solver (Fix #674) by @btwael in https://github.com/pysmt/pysmt/pull/675
* Remove six and python 2 compatibility code by @marcogario in https://github.com/pysmt/pysmt/pull/684
* Added fallback to Swig3 to address as much as possible issue #682 by @mikand in https://github.com/pysmt/pysmt/pull/685
* Fix to correctly pass logic to solvers started by Portfolio by @ekilmer in https://github.com/pysmt/pysmt/pull/683
* SmtLib model validation support by @mikand in https://github.com/pysmt/pysmt/pull/681
* Fix iss694 by @EnricoMagnago in https://github.com/pysmt/pysmt/pull/695
* Fixed CVC4 installer after upstream repository renaming by @mikand in https://github.com/pysmt/pysmt/pull/697
* Remove call to `FNode.substitute` in SmtLibExecutionCache by @EnricoMagnago in https://github.com/pysmt/pysmt/pull/699
* Added printing of annotations to smt lib printers by @agirardi-fbk in https://github.com/pysmt/pysmt/pull/703
* Integer div by @EnricoMagnago in https://github.com/pysmt/pysmt/pull/705
* Updated docker images to solve deprecation issue on azure pipelines by @mikand in https://github.com/pysmt/pysmt/pull/706
* Workaround to fix Z3 segfault by @mikand in https://github.com/pysmt/pysmt/pull/713
* Add possibility to use several BV operators as left associative by @agirardi-fbk in https://github.com/pysmt/pysmt/pull/714
* Fixed issue #613 by @mikand in https://github.com/pysmt/pysmt/pull/710

## New Contributors
* @4tXJ7f made their first contribution in https://github.com/pysmt/pysmt/pull/656
* @johnyf made their first contribution in https://github.com/pysmt/pysmt/pull/659
* @kammoh made their first contribution in https://github.com/pysmt/pysmt/pull/666
* @mfarif made their first contribution in https://github.com/pysmt/pysmt/pull/673
* @btwael made their first contribution in https://github.com/pysmt/pysmt/pull/675
* @ekilmer made their first contribution in https://github.com/pysmt/pysmt/pull/683
* @agirardi-fbk made their first contribution in https://github.com/pysmt/pysmt/pull/703

**Full Changelog**: https://github.com/pysmt/pysmt/compare/v0.9.0...v0.9.5

0.9.0: 2020-04-26 -- PySMT as module
------------------------------------

General:

* PySMT as module (PR #573): It is now possible to do
    python -m pysmt install

  and

    python -m pysmt shell

  while the tool pystm-install is still available, using the module syntax makes it easier to understand which version of python will be used, in case multiple interpreters co-exist.

* Added functions to obtain the symbols in SMTLIB script (PR #583)

* Python 2 is not supported anymore. While it might still work, we will not actively test for it anymore.

Solvers:

* Boolector: Incremental and Unsat cores support (PR #591, #567). Thanks **Makai Mann** for providing the patch.

* Picosat: Fixed a bug related to solver reset (PR #567)

* Boolector: Upgrade to 3.2.1

* MathSAT: Upgrade to 5.6.1

Bugfix:

* Collections.abc: fix deprecation warning (PR #574, PR #562). Thanks to **Liana Hadarean** and **Caleb Donovick**.

* PysmtSyntaxError: Fix missing message constructor (PR #576). Thanks to **Liana Hadarean** for providing a fix.

* Version: Static version in make_distrib.sh (PR #575)

* Fix simplifier StrIndexOf capitalization (PR #563). Thanks to **Makai Mann** for providing the patch.

* Sort the arguments of Times while simplifying (PR #561). Thanks to **Ahmed Irfan** for providing the patch.

* Fix bug in deque pop in smtlib/parser (PR #558). Thanks to **Sebastiano Mariani** for providing the patch.

* Function names quoted with `'` instead of `|` when seraializing to smt2 (PR #584). Thanks **Kevin Laeufer** for reporting this.

* Fix assertion tracking for boolector (PR #589). Thanks **Makai Mann** for providing the patch.

* Handle one-bit shifts in btor (PR #592) Thanks **Makai Mann** for providing the patch.

* Fix issue with bv conversion in Yices (PR #597). Thanks to `@nano-o` for reporting this.

* Fix Mathsat signature for BV_CONCAT (PR #598). Thanks **Makai Mann** for providing the patch.

* Support n-ary BVConcat (PR #621). Thanks to **Ridwan Shariffdeen** for reporting this.

* Fix a correctness issue when reading from SMT-LIB interface (Issue #616, #615, PR #619). Thanks to **Sergio Mover** for reporting this.

* Clear pending assertions in IncrementalTrackingSolver.assertions (PR #627). Thanks to **Enrico Magnago** for reporting this.

* Various documentation fixes. Thanks to **Matthew Fernandez**, **Guillem Francès**, and **Gianluca Redondi**.

* Disable multiprocessing in run_tests.sh script (PR #637). Thanks **Patrick Trentin** for reporting this.

0.8.0: 2019-01-27 -- Better Install and Great Community
-------------------------------------------------------

BACKWARDS INCOMPATIBLE CHANGES:

  Disabled support for interpolation in Z3, since this is not
  available anymore up-stream

Deprecation Warning:

This release is the **last** release to support Python 2.7.
Starting from 0.9.0 only Python 3+ will be supported.

General:

* Solver installation within site-package (PR #517). pysmt-install now
  installs the solvers within the site-package directory (by
  default). This makes it possible to work with virtual environments,
  and does not require anymore to export the Python path, greatly
  simplifying the installation process. Thanks to **Radomir
  Stevanovic** for contributing the patch.

* Simplify shared lib usage (PR #494): Modify z3 and msat installers
  in order to make their shared binary objects (libraries/dlls)
  auto-discoverable, without the need for setting
  LD_LIBRARY_PATH/PATH. Thanks to **Radomir Stevanovic** for
  contributing the patch.

* BV Simplification (PR #531): Multiple improvements on the
  simplification of BV expressions. Thanks to **Haozhong Zhang** for
  contributing the patch.

* Ackermannization (PR #515): Add support for Ackermannization in
  pysmt.rewritings. Thanks to **Yoni Zohar** for contributing the patch.

* FNode.bv_str: Multiple format for BV printing (PR #468)

* Examples (PR #507): Extend model_checking example with PDR. Thanks
  to **Cristian Mattarei** for contributing the patch.

* Docs: Tutorial on basic boolean solving (PR #535)

* Tests: Removed old warning and other clean-ups (PR #532, #512)

* Warnings (PR #497): Importing pysmt.shortcuts will only raise
  warnings within pySMT, instead of all warnings from external
  libraries.

* Examples (PR #541): Add example for the theory of Strings

* Top-Level Propagator (PR #544): Add a basic toplevel-propagation
  functionality to propagate definitions of the form: variable =
  constant, variable = variable, constant = constant .
  Thanks to **Ahmed Irfan** for providing this feature.

* Clean-up debug print from SMT parser (PR #543): Thanks to **Ahmed
  Irfan** for providing this patch.


Solvers:

* Yices: Upgrade to 2.6.0 (PR #509).

* Boolector: Upgrade to 3.0.1-pre (7f5d32) (PR #514)

* CVC4: Upgrade to 1.7-prerelease (PR #552)
  *Known issue*: Passing options to CVC4 fails sometimes.

* Z3: Upgrade to 4.8.4 (PR #550).
  Removed support for interpolation.
  *Known issue*: Some tests on use of tactics exhibit some random
  failures on Travis.

* Yices: Add support for OSX (PR #486). Thanks to **Varun Patro** for
  contributing the patch.

* SMTLIB Solver (PR #524): Add support for custom sorts in SMT-LIB
  interface. Thanks to **Yoni Zohar** for contributing the patch.

* MathSAT (PR #526): Add option to support preferred variables with
  polarity. Thanks to **Cristian Mattarei** for providing the patch.


Bugfix:

* SmtLib parser (PR #521): Fix StopIteration error. The error would
  make it impossible to use the parser with Python 3.7. The fix
  changes the structure of the parser, in order to separate cases in
  which we know that there is a token to consume (function consume)
  and when we want to consume a token only if available (function
  consume_maybe). Thanks to **@samuelkolb** and **Kangjing Huang** for
  reporting this.

* Boolector: Fixed bug in LShl and LShr conversion (PR #534)

* Z3 (PR #530, #528): Fixed race condition during context
  deletion. The race condition would cause pySMT to segfault on
  certain situations. Thanks to **Haozhong Zhang** for helping us
  reproduce the issue and to **@Johanvdberg** for reporting it.

* MathSAT (PR #518): Fix installation error on darwin. Thanks to
  **Lenny Truong** for contributing the patch.

* Fix declare-sort bug (PR #501). Thanks to **Yoni Zohar** for
  contributing the patch.

* Fix docstring for BVAShr (PR #503). Thanks to **Mathias Preiner**
  for contributing the patch.

* Fix yices compilation on OSX without AVX2 instruction (PR #491)

* Fix PysmtTypeError when reusing symbols in SMT-LIB define-fun (PR
  #502). Thanks to **Yoni Zohar** for contributing the patch.

* Fix doublequote escaping (PR #489). Thanks to **Lukas Dresel** for
  contributing the patch.

* Fix pySMT CLI for Python3 (PR #493). Thanks to **Radomir
  Stevanovic** for contributing the patch.


0.7.5: 2018-05-29 -- Strings and Cython Parser
----------------------------------------------

General:
* Strings Theory (#458)

  Add support for the theory of Strings as supported by CVC4.

  Direct solver support is limited to CVC4, but the SMT-LIB interface
  can be used to integrate with other solvers (e.g., Z3).

  This feature was largely implemented by **Suresh Goduguluru** and
  motivated by **Clark Barrett**.


* SMT-LIB Parser: Improved performance with Cython (PR #432)

  The SMT-LIB parser module is now compiled using Cython behind the
  scenes. By default pySMT will try to use the cython version but the
  behavior can be controlled via env variables::

    PYSMT_CYTHON=False # disable Cython
    PYSMT_CYTHON=True  # force Cython: Raises an error if cython or the
                       # SMT-LIB parser module are not available.
    unset PYSMT_CYTHON # defaults to Cython but silently falls back to
                       #pure-python version

  The API of ``pysmt.smtlib.parser`` does not change and preserves
  compatibility with previous versions.

  Benchmarking on parse_all.py shows: ::

    $ PYSMT_CYTHON=True python3.5 parse_all.py --count 500
    The mean execution time was 2.34 seconds
    The max execution time was 59.77 seconds

    $ PYSMT_CYTHON=False python3.5 parse_all.py --count 500
    The mean execution time was 3.39 seconds
    The max execution time was 85.46 seconds

* SMT-LIB Parser: Added Debugging Information (Line/Col number) (PR #430)

* pysmt-install: Simplified solver version check (PR #431)

* Extended infix notation to support:
  - Store and Select (PR #437)
  - NotEquals (PR #438)
  - EUF Function application (PR #445)

* Examples: Quantifier Elimination in LRA (PR #447)

* Sorts: Stronger type checking for composite sorts (PR #449)

* BvToNatural: Introduced new operator to convert bitvectors into
  natural numbers (PR #450)

* Examples: Theory Combination (PR #451)

* QE: Introduce new QE techniques based on Self-Substitution (PR #460)


Solvers:
* Z3: Upgrade to 4.5.1 dev (082936bca6fb) (PR #407)

* CVC4: Upgrade to 1.5 (PR #424)

* MathSAT: Upgrade to 5.5.1 (PR #453)

* MathSAT: Add Windows Support (PR #453)


Theories:
* Support for Theory of Strings (SMT-LIB + CVC4) (PR #458)


Bugfix:

* Z3: Conversion of top-level ITE (PR #433)

* Z3: Fixed exception handling (PR #473): Thanks to **Bradley Ellert**
  for reporting this.

* Detect BV type in Array and Function when using infix notation (PR #436)

* Support GMPY objects in BV construction (PR #441)

* SMT-LIB: Fixed parsing of #x BV constants (PR #443): Thanks to
  **@cdmcdonell** for reporting this.

* SMT-LIB: Remove trailing whitespace from bvrol and bvsext (PR #459)

* Fixed type-checking of Equals, LT and LE (PR #452)

* Examples: Revised Einstein example (PR #448): Thanks to **Saul
  Fuhrmann** for reporting the issue.

* Examples: Fixed indexing and simple path condition in MC example (PR
  454): Thanks to **Cristian Mattarei** for contributing this patch.

* Fixed installer for picosat to use HTTPS (PR #481)


0.7.0: 2017-08-12 -- Class Based Walkers and Sorts
--------------------------------------------------

BACKWARDS INCOMPATIBLE CHANGES:

* Removed option "quantified" in Solver (PR #377)

* Removed deprecated CNFizer.printer method (PR #359)

General:

* Class-Based Walkers (PR #359):

  Walkers behavior is now defined in the class definition.  Processing
  an AND node always calls walk_and. This makes it possible to
  subclass and override methods, but at the same time call the
  implementation of a super class, e.g.::

     def walk_and(...):
          return ParentWalker.walk_and(self, ....)

  The utility method Walker.super is provided to automatically handle the
  dispatch of a node to the correct walk_* function, e.g.,::

    def walk_bool_to_bool(...):
        return ParentWalker._super(self, ....)

  The method Walker.set_functions is deprecated, but kept for
  compatibility with old-style walkers. Using set_functions has the same
  effect as before. However, you cannot modify a subclass of a walker
  using set_functions. *You should not be using set_functions anymore!*

  The method Walker.set_handler is used to perform the same operation of
  set_function at the class level. The associated decorator @handles can
  be used to associate methods with nodetypes.

  These changes make it possible to extend the walkers from outside
  pySMT, without relying on hacks like the Dynamic Walker Factory
  (DWF). See examples/ltl.py for a detailed example.

* Introduce the support for custom sorts (PySMTTypes) (PR #375)

  Two new classes are introduced: _Type and PartialType

  PartialType is used to represent the concept of SMT-LIB "define-sort".
  The class _TypeDecl is used to represents a Type declaration, and
  as such cannot be used directly to instantiate a
  Symbol. This capture the semantics of declare-sort. A wrapper
  Type() is given to simplify its use, and making 0-arity sorts a
  special case. The following two statements are equivalent::

    Type("Colors")
    Type("Colors", 0)

  0-ary type are instantiated by default. For n-ary types, the type
  needs to be instantiated. This can be done with the method
  ``TypeManager.get_type_instance`` or by using infix notation (if
  enabled)::

    type_manager.get_type_instance(Type(Pair, 2), Int, Int))
    Type(Pair, 2)(Int, Int)

  Type declarations and Type instances are memoized in the
  environment, and suitable shortucts have been introduced.
  Logics definition has been extended with the field ``custom_types``
  to detect the use of custom types. *Note*: Due to the limited
  support of custom types by solvers, by default every SMT-LIB logic
  is defined with ``custom_types=False``.

* Add shortcuts.to_smtlib() to easily dump an SMT-LIB formula

* Add explicit support for BV and UFBV logics (PR #423): Thanks to
  **Alexey Ignatiev** for reporting this.


Solvers:

* PicoSAT: Upgrade to 965 (PR #425)

* Boolector: Upgrade to 2.4.1 (PR #422)

* CVC4: Fixed memory-leak (PR #419)

* Yices: Upgrade to 2.5.2 (PR #426)


Bugfix:

* Fixed assumption handling in the Boolector wrapper. Thanks to
  **Alexey Ignatiev** for contributing with this patch!

* Fix cyclic imports (PR #406). Thanks to **@rene-rex** for reporting
  this.

* Fixed SMT-LIB Script serialization to default to a daggified
  representation. (PR #418)

* Fixed SMT-LIB Parsing of declare-const . Thanks to
  **@ahmedirfan1983** for reporting this. (PR #429)

* Fixed logic detection when calling is_unsat (PR #428)



0.6.1: 2016-12-02 -- Portfolio and Coverage
-------------------------------------------

General:

* Portfolio Solver (PR #284):

  Created Portfolio class that uses multiprocessing to solve the
  problem using multiple solvers. get_value and get_model work after a
  SAT query. Other artifacts (unsat-core, interpolants) are not
  supported.
  Factory.is_* methods have been extended to include `portfolio`
  key-word, and exported as is_* shortcuts. The syntax becomes::

    is_sat(f, portfolio=["s1", "s2"])

* Coverage has been significantly improved, thus giving raise to some
  clean-up of the tests and minor bug fixes. Thanks to Coveralls.io
  for providing free coverage analysis. (PR #353, PR #358, PR #372)

* Introduce PysmtException, from which all exceptions must
  inherit. This also introduces hybrid exceptions that inherit both
  from the Standard Library and from PysmtException (i.e.,
  PysmtValueError). Thanks to **Alberto Griggio** for
  suggesting this change. (PR #365)

* Windows: Add support for installing Z3. Thanks to **Samuele
  Gallerani** for contributing this patch. (PR #385)

* Arrays: Improved efficiency of array_value_get (PR #357)

* Documentation: Thanks to the **Hacktoberfest** for sponsoring these
  activities:

  * Every function in shortcuts.py now has a docstring! Thanks to
    **Vijay Raghavan** for contributing this patch. (PR #363)

  * Contributing information has been moved to the official
    documentation and prettyfied! Thanks to **Jason Taylor Hodge** for
    contributing this patch. (PR #339)

  * Add link to Google Group in Readme.md . Thanks to @ankit01ojha for
    contributing this. (PR #345)

* smtlibscript_from_formula(): Allow the user to specify a custom
  logic. Thanks to **Alberto Griggio** for contributing this
  patch. (PR #360)

Solvers:

* MathSAT: Improve back-conversion performance by using MSAT_TAGS (PR #379)

* MathSAT: Add LIA support for Quantifier Elimination

* Removed: Solver.declare_variable and Solver.set_options (PR #369, PR #378)

Bugfix:

* CVC4:

  * Enforce BV Division by 0 to return a known value (0xFF) (PR #351)

  * Force absolute import of CVC4. Thanks to **Alexey Ignatiev**
    (@2sev) for reporting this issue. (PR #382)

* MathSAT: Thanks to **Alberto Griggio** for contributing these patches

  * Fix assertions about arity of BV sign/zero extend ops. (PR #350, PR #351)

  * Report the error message generated by MathSAT when raising a
    SolverReturnedUnknownResultError (PR #355)

* Enforce a single call to is_sat in non-incremental mode (PR
  #368). Thanks to @colinmorris for pointing out this issue.

* Clarified Installation section and added example of call to
  ```pysmt-install --env```.  Thanks to **Marco Roveri**
  (@marcoroveri) for pointing this out.

* SMT-LIB Parser:

  * Minor fixes highlighted by fuzzer (PR #376)

  * Fixed annotations parsing according to SMTLib rules (PR #374)

* pysmt-install: Gracefully fail if GIT is not installed (PR #390)
  Thanks to **Alberto Griggio** for reporting this.

* Removed dependency from internet connections when checking picosat
  version (PR #386)


0.6.0: 2016-10-09 -- GMPY2 and Goodbye Recursion
------------------------------------------------

BACKWARDS INCOMPATIBLE CHANGES:

* Integer, Fraction and Numerals are now defined in pysmt.constants
  (see below for details). The breaking changes are:

  * Users should use pysmt.constants.Fraction, if they want to
    guarantee that the same type is being used (different types are
    automatically converted);
  * Methods from pysmt.utils moved to pysmt.constants;
  * Numerals class was moved from pysmt.numeral (that does not exist
    anymore).


* Non-Recursive TreeWalker (PR #322)

  Modified TreeWalker to be non-recursive. The algorithm works by
  keeping an explicit stack of the walking functions **that are now
  required to be generators**. See pysmt.printer.HRPrinter for an
  example. This removes the last piece of recursion in pySMT !


* Times is now an n-ary operator (Issue #297 / PR #304)

  Functions operating on the args of Times (e.g., rewritings) should
  be adjusted accordingly.


* Simplified module pysmt.parsing into a unique file (PR #301)

  The pysmt.parsing module was originally divided in two files:
  pratt.py and parser.py. These files were removed and the parser
  combined into a unique parsing.py file. Code importing those modules
  directly needs to be updated.


* Use solver_options to specify solver-dependent options (PR #338):

  * MathSAT5Solver option 'debugFile' has been removed. Use the
    solver option: "debug_api_call_trace_filename".

  * BddSolver used to have the options as keyword
    arguments (static_ordering, dynamic_reordering etc). This is not
    supported anymore.


* Removed deprecated methods (PR #332):

  * FNode.get_dependencies (use FNode.get_free_variables)
  * FNode.get_sons (use FNode.get_args)
  * FNode.is_boolean_operator (use FNode.is_bool_op)
  * pysmt.test.skipIfNoSolverAvailable
  * pysmt.randomizer (not used and broken)



General:

* Support for GMPY2 to represent Fractions (PR #309).

  Usage of GMPY2 can be controlled by setting the env variable
  PYSMT_GMPY to True or False. By default, pySMT tries to use GMPY2 if
  installed, and fallbacks on Python's Fraction otherwise.


* Constants module: pysmt.constants (PR #309)

  This module provides an abstraction for constants Integer and
  Fraction, supporting different ways of representing them
  internally. Additionally, this module provides several utility
  methods:

    * is_pysmt_fraction
    * is_pysmt_integer
    * is_python_integer
    * is_python_rational
    * is_python_boolean

  Conversion can be achieved via:

    * pysmt_fraction_from_rational
    * pysmt_integer_from_integer
    * to_python_integer (handle long/int py2/py3 mismatch)


* Add Version information (Issue #299 / PR #303)

  * pysmt.VERSION : A tuple containing the version information
  * pysmt.__version__ : String representation of VERSION (following PEP 440)
  * pysmt.git_version : A simple function that returns the version including git information.

  install.py (pysmt-install) and shell.py gain a new --version option that
  uses git_version to display the version information.


* Shortcuts: read_smtlib() and write_smtlib()

* Docs: Completely Revised the documentation (PR #294)

* Rewritings: TimesDistributor (PR #302)

  Perform distributivity on an N-ary Times across addition and
  subtraction.


* SizeOracle: Add MEASURE_BOOL_DAG measure (PR #319)

  Measure the Boolean size of the formula. This is equivalent to
  replacing every theory expression with a fresh boolean variable, and
  measuring the DAG size of the formula. This can be used to estimate
  the Boolean complexity of the SMT formula.


* PYSMT_SOLVERS controls available solvers (Issue #266 / PR #316):

  Using the PYSMT_SOLVER system environment option, it is possible to
  restrict the set of installed solvers that are actually accessible
  to pySMT. For example, setting PYSMT_SOLVER="msat,z3" will limit the
  accessible solvers to msat and z3.


* Protect FNodeContent.payload access (Issue #291 / PR 310)

  All methods in FNode that access the payload now check that the
  FNode instance is of the correct type, e.g.:

  FNode.symbol_name() checks that FNode.is_symbol()

  This prevents from accessing the payload in a spurious way. Since
  this has an impact on every access to the payload, it has been
  implemented as an assertion, and can be disabled by running the
  interpreter with -O.


Solvers:

* Z3 Converter Improvements (PR #321):

  * Optimized Conversion to Z3 Solver Forward conversion is 4x faster,
    and 20% more memory efficient, because we work at a lower level
    of the Z3 Python API and do not create intermediate AstRef objects
    anymore.  Back conversion is 2x faster because we use a direct
    dispatching method based on the Z3 OP type, instead of the
    big conditional that we were using previously.

  * Add back-conversion via SMT-LIB string buffer.
    Z3Converter.back_via_smtlib() performs back conversion by printing the
    formula as an SMT-LIB string, and parsing it back. For formulas of
    significant size, this can be drastically faster than using the API.

  * Extend back conversion to create new Symbols, if needed. This
    always raise a warning alerting the user that a new symbol is being
    implicitly defined.

* OSX: Z3 and MathSAT can be installed with pysmt-install (PR #244)

* MathSAT: Upgrade to 5.3.13 (PR #305)

* Yices: Upgrade to 2.5.1

* Better handling of solver options (PR  #338):

  Solver constructor takes the optional dictionary ``solver_options``
  of options that are solver dependent. It is thus possible to
  directly pass options to the underlying solver.


Bugfix:

* Fixed: Times back conversion in Z3 was binary not n-ary. Thanks to
  **Ahmed Irfan** for submitting the patch (PR #340, PR #341)

* Fixed: Bug in ``array_value_assigned_values_map``, returning the
  incorrect values for an Array constant value. Thanks to
  **Daniel Ricardo dos Santos** for pointing this out and submitting
  the patch.

* Fixed: SMT-LIB define-fun serialization (PR #315)

* Issue #323: Parsing of variables named bvX (PR #326)

* Issue #292: Installers: Make dependency from pip optional (PR #300)

* Fixed: Bug in MathSAT's ``get_unsat_core`` (PR #331), that could
  lead to an unbounded mutual recursion. Thanks to **Ahmed Irfan** for
  reporting this (PR #331)


0.5.1: 2016-08-17 -- NIRA and Python 3.5
----------------------------------------

Theories:

* Non Linear Arithmetic (NRA/NIA): Added support for
  non-linear, polynomial arithmetic. This thoery is currently
  supported only by Z3. (PR #282)

  * New operator POW and DIV

  * LIRA Solvers not supporting Non-Linear will raise the
    NonLinearError exception, while solvers not supporting arithmetics
    will raise a ConvertExpressionError exception (see
    test_nlira.py:test_unknownresult)

  * Algebraic solutions (e.g., sqrt(2) are represented using the
    internal z3 object -- This is bound to change in the future.


General:

* Python 3.5: Full support for Python 3.5, all solvers are now tested
  (and working) on Python 3.5 (PR #287)

* Improved installed solvers check (install.py)

  - install.py --check now takes into account the bindings_dir and
    prints the version of the installed solver

  - Bindings are installed in different directories depending on the
    minor version of Python. In this way it is possible to use both
    Python 2.7 and 3.5.

  - There is a distinction btw installed solvers and solvers in the
    PYTHONPATH.

  - Qelim, Unsat-Core and Interpolants are also visualized (but not
    checked)

* Support for reading compressed SMT-LIB files (.bz2)

* Simplified HRPrinter code

* Removed six dependency from type_checker (PR #283)

* BddSimplifier (pysmt.simplifier.BddSimplifier): Uses BDDs
  to simplify the boolean structure of an SMT formula. (See
  test_simplify.py:test_bdd_simplify) (PR #286)


Solvers:

* Yices: New wrapper supporting python 3.5 (https://github.com/pysmt/yicespy)
* Yices: Upgrade to 2.4.2
* SMT-LIB Wrapper: Improved interaction with subprocess (#298)

Bugfix:

* Bugfix in Z3Converter.walk_array_value. Thanks to **Alberto Griggio**
  for contributing this patch

* Bugfix in DL Logic comparison (commit 9e9c8c)


0.5.0: 2016-06-09 -- Arrays
---------------------------

BACKWARDS INCOMPATIBLE CHANGES:

* MGSubstituter becomes the new default substitution method (PR #253)

  When performing substitution with a mapping like ``{a: b, Not(a),
  c}``, ``Not(a)`` is considered before ``a``. The previous
  behavior (MSSubstituter) would have substituted ``a`` first, and
  then the rule for ``Not(a)`` would not have been applied.

* Removed argument ``user_options`` from Solver()

Theories:

* Added support for the Theory of Arrays.

  In addition to the SMT-LIB definition, we introduce the concept of
  Constant Array as supported by MathSAT and Z3. The theory is
  currently implemented for MathSAT, Z3, Boolector, CVC4.

  Thanks to **Alberto Griggio**, **Satya Uppalapati** and **Ahmed
  Irfan** for contributing through code and discussion to this
  feature.

General:

* Simplifier: Enable simplification if IFF with constant:
  e.g., (a <-> False) into !a

* Automatically enable Infix Notation by importing shortcuts.py (PR #267)

* SMT-LIB: support for define-sort commands without arguments

* Improved default options for shortcuts:

  * Factory.is_* sets model generation and incrementality to False;
  * Factory.get_model() sets model generation to True, and
    incrementality to False.
  * Factory.Solver() sets model generation and incrementality to True;

* Improved handling of options in Solvers (PR #250):

  Solver() takes ``**options`` as free keyword arguments. These options
  are checked by the class SolverOptions, in order to validate that
  these are meaningful options and perform a preliminary validation to
  catch typos etc. by raising a ValueError exception if the option is
  unknown.

  It is now possible to do: ``Solver(name="bdd", dynamic_reordering=True)``


Solvers:

* rePyCUDD: Upgrade to 75fe055 (PR #262)
* CVC4: Upgrade to c15ff4 (PR #251)
* CVC4: Enabled Quantified logic (PR #252)


Bugfixes:

* Fixed bug in Non-linear theories comparison
* Fixed bug in reset behavior of CVC4
* Fixed bug in BTOR handling of bitwidth in shifts
* Fixed bug in BTOR's get_value function
* Fixed bug in BTOR, when operands did not have the same width after rewriting.


0.4.4: 2016-05-07 -- Minor
--------------------------

General:

* BitVectors: Added support for infix notation
* Basic performance optimizations

Solvers:

* Boolector: Upgraded to version 2.2.0

Bugfix:

* Fixed bug in ExactlyOne args unpacking. Thanks to **Martin**
  @hastyboomalert for reporting this.



0.4.3: 2015-12-28 -- Installers and HR Parsing
----------------------------------------------

General:

* pysmt.parsing: Added parser for Human Readable expressions
* pysmt-install: new installer engine
* Most General Substitution: Introduced new Substituter, that performs
  top-down substitution. This will become the default in version 0.5.
* Improved compliance with SMT-LIB 2 and 2.5
* EagerModel can now take a solver model in input
* Introduce new exception 'UndefinedSymbolError' when trying to access
  a symbol that is not defined.
* Logic names can now be passed to shortcuts methods (e.g., is_sat) as
  a string


Solvers:

* MathSAT: Upgraded to version 5.3.9, including support for new
  detachable model feature. Thanks to **Alberto Griggio** for
  contributing this code.
* Yices: Upgraded to version 2.4.1
* Shannon: Quantifier Elimination based on shannon expansion (shannon).
* Improved handling of Context ('with' statement), exit and __del__ in
  Solvers.


Testing:

* Introduced decorator pysmt.test.skipIfNoSMTWrapper
* Tests do note explicitely depend anymore on unittest module.  All
  tests that need to be executable only need to import
  pysmt.test.main.


Bugfix:

* #184:  MathSAT: Handle UF with boolean args
  Fixed incorrect handling of UF with bool arguments when using
  MathSAT. The converter now takes care of rewriting the formula.
* #188: Auto-conversion of 0-ary functions to symbols
* #204: Improved quoting in SMT-LIB output
* Yices: Fixed a bug in push() method
* Fixed bug in Logic name dumping for SMT-LIB
* Fixed bug in Simplifier.walk_plus
* Fixed bug in CNF Converter (Thanks to Sergio Mover for pointing this out)


Examples:

* parallel.py: Shows how to use multi-processing to perform parallel and asynchronous solving
* smtlib.py: Demonstrates how to perform SMT-LIB parsing, dumping and extension
* einstein.py: Einstein Puzzle with example of debugging using UNSAT-Cores.



0.4.2: 2015-10-12 -- Boolector
-----------------------------------------

Solvers:

* Boolector 2.1.1 is now supported
* MathSAT: Updated to 5.3.8


General:

* EqualsOrIff: Introduced shortcut to handle equality and mismatch
  between theory and predicates atoms. This simply chooses what to use
  depending on the operands: Equals if Theory, Iff if predicates.
  Example usage in examples/all_smt.py

* Environment Extensibility: The global classes defined in the
  Environment can now be replaced. This makes it much easier for
  external tools to define new FNode types, and override default
  services.

* Parser Extensibility: Simplified extensibility of the parser by
  splitting the special-purpose code in the main loop in separate
  functions. This also adds support for escaping symbols when dealing
  with SMT-LIB.

* AUTO Logic: Factory methods default to logics.AUTO, providing a
  smarter selection of the logic depending on the formula being
  solved. This impacts all is_* functions, get_model, and qelim.

* Shell: Import BV32 and BVType by default, and enable infix notation

* Simplified HRPrinter

* Added AIG rewriting (rewritings.AIGer)

Bugfix:

* Fixed behavior of CNFizer.cnf_as_set()
* Fixed issue #159: error in parsing let bindings that refer to
  previous let-bound symbols.
  Thanks to *Alberto Griggio* for reporting it!


0.4.1: 2015-07-13 -- BitVectors Extension
-----------------------------------------

Theories:

* BitVectors: Added Signed operators

Solvers:

* Support for BitVectors added for Z3, CVC4, and Yices

General:

* SmartPrinting: Print expression by replacing sub-expression with
  custom strings.

* Moved global environment initialization to environment.py. Now
  internal functions do no need to import shortcuts.py anymore, thus
  breaking some circular dependencies.

Deprecation:

* Started deprecation of get_dependencies and get_sons
* Depreaced Randomizer and associated functions.


0.4.0: 2015-06-15 -- Interpolation and BDDs
--------------------------------------------

General:

* Craig interpolation support through Interpolator class,
  binary_interpolant and sequence_interpolant shortcuts.
  Current support is limited to MathSAT and Z3.
  Thanks to Alberto Griggio for implementing this!

* Rewriting functions: nnf-ization, prenex-normalization and
  disjunctive/conjunctive partitioning.

* get_implicant(): Returns the implicant of a satisfiable formula.

* Improved support for infix notation.

* Z3Model Iteration bugfix

BDDs:

* Switched from pycudd wrapper to a custom re-entrant version
  called repycudd (https://github.com/pysmt/repycudd)

* Added BDD-Based quantifier eliminator for BOOL theory

* Added support for static/dynamic variable ordering

* Re-implemented back-conversion avoiding recursion


0.3.0: 2015-05-01  -- BitVectors/UnsatCores
-------------------------------------------

Theories:

* Added initial support for BitVectors and QF_BV logic.
  Current support is limited to MathSAT and unsigned operators.

Solvers:

* Two new quantifier eliminators for LRA using MathSAT API:
  Fourier-Motzkin (msat_fm) and Loos-Weisspfenning (msat_lw)

* Yices: Improved handling of int/real precision

General:

* Unsat Cores: Unsat core extraction with dedicated shortcut
  get_unsat_core . Current support is limited to MathSAT and Z3

* Added support for Python 3. The library now works with both Python 2
  and Python 3.

* QuantifierEliminator and qelim shortcuts, as well as the respective
  factory methods can now accept a 'logic' parameter that allows to
  select a quantifier eliminator instance supporting a given logic
  (analogously to what happens for solvers).

* Partial Model Support: Return a partial model whenever possible.
  Current support is limited to MathSAT and Z3.

* FNode.size(): Added method to compute the size of an expression
  using multiple metrics.


0.2.4: 2015-03-15  -- PicoSAT
-----------------------------

Solvers:

* PicoSAT solver support

General:

* Iterative implementation of FNode.get_free_variables().
  This also deprecates FNode.get_dependencies().

Bugfix:

* Fixed bug (#48) in pypi package, making pysmt-install (and other commands) unavailable. Thanks to Rhishikesh Limaye for reporting this.

0.2.3: 2015-03-12 -- Logics Refactoring
---------------------------------------

General:

* install.py: script to automate the installation of supported
  solvers.

* get_logic() Oracle: Detects the logic used in a formula. This can now be used in the shortcuts (_is_sat()_, _is_unsat()_, _is_valid()_, and
  _get_model()_) by choosing the special logic pysmt.logics.AUTO.

* Expressions: Added Min/Max operators.

* SMT-LIB: Substantially improved parser performances. Added explicit
  Annotations object to deal with SMT-LIB Annotations.

* Improved iteration methods on EagerModel

**Backwards Incompatible Changes**:

* The default logic for Factory.get_solver() is now the most generic
  *quantifier free* logic supported by pySMT (currently,
  QF_UFLIRA). The factory not provides a way to change this default.

* Removed option _quantified_ from all shortcuts.




0.2.2: 2015-02-07 -- BDDs
-------------------------

Solvers:

* pyCUDD to perform BDD-based reasoning

General:

* Dynamic Walker Function: Dynamic Handlers for new node types can now
  be registered through the environment (see
  Environment.add_dynamic_walker_function).

0.2.1: 2014-11-29 -- SMT-LIB
----------------------------

Solvers:

* Yices 2
* Generic Wrapper: enable usage of any SMT-LIB compatible solver.

General:

* SMT-LIB parsing
* Changed internal representation of FNode
* Multiple performance improvements
* Added configuration file


0.2.0: 2014-10-02 -- Beta release.
----------------------------------

Theories: LIRA
Solvers: CVC4
General:

* Type-checking
* Definition of SMT-LIB logics
* Converted the DAGWalker from recursive to iterative
* Better handling of errors during formula creation and solving
* Preferences among available solvers.

Deprecation:

* Option 'quantified' within Solver() and all related methods will be
  removed in the next release.

Backwards Incompatible Changes:

* Renamed the module pysmt.types into pysmt.typing, to avoid conflicts
  with the Python Standard Library.


0.1.0: 2014-03-10 -- Alpha release.
-----------------------------------

Theories: LIA, LRA, RDL, EUF
Solvers: MathSAT, Z3
General Functionalities:

* Formula Manipulation: Creation, Simplification, Substitution, Printing
* Uniform Solving for QF formulae
* Unified Quantifier Elimination (Z3 support only)


0.0.1: 2014-02-01 -- Initial release.
-------------------------------------

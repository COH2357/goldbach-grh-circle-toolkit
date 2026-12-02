#!/usr/bin/env python3
"""Import-time contract for the GRH K=5/K=6/K=7 engine (lazy-engine refactor).

``research_handoff/tools/test_grh_k5_k6_k7_subpower.py`` used to sample the 4D body,
build the mod-M singular series (M = 3*5*7*11*17*31 = 608685), solve the LPs and
print the whole report at **import time**. Importing it cost roughly half a minute
and printed as a side effect.

The engine now lives in ``build_engine()`` and the report in ``main()``, which only
runs under ``__main__``. This file pins the two properties that refactor must
guarantee:

1. importing the module does **no** engine work and stays cheap;
2. ``build_engine()`` fills the module-level Fourier tables for an arbitrary grid,
   so ``solve_k5_ratio()`` / ``solve_k6_M608685()`` can be used without a full run.

The AST class needs no third-party modules, so it also runs on a bare runner; the
behaviour class is skipped when numpy is missing.

Run from the repository root:
  python -m unittest discover -s tests -p test_grh_k5_k6_k7_subpower_importable.py -v
"""
from __future__ import annotations

import ast
import importlib.util
import time
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
MODULE_PATH = (REPO_ROOT / "research_handoff" / "tools"
               / "test_grh_k5_k6_k7_subpower.py")

try:  # the engine is numpy; scipy.optimize.linprog is only needed by the solvers
    import numpy  # noqa: F401

    HAVE_NUMPY = True
except ModuleNotFoundError:  # pragma: no cover - exercised only without numpy
    HAVE_NUMPY = False

DEFAULT_GRID = 3 * 5 * 7 * 11 * 17 * 31  # 608685

# Module-level names that only build_engine() is allowed to fill in.
ENGINE_GLOBALS = ("M", "ord2", "pows", "mult", "F_mult", "F0", "F1", "F_all",
                  "S_ab", "S2_off", "S4_off", "M_G2_licht", "z0", "z1", "z")
# numpy/scipy work that must not happen outside a function body.
FORBIDDEN_CALLS = {"rfft", "irfft", "fft", "ifft", "linprog"}


def _load():
    """Import the script as a module, bypassing its ``__main__`` block."""
    spec = importlib.util.spec_from_file_location("_grh_k5_k6_k7_subpower", MODULE_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _module_level_violations(tree):
    """Return human-readable offenders found outside def/class bodies."""
    offenders = []
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            continue
        for sub in ast.walk(node):
            if isinstance(sub, ast.Attribute) and sub.attr in FORBIDDEN_CALLS:
                offenders.append(f"{sub.attr} call at module level (line {sub.lineno})")
            if (isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name)
                    and sub.func.id in FORBIDDEN_CALLS):
                offenders.append(f"{sub.func.id}() at module level (line {sub.lineno})")
            targets = []
            if isinstance(sub, ast.Assign):
                targets = sub.targets
            elif isinstance(sub, (ast.AugAssign, ast.AnnAssign)):
                targets = [sub.target]
            for target in targets:
                # a bare `S_ab: dict = {}` placeholder is fine; filling it is not
                if (isinstance(target, ast.Subscript)
                        and isinstance(target.value, ast.Name)
                        and target.value.id in ENGINE_GLOBALS):
                    offenders.append(
                        f"subscript assignment into {target.value.id} at module level"
                        f" (line {sub.lineno})")
    return offenders


class GrhK567SourceContractTest(unittest.TestCase):
    """numpy-free guard so this file still protects the refactor on a bare runner."""

    def setUp(self):
        self.source = MODULE_PATH.read_text(encoding="utf-8")
        self.tree = ast.parse(self.source)

    def test_build_engine_and_main_are_functions(self):
        names = {node.name for node in self.tree.body
                 if isinstance(node, ast.FunctionDef)}
        self.assertIn("build_engine", names, "the numeric engine must be a function")
        self.assertIn("main", names, "the report must live in main()")

    def test_engine_is_not_built_at_module_level(self):
        self.assertEqual(_module_level_violations(self.tree), [],
                         "the Fourier engine must only be built by build_engine()")

    def test_main_is_guarded_by_dunder_main(self):
        guards = [
            node for node in self.tree.body
            if isinstance(node, ast.If)
            and isinstance(node.test, ast.Compare)
            and isinstance(node.test.left, ast.Name)
            and node.test.left.id == "__name__"
        ]
        self.assertEqual(len(guards), 1, "the report must only run under __main__")


@unittest.skipUnless(HAVE_NUMPY, "numpy is required for the singular-series engine")
class GrhK567EngineContractTest(unittest.TestCase):
    def test_import_does_not_build_the_engine(self):
        """Regression guard: the engine must not run at import time again."""
        start = time.monotonic()
        module = _load()
        elapsed = time.monotonic() - start

        self.assertEqual(module.M, 0, "importing must not build the Fourier engine")
        self.assertEqual(module.S_ab, {}, "importing must leave the S_ab table empty")
        self.assertIsNone(module.mult, "importing must allocate no grid arrays")
        self.assertIsNone(module.F_all, "importing must not run any FFT")
        self.assertEqual(module.S2_off, 0.0)
        self.assertEqual(module.M_G2_licht, 0.0)
        self.assertIsNone(module.z0, "importing must not sample the 4D body")
        self.assertLess(elapsed, 10.0, "importing must stay cheap (was ~30 s)")

    def test_build_engine_populates_every_table(self):
        module = _load()
        grid = module.build_engine((3, 5, 7, 11))

        self.assertEqual(grid, 1155)
        self.assertEqual(module.M, 1155)
        self.assertEqual(len(module.pows), module.ord2)
        self.assertEqual(len(module.mult), 1155)

        # the solvers index S_ab by (a, b) with a + b in 3..6
        expected = {(a, b) for degree in range(3, 7) for a in range(degree + 1)
                    for b in [degree - a]}
        self.assertEqual(set(module.S_ab), expected)
        for key, table in module.S_ab.items():
            self.assertEqual(len(table), 1155, f"S_ab[{key}] has the wrong length")

        for name in ("S2_off", "S4_off", "M_G2_licht"):
            value = getattr(module, name)
            self.assertIsInstance(value, float, f"{name} must be a float")
            self.assertEqual(value, value, f"{name} must not be NaN")
        self.assertAlmostEqual(module.M_G2_licht,
                               (6.7814 / 2.0 - 1.0) * module.S4_off, places=12)
        self.assertIsNotNone(module.spec_val(module.F_mult))

    def test_build_engine_is_reentrant_on_the_default_grid(self):
        module = _load()
        module.build_engine((3, 5, 7, 11))
        module.build_engine()
        self.assertEqual(module.M, DEFAULT_GRID)
        self.assertEqual(len(module.mult), DEFAULT_GRID)


if __name__ == "__main__":
    unittest.main()

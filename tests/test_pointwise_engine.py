#!/usr/bin/env python3
"""Contract test for the pointwise-majorant engine (Issue #53).

``research_handoff/tools/test_pointwise_k5_k6_boost.py`` used to build its Fourier
engine (``M = 3*5*7*17*31 = 55335`` grid points) at **import time**. That cost about
40 s and printed the whole report as a side effect, so the module could not be
imported from a test, a notebook or another tool without paying for a full run.

The engine now lives in ``build_engine()``, called from ``main()`` / ``__main__``.
This file pins the two properties that refactor is supposed to guarantee:

1. importing the module does **no** engine work (and stays fast);
2. ``build_engine()`` fills the module-level Fourier tables for an arbitrary grid,
   so ``solve_pointwise()`` can find them without running the script.

``numpy`` is the only requirement. The class is skipped when numpy is missing, so
the default ``python -m unittest discover -s tests`` run stays dependency-free.

Run from the repository root:
  python -m unittest discover -s tests -p test_pointwise_engine.py -v
"""
from __future__ import annotations

import ast
import importlib.util
import time
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
MODULE_PATH = REPO_ROOT / "research_handoff" / "tools" / "test_pointwise_k5_k6_boost.py"

try:  # the engine is pure numpy; scipy is only needed by solve_pointwise's LP
    import numpy  # noqa: F401

    HAVE_NUMPY = True
except ModuleNotFoundError:  # pragma: no cover - exercised only without numpy
    HAVE_NUMPY = False

DEFAULT_GRID = 3 * 5 * 7 * 17 * 31  # 55335, the grid the script reports numbers on


def _load():
    """Import the script as a module, bypassing its ``__main__`` block."""
    spec = importlib.util.spec_from_file_location("_pointwise_k5_k6_boost", MODULE_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@unittest.skipUnless(HAVE_NUMPY, "numpy is required for the pointwise engine")
class PointwiseEngineContractTest(unittest.TestCase):
    def test_import_does_not_build_the_engine(self):
        """Regression guard: the engine must not run at import time again."""
        start = time.monotonic()
        module = _load()
        elapsed = time.monotonic() - start

        self.assertEqual(module.M, 0, "importing must not build the Fourier engine")
        self.assertEqual(module.S_ab, {}, "importing must leave the S_ab table empty")
        self.assertIsNone(module.mult, "importing must allocate no grid arrays")
        self.assertLess(elapsed, 10.0, "importing must stay cheap (was ~40 s)")

    def test_build_engine_populates_every_table(self):
        module = _load()
        grid = module.build_engine((3, 5, 7))

        self.assertEqual(grid, 105)
        self.assertEqual(module.M, 105)
        self.assertEqual(len(module.pows), module.ord2)

        # solve_pointwise() indexes S_ab by (a, b) with a + b in 2..6
        expected = {(a, b) for degree in range(2, 7) for a in range(degree + 1)
                    for b in [degree - a]}
        self.assertEqual(set(module.S_ab), expected)
        for key, table in module.S_ab.items():
            self.assertEqual(len(table), 105, f"S_ab[{key}] has the wrong length")

        self.assertEqual(len(module.mult), 105)
        self.assertIsNotNone(module.spec_val(module.F_mult))

    def test_build_engine_is_reentrant_on_the_default_grid(self):
        """Calling build_engine() again must restore the reported configuration."""
        module = _load()
        module.build_engine((3, 5, 7))
        module.build_engine()
        self.assertEqual(module.M, DEFAULT_GRID)
        self.assertEqual(len(module.mult), DEFAULT_GRID)


class PointwiseEngineSourceContractTest(unittest.TestCase):
    """numpy-free guard so this file still protects the refactor on a bare runner.

    The behaviour tests above skip when numpy is missing; these two assertions only
    read the source, so they run everywhere (including the default CI runner).
    """

    def setUp(self):
        self.source = MODULE_PATH.read_text(encoding="utf-8")
        self.tree = ast.parse(self.source)

    def test_build_engine_exists_as_a_function(self):
        names = {node.name for node in self.tree.body if isinstance(node, ast.FunctionDef)}
        self.assertIn("build_engine", names)
        self.assertIn("main", names)

    def test_engine_is_not_built_at_module_level(self):
        """No numpy FFT work, and no M loop, outside a function body.

        Regression guard for the refactor: the engine used to run during import.
        """
        offenders = []
        for node in self.tree.body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                continue
            for sub in ast.walk(node):
                if isinstance(sub, ast.Attribute) and sub.attr in {"rfft", "irfft"}:
                    offenders.append(f"np.{sub.attr} at module level")
            # a bare `S_ab: dict = {}` placeholder is fine; filling it is not
            if isinstance(node, ast.Assign):
                for target in node.targets:
                    if (isinstance(target, ast.Subscript)
                            and isinstance(target.value, ast.Name)
                            and target.value.id == "S_ab"):
                        offenders.append("subscript assignment into S_ab at module level")
        self.assertEqual(offenders, [], "the Fourier engine must only be built by build_engine()")

    def test_main_is_guarded_by_dunder_main(self):
        guards = [
            node for node in self.tree.body
            if isinstance(node, ast.If)
            and isinstance(node.test, ast.Compare)
            and isinstance(node.test.left, ast.Name)
            and node.test.left.id == "__name__"
        ]
        self.assertEqual(len(guards), 1, "the report must only run under __main__")


if __name__ == "__main__":
    unittest.main()

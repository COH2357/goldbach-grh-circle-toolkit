#!/usr/bin/env python3
"""Import-time contract for the zero-diagonal K=6 sampler (lazy-engine refactor).

``research_handoff/tools/test_k6_zero_diag_re.py`` used to sample the K=6 majorant
(``base.sample_4d_body``), append the Markov witnesses derived in
``research_handoff/reports/grh_subpolynomial_linnik_six_breakthrough.md`` and wire up
the Fourier spectra at **import time**. Importing it therefore did a full point-set
build as a side effect.

The point set now lives in ``build_engine()`` and the CLI/report in ``main()``, which
only runs under ``__main__``. This file pins the two properties that refactor must
guarantee:

1. importing the module does **no** point-set work and stays cheap;
2. ``build_engine()`` is the only thing that fills z0/z1/G/Gt/holdout.

Note: this script delegates its Fourier engine to ``test_pointwise_k5_k6_boost``
(PR #96 turns that module lazy as well). While that base module still builds at
import time, an import of *this* module inherits its cost, so the timing/behaviour
class is skipped until the base module is lazy — the AST class still runs everywhere.

Run from the repository root:
  python -m unittest discover -s tests -p test_k6_zero_diag_re_importable.py -v
"""
from __future__ import annotations

import ast
import importlib.util
import time
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
MODULE_PATH = REPO_ROOT / "research_handoff" / "tools" / "test_k6_zero_diag_re.py"
BASE_PATH = (REPO_ROOT / "research_handoff" / "tools"
             / "test_pointwise_k5_k6_boost.py")

try:  # the sampler is pure numpy; scipy is only needed by base.solve_pointwise
    import numpy  # noqa: F401

    HAVE_NUMPY = True
except ModuleNotFoundError:  # pragma: no cover - exercised only without numpy
    HAVE_NUMPY = False

# PR #96 moves the base module's Fourier engine into build_engine(); until then an
# import of this module pays for that engine and cannot be timed in isolation.
BASE_IS_LAZY = "def build_engine" in BASE_PATH.read_text(encoding="utf-8")

# Module-level names that only build_engine() is allowed to fill in.
ENGINE_GLOBALS = ("z0", "z1", "G", "Gt", "F0", "F1", "Fall", "Ftil", "holdout")
# numpy/scipy work that must not happen outside a function body.
FORBIDDEN_CALLS = {"rfft", "irfft", "fft", "ifft", "linprog"}


def _load():
    """Import the script as a module, bypassing its ``__main__`` block."""
    spec = importlib.util.spec_from_file_location("_k6_zero_diag_re", MODULE_PATH)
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
                # a bare `holdout: list = []` placeholder is fine; filling it is not
                if (isinstance(target, ast.Subscript)
                        and isinstance(target.value, ast.Name)
                        and target.value.id in ENGINE_GLOBALS):
                    offenders.append(
                        f"subscript assignment into {target.value.id} at module level"
                        f" (line {sub.lineno})")
    return offenders


class K6ZeroDiagSourceContractTest(unittest.TestCase):
    """numpy-free guard so this file still protects the refactor on a bare runner."""

    def setUp(self):
        self.source = MODULE_PATH.read_text(encoding="utf-8")
        self.tree = ast.parse(self.source)

    def test_build_engine_and_main_are_functions(self):
        names = {node.name for node in self.tree.body
                 if isinstance(node, ast.FunctionDef)}
        self.assertIn("build_engine", names, "the point set must be a function")
        self.assertIn("main", names, "the CLI/report must live in main()")

    def test_engine_is_not_built_at_module_level(self):
        self.assertEqual(_module_level_violations(self.tree), [],
                         "the K=6 point set must only be built by build_engine()")

    def test_main_is_guarded_by_dunder_main(self):
        guards = [
            node for node in self.tree.body
            if isinstance(node, ast.If)
            and isinstance(node.test, ast.Compare)
            and isinstance(node.test.left, ast.Name)
            and node.test.left.id == "__name__"
        ]
        self.assertEqual(len(guards), 1, "the report must only run under __main__")


@unittest.skipUnless(HAVE_NUMPY, "numpy is required for the K=6 sampler")
@unittest.skipUnless(BASE_IS_LAZY,
                     "test_pointwise_k5_k6_boost still builds its engine at import "
                     "(see PR #96); this module inherits that cost")
class K6ZeroDiagEngineContractTest(unittest.TestCase):
    def test_import_does_not_build_the_point_set(self):
        """Regression guard: the sampler must not run at import time again."""
        start = time.monotonic()
        module = _load()
        elapsed = time.monotonic() - start

        self.assertIsNone(module.z0, "importing must not sample the 4D body")
        self.assertIsNone(module.G, "importing must not build the derived sums")
        self.assertEqual(module.holdout, [], "importing must not build the witnesses")
        self.assertIsNone(module.F0, "importing must not bind the Fourier spectra")
        self.assertLess(elapsed, 10.0, "importing must stay cheap")

    def test_build_engine_fills_the_point_set(self):
        module = _load()
        module.build_engine()

        self.assertTrue(len(module.z0) > 0)
        self.assertEqual(len(module.z0), len(module.z1))
        # 4 Markov witness points are appended on top of the sampled body
        self.assertEqual(len(module.holdout), 8)
        self.assertEqual(module.G.shape, module.z0.shape)
        self.assertEqual(module.Gt.shape, module.z0.shape)
        self.assertIsNotNone(module.F0)


if __name__ == "__main__":
    unittest.main()

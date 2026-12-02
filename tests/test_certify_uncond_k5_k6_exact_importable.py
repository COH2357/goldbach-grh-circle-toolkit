#!/usr/bin/env python3
"""Import-time contract for the exact-rational certificate (lazy-main refactor).

``research_handoff/tools/certify_uncond_k5_k6_exact.py`` is a one-shot exact-rational
certifier: exact transcendental bounds, the mod-3255 singular series, the 2-branch /
4-branch Ruelle-Bernstein certificates and an exact-integer 4D branch-and-bound. All
of that used to run at **import time** and printed the report as a side effect, so
importing the module cost about 100 s.

The whole pass now lives in ``main()`` and only runs under ``__main__``. This script
has no reusable engine boundary (nothing downstream consumes a table from it), so a
single entry point is the honest split — this file therefore pins:

1. importing the module does **no** certificate work and stays cheap;
2. the certificate constants do not exist as module globals any more.

This file is standard-library only, so it runs on every runner.

Run from the repository root:
  python -m unittest discover -s tests -p test_certify_uncond_k5_k6_exact_importable.py -v
"""
from __future__ import annotations

import ast
import importlib.util
import time
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
MODULE_PATH = (REPO_ROOT / "research_handoff" / "tools"
               / "certify_uncond_k5_k6_exact.py")

# Names the certificate used to leave behind as module globals.
CERTIFICATE_GLOBALS = ("t0", "LHS1_RIG", "LHS2_RIG", "LHS6_RIG", "TAIL1", "TAIL2",
                       "TAIL6", "ANGLES_2D", "ANGLES_4D", "HP_INT", "hps_exact")
# numpy/scipy work that must not happen outside a function body.
FORBIDDEN_CALLS = {"rfft", "irfft", "fft", "ifft", "linprog"}


def _load():
    """Import the script as a module, bypassing its ``__main__`` block."""
    spec = importlib.util.spec_from_file_location("_certify_uncond_k5_k6_exact",
                                                  MODULE_PATH)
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
                if (isinstance(target, ast.Subscript)
                        and isinstance(target.value, ast.Name)
                        and target.value.id in CERTIFICATE_GLOBALS):
                    offenders.append(
                        f"subscript assignment into {target.value.id} at module level"
                        f" (line {sub.lineno})")
    return offenders


class CertifyUncondSourceContractTest(unittest.TestCase):
    """numpy-free guard so this file still protects the refactor on a bare runner."""

    def setUp(self):
        self.source = MODULE_PATH.read_text(encoding="utf-8")
        self.tree = ast.parse(self.source)

    def test_main_is_a_function(self):
        names = {node.name for node in self.tree.body
                 if isinstance(node, ast.FunctionDef)}
        self.assertIn("main", names, "the certificate must live in main()")

    def test_certificate_is_not_run_at_module_level(self):
        self.assertEqual(_module_level_violations(self.tree), [],
                         "the certificate must only run inside main()")

    def test_only_the_debug_guard_and_main_guard_are_module_level(self):
        """Module level may only hold imports, defs, the __debug__ guard and __main__."""
        allowed = (ast.Import, ast.ImportFrom, ast.FunctionDef, ast.AsyncFunctionDef,
                   ast.ClassDef, ast.Expr, ast.If)
        unexpected = [type(node).__name__ for node in self.tree.body
                      if not isinstance(node, allowed)]
        self.assertEqual(unexpected, [],
                         "no computation may stay outside main()")

    def test_main_is_guarded_by_dunder_main(self):
        guards = [
            node for node in self.tree.body
            if isinstance(node, ast.If)
            and isinstance(node.test, ast.Compare)
            and isinstance(node.test.left, ast.Name)
            and node.test.left.id == "__name__"
        ]
        self.assertEqual(len(guards), 1, "the report must only run under __main__")


class CertifyUncondImportContractTest(unittest.TestCase):
    """Standard-library only, so these assertions run on every runner."""

    def test_import_does_no_certificate_work(self):
        start = time.monotonic()
        module = _load()
        elapsed = time.monotonic() - start

        self.assertLess(elapsed, 10.0, "importing must stay cheap (was ~100 s)")
        for name in CERTIFICATE_GLOBALS:
            self.assertFalse(hasattr(module, name),
                             f"importing must not leave {name} behind")

    def test_main_is_callable_and_not_executed(self):
        module = _load()
        self.assertTrue(callable(module.main))
        # main() is the whole certificate: ~100 s, so it is only ever run explicitly.


if __name__ == "__main__":
    unittest.main()

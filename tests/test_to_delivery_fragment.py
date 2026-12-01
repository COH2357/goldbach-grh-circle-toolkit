#!/usr/bin/env python3
"""Regression tests for scripts/to_delivery_fragment.py (Issue #54).

A UTF-8 BOM used to defeat the header scan: the fragment then contained a
second, BOM-prefixed import in its body. These tests pin BOM handling and the
new --keep-header switch.

Run from the repository root:
  python -m unittest discover -s tests -p test_to_delivery_fragment.py -v
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "to_delivery_fragment.py"

sys.path.insert(0, str(SCRIPT.parent))
from to_delivery_fragment import to_delivery_fragment  # noqa: E402

HEADER_SRC = (
    "/-\nCopyright (c) 2026 Example. All rights reserved.\n-\n\n"
    "import Mathlib\nimport GoldbachCircleToolkit.Example\n\n"
    "lemma demo : True := trivial\n"
)


class ToDeliveryFragmentTest(unittest.TestCase):
    def test_bom_does_not_duplicate_import(self) -> None:
        out = to_delivery_fragment("\ufeffimport Mathlib\n\nlemma a : True := trivial\n")
        self.assertTrue(out.startswith("import Mathlib\n"))
        self.assertEqual(out.count("import Mathlib"), 1)
        self.assertNotIn("\ufeff", out)
        self.assertNotIn("import Mathlib\n\n\ufeffimport", out)

    def test_copyright_header_and_local_imports_are_dropped(self) -> None:
        out = to_delivery_fragment(HEADER_SRC)
        self.assertNotIn("Copyright", out)
        self.assertNotIn("GoldbachCircleToolkit.Example", out)
        self.assertTrue(out.startswith("import Mathlib"))
        self.assertIn("lemma demo : True := trivial", out)

    def test_keep_header_retains_the_leading_block(self) -> None:
        out = to_delivery_fragment(HEADER_SRC, drop_header=False)
        self.assertIn("Copyright (c) 2026 Example", out)


class CliTest(unittest.TestCase):
    def run_cli(self, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=120,
        )

    def test_help_exposes_keep_header(self) -> None:
        proc = self.run_cli("--help")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("--keep-header", proc.stdout)

    def test_cli_exports_module_with_keep_header(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            proc = self.run_cli("--module", "FareySobolevKit", "--keep-header", "--out", tmp)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            text = (Path(tmp) / "FareySobolevKit.lean").read_text(encoding="utf-8")
            self.assertIn("Copyright", text)
            self.assertNotIn("\ufeff", text)


if __name__ == "__main__":
    unittest.main()

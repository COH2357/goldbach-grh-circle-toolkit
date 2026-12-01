#!/usr/bin/env python3
"""Black-box tests for the single-file delivery pipeline.

Two CLIs turn an in-repo pure-Mathlib module into a paste-ready submission file:

  * ``scripts/to_delivery_fragment.py`` strips the copyright header and the local
    ``import GoldbachCircleToolkit.*`` lines, and must stay clean under the
    platform static guard (no double quotes, no guillemets, no ``%`` glued to an
    identifier, LF only).
  * ``scripts/assemble_module.py`` merges base/layers/footer into one LF-only
    file and can gate the merge on a target-statement SHA-256.

Every test drives the scripts as subprocesses against temporary directories, so
the suite needs no Lean toolchain, no network, and no upstream ``goldbach-proofs``
checkout.

Run from the repository root:
  python -m unittest discover -s tests -p "test_delivery_pipeline.py" -v
"""
from __future__ import annotations

import ast
import hashlib
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
FRAGMENT_SCRIPT = REPO_ROOT / "scripts" / "to_delivery_fragment.py"
ASSEMBLE_SCRIPT = REPO_ROOT / "scripts" / "assemble_module.py"

TOOLKIT_IMPORT_PREFIX = "import GoldbachCircleToolkit."
# Platform static guard: a percent sign must not touch an identifier character.
GLUED_PERCENT_RE = re.compile(r"[A-Za-z0-9_]%|%[A-Za-z0-9_]")


def load_toolkit_modules() -> list[str]:
    """Read TOOLKIT_MODULES straight out of the script so the test cannot drift."""
    tree = ast.parse(FRAGMENT_SCRIPT.read_text(encoding="utf-8"))
    for node in tree.body:
        if not isinstance(node, ast.Assign) or not isinstance(node.value, ast.List):
            continue
        for target in node.targets:
            if isinstance(target, ast.Name) and target.id == "TOOLKIT_MODULES":
                return [str(item) for item in ast.literal_eval(node.value)]
    raise AssertionError("TOOLKIT_MODULES list not found in scripts/to_delivery_fragment.py")


def assert_guard_clean(test: unittest.TestCase, text: str, label: str = "") -> None:
    """Assert the delivery-fragment subset of the upstream static guard."""
    test.assertNotIn("\r", text, f"{label} must be LF only")
    test.assertTrue(text.strip(), f"{label} must not be empty")
    test.assertNotIn('"', text, f"{label} must not contain a double quote")
    test.assertNotIn("\u00ab", text, f"{label} must not contain a guillemet")
    test.assertNotIn("\u00bb", text, f"{label} must not contain a guillemet")
    test.assertIsNone(GLUED_PERCENT_RE.search(text), f"{label} has a percent sign glued to an identifier")


def run_cli(script: Path, *args: str, cwd: str) -> subprocess.CompletedProcess:
    """Run one pipeline script from a scratch directory with an absolute path."""
    return subprocess.run(
        [sys.executable, str(script), *args],
        cwd=cwd,
        env={**os.environ, "PYTHONIOENCODING": "utf-8"},
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=180,
    )


def write_text_file(path: Path, text: str, newline: str = "\n") -> Path:
    """Write a text file with an explicit line ending so CRLF cases are testable."""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.replace("\n", newline).encode("utf-8"))
    return path


class ToDeliveryFragmentCliTest(unittest.TestCase):
    """--module / --all fragment generation and the guard-clean shape it produces."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.tmp = Path(self._tmp.name)

    def run_cli(self, *args: str) -> subprocess.CompletedProcess:
        return run_cli(FRAGMENT_SCRIPT, *args, cwd=str(self.tmp))

    def test_single_module_fragment_matches_platform_guard(self) -> None:
        """A named module yields one header-less, guard-clean .lean fragment."""
        out = self.tmp / "fragments"
        proc = self.run_cli("--module", "GreedyHittingSet", "--out", str(out))
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("[OK]", proc.stdout)

        fragment = out / "GreedyHittingSet.lean"
        self.assertTrue(fragment.is_file())
        text = fragment.read_text(encoding="utf-8")
        assert_guard_clean(self, text, "GreedyHittingSet.lean")
        self.assertNotIn(TOOLKIT_IMPORT_PREFIX, text)
        self.assertNotIn("Copyright", text, "the leading copyright header must be dropped")

        first_line = text.splitlines()[0]
        self.assertTrue(first_line.startswith("import "), first_line)
        self.assertEqual(first_line, "import Mathlib")
        self.assertTrue(text.endswith("\n"))

    def test_module_without_out_only_reports_status(self) -> None:
        """Omitting --out prints the line count and writes nothing to disk."""
        proc = self.run_cli("--module", "GreedyHittingSet")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertRegex(proc.stdout, r"\[OK\]\s+GreedyHittingSet\.lean \(\d+ lines\)")
        self.assertEqual(list(self.tmp.glob("*.lean")), [])

    def test_all_writes_one_fragment_per_toolkit_module(self) -> None:
        """--all emits one non-empty guard-clean fragment per TOOLKIT_MODULES entry."""
        modules = load_toolkit_modules()
        self.assertGreaterEqual(len(modules), 1)
        out = self.tmp / "all"
        proc = self.run_cli("--all", "--out", str(out))
        self.assertEqual(proc.returncode, 0, proc.stderr)

        written = sorted(path.stem for path in out.glob("*.lean"))
        self.assertEqual(written, sorted(modules))
        self.assertIn(f"Summary: {len(modules)}/{len(modules)} passed", proc.stdout)

        for name in modules:
            fragment = out / f"{name}.lean"
            self.assertTrue(fragment.is_file(), name)
            self.assertGreater(fragment.stat().st_size, 0, name)
            text = fragment.read_text(encoding="utf-8")
            assert_guard_clean(self, text, f"{name}.lean")
            self.assertNotIn(TOOLKIT_IMPORT_PREFIX, text, name)
            self.assertTrue(text.splitlines()[0].startswith("import "), name)

    def test_keep_local_imports_switches_the_strip_off(self) -> None:
        """--keep-local-imports retains the GoldbachCircleToolkit.* import lines."""
        default_out = self.tmp / "default"
        keep_out = self.tmp / "keep"
        default = self.run_cli("--module", "ArithProgCircleKit", "--out", str(default_out))
        kept = self.run_cli(
            "--module", "ArithProgCircleKit", "--keep-local-imports", "--out", str(keep_out)
        )
        self.assertEqual(default.returncode, 0, default.stderr)
        self.assertEqual(kept.returncode, 0, kept.stderr)

        stripped_text = (default_out / "ArithProgCircleKit.lean").read_text(encoding="utf-8")
        kept_text = (keep_out / "ArithProgCircleKit.lean").read_text(encoding="utf-8")
        self.assertNotIn(TOOLKIT_IMPORT_PREFIX, stripped_text)
        self.assertIn("import GoldbachCircleToolkit.AnalyticTricksKit", kept_text)
        self.assertEqual(kept_text.splitlines()[0], "import Mathlib")
        assert_guard_clean(self, stripped_text, "stripped fragment")
        assert_guard_clean(self, kept_text, "kept-imports fragment")

    def test_unknown_module_is_reported_without_traceback(self) -> None:
        """A typo'd module name produces one [MISS] line and a non-zero exit."""
        out = self.tmp / "missing"
        proc = self.run_cli("--module", "NoSuchDeliveryKit", "--out", str(out))
        self.assertEqual(proc.returncode, 1)
        self.assertIn("[MISS]", proc.stderr)
        self.assertIn("NoSuchDeliveryKit.lean", proc.stderr)
        self.assertIn("Summary: 0/1 passed", proc.stdout)
        self.assertNotIn("Traceback", proc.stderr)
        self.assertFalse((out / "NoSuchDeliveryKit.lean").exists())

    def test_missing_target_argument_is_rejected(self) -> None:
        """Neither --all nor --module: argparse rejects the call with exit code 2."""
        proc = self.run_cli()
        self.assertEqual(proc.returncode, 2)
        self.assertIn("Pass --all or at least one --module", proc.stderr)


class AssembleModuleCliTest(unittest.TestCase):
    """base/layers/footer assembly plus the target-statement SHA-256 gate."""

    BASE = "import Mathlib\nimport Toolkit.Base\n\ntheorem base_ok : True := trivial\n"
    LAYER = "import Mathlib\nimport GoldbachCircleToolkit.Sibling\n\ntheorem layer_ok : True := trivial\n"
    FOOTER = "\ntheorem footer_ok : True := trivial\n"

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.tmp = Path(self._tmp.name)

    def run_cli(self, *args: str) -> subprocess.CompletedProcess:
        return run_cli(ASSEMBLE_SCRIPT, *args, cwd=str(self.tmp))

    def test_base_imports_survive_and_layer_imports_are_hoisted(self) -> None:
        """Base header stays; the layer header is peeled off and its unique import is hoisted once."""
        base = write_text_file(self.tmp / "Base.lean", self.BASE)
        layer = write_text_file(self.tmp / "Layer.lean", self.LAYER, newline="\r\n")
        footer = write_text_file(self.tmp / "Footer.lean", self.FOOTER)
        out = self.tmp / "out" / "Merged.lean"

        proc = self.run_cli(
            "--base", str(base), "--layers", str(layer), "--footer", str(footer), "--out", str(out)
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("strict LF", proc.stdout)

        merged = out.read_text(encoding="utf-8")
        self.assertNotIn("\r", merged)
        self.assertEqual(merged.count("import Mathlib"), 1)
        self.assertEqual(merged.count("import Toolkit.Base"), 1)
        # Assembler semantics (see scripts/assemble_module.py and tests/test_assemble_module.py):
        # imports declared only by layers are hoisted once to the end of the base header, while
        # imports of modules being inlined are dropped. `Sibling` is not inlined here, so it
        # must appear exactly once and inside the header (before the first theorem).
        self.assertEqual(merged.count("import GoldbachCircleToolkit.Sibling"), 1)
        self.assertLess(
            merged.index("import GoldbachCircleToolkit.Sibling"), merged.index("theorem base_ok")
        )
        self.assertLess(merged.index("theorem base_ok"), merged.index("theorem layer_ok"))
        self.assertLess(merged.index("theorem layer_ok"), merged.index("theorem footer_ok"))
        self.assertTrue(merged.endswith("\n"))

    def test_matching_statement_hash_is_accepted(self) -> None:
        """A correct --expected-sha256 lets the merge through and is echoed."""
        statement = "theorem target_ok : True := trivial\n"
        statement_file = write_text_file(self.tmp / "statement.txt", statement)
        expected = hashlib.sha256(statement.encode("utf-8")).hexdigest()
        base = write_text_file(self.tmp / "Base.lean", self.BASE)
        out = self.tmp / "Merged.lean"

        proc = self.run_cli(
            "--base", str(base), "--out", str(out),
            "--check-stmt-file", str(statement_file), "--expected-sha256", expected,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn(f"Statement SHA-256 verified: {expected}", proc.stdout)
        self.assertTrue(out.is_file())

    def test_crlf_statement_file_hashes_as_lf(self) -> None:
        """The statement hash normalizes CRLF to LF before hashing."""
        statement_file = write_text_file(
            self.tmp / "statement.txt", "theorem target_ok : True := trivial\n", newline="\r\n"
        )
        expected = hashlib.sha256(b"theorem target_ok : True := trivial\n").hexdigest()
        base = write_text_file(self.tmp / "Base.lean", self.BASE)
        out = self.tmp / "Merged.lean"

        proc = self.run_cli(
            "--base", str(base), "--out", str(out),
            "--check-stmt-file", str(statement_file), "--expected-sha256", expected,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn(expected, proc.stdout)
        self.assertTrue(out.is_file())

    def test_wrong_statement_hash_aborts_before_writing(self) -> None:
        """A hash mismatch exits non-zero, names both hashes, and writes no output."""
        statement = "theorem target_ok : True := trivial\n"
        statement_file = write_text_file(self.tmp / "statement.txt", statement)
        actual = hashlib.sha256(statement.encode("utf-8")).hexdigest()
        wrong = "0" * 64
        base = write_text_file(self.tmp / "Base.lean", self.BASE)
        out = self.tmp / "Merged.lean"

        proc = self.run_cli(
            "--base", str(base), "--out", str(out),
            "--check-stmt-file", str(statement_file), "--expected-sha256", wrong,
        )
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("Statement SHA-256 mismatch", proc.stderr)
        self.assertIn(wrong, proc.stderr)
        self.assertIn(actual, proc.stderr)
        self.assertFalse(out.exists(), "the merge must not run before the hash check passes")


if __name__ == "__main__":
    unittest.main()

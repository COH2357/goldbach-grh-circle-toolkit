#!/usr/bin/env python3
"""Regression tests for .github/scripts/main_guard.py (Issue #79).

Lean raw strings (r"...", r#"..."#, r##"..."##) do not process backslash
escapes.  The scanner used to treat them as ordinary strings, so a backslash
or an internal quote could desynchronise quoting and swallow a later
`sorry` / `axiom` from FORBIDDEN_LEAN_RE.

Run from the repository root:
  python -m unittest discover -s tests -p test_main_guard_raw_strings.py -v
"""
from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
GUARD = REPO_ROOT / ".github" / "scripts" / "main_guard.py"

sys.path.insert(0, str(GUARD.parent))
import main_guard as mg  # noqa: E402

EVIL_SUFFIX = '\ntheorem bad : False := sorry\n'


class RawStringScannerTest(unittest.TestCase):
    """Unit tests for strip_lean_comments_and_strings()."""

    def assert_forbidden(self, src: str) -> None:
        self.assertTrue(mg.FORBIDDEN_LEAN_RE.search(mg.strip_lean_comments_and_strings(src)), src)

    def assert_clean(self, src: str) -> None:
        self.assertFalse(mg.FORBIDDEN_LEAN_RE.search(mg.strip_lean_comments_and_strings(src)), src)

    def test_raw_string_trailing_backslash_does_not_hide_sorry(self) -> None:
        # r"\" is a raw string whose content is a single backslash.
        src = 'def s : String := r"' + "\\" + '"' + EVIL_SUFFIX
        self.assert_forbidden(src)

    def test_raw_hash_string_with_inner_quote_does_not_hide_sorry(self) -> None:
        src = 'def s : String := r#"a"b"#' + EVIL_SUFFIX
        self.assert_forbidden(src)

    def test_raw_double_hash_string_does_not_hide_sorry(self) -> None:
        src = 'def s : String := r##"a"#b"##' + EVIL_SUFFIX
        self.assert_forbidden(src)

    def test_raw_string_text_with_sorry_is_masked(self) -> None:
        self.assert_clean('def s : String := r"sorry and axiom are just text"\n')

    def test_plain_r_identifier_is_not_treated_as_raw_string(self) -> None:
        src = "def r : Nat := 1" + EVIL_SUFFIX
        self.assert_forbidden(src)

    def test_raw_string_before_axiom_is_scanned(self) -> None:
        src = 'def s : String := r#"a"b"#' + "\naxiom bad : False\n"
        self.assert_forbidden(src)

    def test_hierarchical_identifier_dot_r_is_not_a_raw_string(self) -> None:
        # S.r"..." lexes as the identifier S.r followed by an ordinary string,
        # not as a raw string; treating it as raw hides the later sorry.
        src = (
            "namespace S\n"
            "def r (s : String) : Nat := s.length\n"
            "end S\n"
            'def g : Nat := S.r"a\\\"b"\n'
            "theorem bad : False := sorry\n"
        )
        self.assert_forbidden(src)

    def test_raw_string_keeps_line_numbers(self) -> None:
        src = 'def s : String := r#"a"b"#' + "\n\ntheorem t : True := trivial\n"
        stripped = mg.strip_lean_comments_and_strings(src)
        self.assertEqual(src.count("\n"), stripped.count("\n"))


class GuardCliTest(unittest.TestCase):
    """End-to-end: a raw string must not smuggle a later sorry through the guard."""

    def _run(self, lean_source: str) -> subprocess.CompletedProcess[str]:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / ".github" / "scripts").mkdir(parents=True)
        shutil.copy(GUARD, root / ".github" / "scripts" / "main_guard.py")
        target_dir = root / "lean" / "GoldbachCircleToolkit"
        target_dir.mkdir(parents=True)
        (target_dir / "Test.lean").write_bytes(lean_source.encode("utf-8"))
        return subprocess.run(
            [sys.executable, str(root / ".github" / "scripts" / "main_guard.py")],
            cwd=root,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=120,
        )

    def test_guard_rejects_sorry_after_raw_string(self) -> None:
        proc = self._run('def s : String := r#"a"b"#' + EVIL_SUFFIX)
        combined = proc.stdout + proc.stderr
        self.assertNotEqual(proc.returncode, 0, combined)
        self.assertIn("LEAN SOUNDNESS", combined)
        self.assertIn("sorry", combined)

    def test_guard_accepts_raw_string_text(self) -> None:
        proc = self._run('def s : String := r"sorry is only text"\n')
        combined = proc.stdout + proc.stderr
        self.assertEqual(proc.returncode, 0, combined)


if __name__ == "__main__":
    unittest.main()

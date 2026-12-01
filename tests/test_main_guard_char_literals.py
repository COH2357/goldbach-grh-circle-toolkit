#!/usr/bin/env python3
"""Regression tests for .github/scripts/main_guard.py (Issue #65).

The Lean scanner used to treat the double quote inside a char literal like
'"' as the start of a string, blanking the rest of the file and hiding any
later sorry/axiom/native_decide from FORBIDDEN_LEAN_RE.

Run from the repository root:
  python -m unittest discover -s tests -p test_main_guard.py -v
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

EVIL = "def c : Char := " + chr(39) + chr(34) + chr(39) + "\n\ntheorem bad : False := sorry\n"


class ScannerTest(unittest.TestCase):
    """Unit tests for strip_lean_comments_and_strings()."""

    def test_char_literal_does_not_hide_sorry(self) -> None:
        stripped = mg.strip_lean_comments_and_strings(EVIL)
        self.assertTrue(mg.FORBIDDEN_LEAN_RE.search(stripped))

    def test_identifier_prime_keeps_following_tokens_visible(self) -> None:
        src = "theorem h" + chr(39) + " : True := trivial\n\ntheorem bad : False := sorry\n"
        stripped = mg.strip_lean_comments_and_strings(src)
        self.assertIn("h" + chr(39), stripped)
        self.assertTrue(mg.FORBIDDEN_LEAN_RE.search(stripped))

    def test_plain_string_still_masks_its_contents(self) -> None:
        src = "def s : String := " + chr(34) + "sorry" + chr(34) + "\n"
        self.assertFalse(mg.FORBIDDEN_LEAN_RE.search(mg.strip_lean_comments_and_strings(src)))

    def test_nested_block_comment_is_still_removed(self) -> None:
        src = "/- outer /- inner -/ outer -/\ntheorem bad : False := sorry\n"
        self.assertTrue(mg.FORBIDDEN_LEAN_RE.search(mg.strip_lean_comments_and_strings(src)))


class GuardCliTest(unittest.TestCase):
    """End-to-end: a temp repo whose only Lean file hides sorry behind a char literal."""

    def test_guard_rejects_char_literal_before_sorry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / ".github" / "scripts").mkdir(parents=True)
            shutil.copy(GUARD, root / ".github" / "scripts" / "main_guard.py")
            target_dir = root / "lean" / "GoldbachCircleToolkit"
            target_dir.mkdir(parents=True)
            (target_dir / "Evil.lean").write_text(EVIL, encoding="utf-8")

            proc = subprocess.run(
                [sys.executable, str(root / ".github" / "scripts" / "main_guard.py")],
                cwd=root,
                capture_output=True,
                text=True,
                timeout=120,
            )
            combined = proc.stdout + proc.stderr
            self.assertNotEqual(proc.returncode, 0, combined)
            self.assertIn("Evil.lean", combined)
            self.assertIn("sorry", combined)


if __name__ == "__main__":
    unittest.main()

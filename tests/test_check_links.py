#!/usr/bin/env python3
"""Regression tests for scripts/check_links.py.

Covers the happy path (same-directory, subdirectory, directory, and fragment
targets), broken-link reporting, fenced code blocks, the ignored-target list
(http/https/mailto/anchors/absolute paths), --root against synthetic fixtures,
--quiet, and the skipped cache directories.

Run from the repository root:
  python -m unittest discover -s tests -p test_check_links.py -v
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "check_links.py"


class CheckLinksCliTest(unittest.TestCase):
    """Black-box tests: run the CLI as a subprocess against a synthetic checkout."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.repo = Path(self._tmp.name) / "repo"
        self.repo.mkdir(parents=True)

    def write(self, rel: str, content: str) -> Path:
        """Write one fixture file, creating parent directories as needed."""
        path = self.repo / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
        return path

    def run_cli(self, *args: str, cwd: Path | str | None = None) -> subprocess.CompletedProcess:
        """Run the checker from an unrelated directory with an absolute script path."""
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(self.repo), *args],
            cwd=str(cwd if cwd is not None else self._tmp.name),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=120,
        )

    def test_valid_relative_links_exit_zero(self) -> None:
        """Same-directory, subdirectory, directory, image, and fragment targets are all valid."""
        self.write("sibling.md", "# Sibling\n")
        self.write("images/pic.png", "")
        (self.repo / "subdir").mkdir()
        self.write("sub/deep.md", "# Deep\n")
        self.write(
            "README.md",
            "\n".join(
                [
                    "[same](sibling.md)",
                    "![image](images/pic.png)",
                    "[directory](subdir/)",
                    "[fragment](sibling.md#section)",
                    "[nested](sub/deep.md#section)",
                ]
            )
            + "\n",
        )
        proc = self.run_cli()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stderr, "")
        self.assertIn("checked 5 links in 3 files, broken 0", proc.stdout)

    def test_broken_link_reports_path_line_and_target(self) -> None:
        """A missing target names the file, line, and target and exits 1."""
        self.write("good.md", "# Good\n\n[ok](good.md)\n[missing](missing.md#frag)\n")
        proc = self.run_cli()
        self.assertEqual(proc.returncode, 1)
        self.assertIn("good.md:4: missing.md#frag", proc.stdout)
        self.assertIn("checked 2 links in 1 files, broken 1", proc.stdout)

    def test_broken_image_is_reported(self) -> None:
        """Image links use the same existence check as inline links."""
        self.write("doc.md", "![alt](images/missing.png)\n")
        proc = self.run_cli()
        self.assertEqual(proc.returncode, 1)
        self.assertIn("doc.md:1: images/missing.png", proc.stdout)

    def test_fenced_code_blocks_are_ignored(self) -> None:
        """Links inside ``` and ~~~ fences are examples, not broken links."""
        self.write("target.md", "")
        self.write(
            "doc.md",
            "\n".join(
                [
                    "# Doc",
                    "```markdown",
                    "[fake](does-not-exist.md)",
                    "```",
                    "~~~",
                    "![fake](also-missing.png)",
                    "~~~",
                    "```",
                    "[still fake](still-missing.md)",
                    "```",
                    "",
                    "[real](target.md)",
                ]
            )
            + "\n",
        )
        proc = self.run_cli()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("checked 1 links in 2 files, broken 0", proc.stdout)

    def test_external_anchor_and_absolute_targets_are_ignored(self) -> None:
        """http/https/mailto, pure anchors, absolute paths, and empty targets are skipped."""
        self.write(
            "doc.md",
            "\n".join(
                [
                    "[web](https://example.com/a.md)",
                    "[plain](http://example.com/b.md)",
                    "[mail](mailto:someone@example.com)",
                    "[top](#top)",
                    "[absolute](/etc/passwd)",
                    "[empty]()",
                ]
            )
            + "\n",
        )
        proc = self.run_cli()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("checked 0 links in 1 files, broken 0", proc.stdout)

    def test_quiet_prints_only_summary(self) -> None:
        """--quiet suppresses per-link lines but keeps the summary and exit code."""
        self.write("doc.md", "[missing](missing.md)\n")
        proc = self.run_cli("--quiet")
        self.assertEqual(proc.returncode, 1)
        self.assertEqual(proc.stdout.strip(), "checked 1 links in 1 files, broken 1")

    def test_root_flag_works_from_unrelated_directory(self) -> None:
        """--root makes the checker independent of the real repository and the cwd."""
        self.write("sub/page.md", "[up](../README.md)\n")
        self.write("README.md", "# Root\n")
        elsewhere = Path(self._tmp.name) / "elsewhere"
        elsewhere.mkdir()
        proc = self.run_cli(cwd=elsewhere)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("checked 1 links in 2 files, broken 0", proc.stdout)

    def test_skipped_directories_are_not_scanned(self) -> None:
        """Markdown under .git/, __pycache__/, and node_modules/ is ignored."""
        for skipped in (".git", "__pycache__", "node_modules"):
            self.write(f"{skipped}/bad.md", "[broken](nope.md)\n")
        self.write("ok.md", "# OK\n")
        proc = self.run_cli()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("checked 0 links in 1 files, broken 0", proc.stdout)

    def test_unreadable_root_is_reported(self) -> None:
        """A bad --root exits 2 with a clear error instead of a traceback."""
        proc = subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(self.repo / "nope")],
            cwd=self._tmp.name,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=120,
        )
        self.assertEqual(proc.returncode, 2)
        self.assertIn("root is not a directory", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_unicode_markdown_does_not_crash(self) -> None:
        """UTF-8 text around links is read without a decoding error."""
        self.write("target.md", "")
        self.write("doc.md", "中文标题\n[链接](target.md)\n")
        proc = self.run_cli()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("broken 0", proc.stdout)


if __name__ == "__main__":
    unittest.main()

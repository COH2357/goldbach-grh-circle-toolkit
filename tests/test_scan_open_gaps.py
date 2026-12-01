#!/usr/bin/env python3
"""Regression tests for scripts/scan_open_gaps.py (Issue #29).

Covers the default gaps-metadata locations (the historical repo-root gaps.json
and the current upstream research/gaps.json), the explicit --gaps override,
and the failure paths that used to raise a bare traceback.

Run from the repository root:
  python -m unittest discover -s tests -p test_scan_open_gaps.py -v
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "scan_open_gaps.py"

GAPS = [
    {
        "id": "L-goldbach-open-one",
        "file": "lean/Conj/Open.lean",
        "imports": ["A.B"],
        "statement": "open statement one",
    },
    {
        "id": "L-goldbach-cut-deadbeef",
        "file": "lean/Conj/Cut.lean",
        "imports": [],
        "statement": "released cut",
    },
]


def write_gaps(path: Path, payload: object) -> None:
    """Write one gaps metadata file, creating parent directories as needed."""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")


class ScanOpenGapsCliTest(unittest.TestCase):
    """Black-box tests: run the CLI as a subprocess against a synthetic checkout."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.repo = Path(self._tmp.name) / "goldbach-proofs"
        (self.repo / "lean").mkdir(parents=True)

    def run_cli(self, *args: str, env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
        """Run the scanner from the temp directory with an absolute script path."""
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            cwd=self._tmp.name,
            env={**os.environ, **env} if env else None,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=120,
        )

    def test_research_gaps_json_is_found_by_default(self) -> None:
        """The current upstream layout (research/gaps.json) is probed automatically."""
        write_gaps(self.repo / "research" / "gaps.json", {"gaps": GAPS})
        proc = self.run_cli("--repo", str(self.repo))
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stderr, "")
        self.assertIn("Total in gaps.json: 2, missing on local checkout: 1", proc.stdout)
        self.assertIn("L-goldbach-open-one", proc.stdout)
        self.assertNotIn("L-goldbach-cut-deadbeef", proc.stdout)

    def test_checkout_root_gaps_json_takes_precedence(self) -> None:
        """The historical root layout wins when both candidate files exist."""
        write_gaps(self.repo / "gaps.json", {"gaps": GAPS[:1]})
        write_gaps(self.repo / "research" / "gaps.json", {"gaps": GAPS})
        proc = self.run_cli("--repo", str(self.repo))
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("Total in gaps.json: 1, missing on local checkout: 1", proc.stdout)

    def test_explicit_gaps_path_overrides_auto_detection(self) -> None:
        """--gaps selects a file even when both default locations are absent."""
        custom = Path(self._tmp.name) / "metadata" / "custom.json"
        write_gaps(custom, GAPS)
        proc = self.run_cli("--repo", str(self.repo), "--gaps", str(custom))
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("Total in custom.json: 2, missing on local checkout: 1", proc.stdout)

    def test_missing_gaps_metadata_lists_attempts_without_traceback(self) -> None:
        """No metadata anywhere: report every probe and exit non-zero, no traceback."""
        proc = self.run_cli("--repo", str(self.repo))
        self.assertEqual(proc.returncode, 2)
        self.assertEqual(proc.stdout, "")
        self.assertIn("no gaps metadata found", proc.stderr)
        self.assertIn(str(self.repo / "gaps.json"), proc.stderr)
        self.assertIn(str(self.repo / "research" / "gaps.json"), proc.stderr)
        self.assertIn("--gaps", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_missing_explicit_gaps_path_is_reported(self) -> None:
        """A wrong --gaps value names the path it tried instead of crashing."""
        missing = Path(self._tmp.name) / "nope.json"
        proc = self.run_cli("--repo", str(self.repo), "--gaps", str(missing))
        self.assertEqual(proc.returncode, 2)
        self.assertIn(str(missing), proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_malformed_json_is_reported_without_traceback(self) -> None:
        """Broken JSON produces one clear error line, not a stack trace."""
        broken = self.repo / "research" / "gaps.json"
        broken.parent.mkdir(parents=True)
        broken.write_text("{not json", encoding="utf-8")
        proc = self.run_cli("--repo", str(self.repo))
        self.assertEqual(proc.returncode, 2)
        self.assertIn("not valid JSON", proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)

    def test_unexpected_json_shape_is_reported(self) -> None:
        """A JSON value without a gap list is rejected with a clear message."""
        write_gaps(self.repo / "research" / "gaps.json", {"entries": []})
        proc = self.run_cli("--repo", str(self.repo))
        self.assertEqual(proc.returncode, 2)
        self.assertIn("does not contain a gap list", proc.stderr)

    def test_include_cuts_flag_keeps_cut_tasks(self) -> None:
        """--include-cuts lists L-goldbach-cut-* entries like any other gap."""
        write_gaps(self.repo / "research" / "gaps.json", {"gaps": GAPS})
        proc = self.run_cli("--repo", str(self.repo), "--include-cuts")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("Total in gaps.json: 2, missing on local checkout: 2", proc.stdout)
        self.assertIn("L-goldbach-cut-deadbeef", proc.stdout)

    def test_non_ascii_statements_survive_legacy_console_encoding(self) -> None:
        """Unicode statements must not raise UnicodeEncodeError under a legacy codec."""
        gaps = [
            {
                "id": "L-goldbach-unicode",
                "file": "lean/Conj/U.lean",
                "imports": [],
                "statement": "\u2200 \u03b5 > 0, \u2203 N",
            }
        ]
        write_gaps(self.repo / "research" / "gaps.json", {"gaps": gaps})
        proc = self.run_cli("--repo", str(self.repo), env={"PYTHONIOENCODING": "gbk"})
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertNotIn("Traceback", proc.stderr)
        self.assertIn("\u2200", proc.stdout)

    def test_check_module_works_without_gaps_metadata(self) -> None:
        """--check-module keeps working on a checkout that has no gaps.json at all."""
        (self.repo / "lean" / "Conj").mkdir(parents=True)
        (self.repo / "lean" / "Conjectures").mkdir(parents=True)
        (self.repo / "lean" / "Conj" / "A.lean").write_text(
            "import Conjectures.B\nimport Mathlib\n", encoding="utf-8"
        )
        (self.repo / "lean" / "Conjectures" / "B.lean").write_text(
            "import Conjectures.C\n", encoding="utf-8"
        )
        (self.repo / "lean" / "Conjectures" / "C.lean").write_text("", encoding="utf-8")
        proc = self.run_cli("--repo", str(self.repo), "--check-module", "Conj.A")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("Conj.A: 2 Conjectures.* transitive imports", proc.stdout)


if __name__ == "__main__":
    unittest.main()

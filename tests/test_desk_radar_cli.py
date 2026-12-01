#!/usr/bin/env python3
"""CLI regression tests for scripts/desk_radar.py (Issue #45).

The radar used to have no argument parser: importing or running it always
started a 90-round, 3-hour polling loop and opened scripts/radar.log at import
time. These tests pin the new, side-effect-free CLI surface without touching
the network.

Run from the repository root:
  python -m unittest discover -s tests -p test_desk_radar_cli.py -v
"""
from __future__ import annotations

import subprocess
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "scripts" / "desk_radar.py"

sys.path.insert(0, str(SCRIPT.parent))
import desk_radar  # noqa: E402


class DeskRadarParserTest(unittest.TestCase):
    """Argument parsing without any network or log-file side effect."""

    def test_import_does_not_open_a_log(self) -> None:
        self.assertIsNone(desk_radar.logf)

    def test_defaults_match_the_documented_single_snapshot(self) -> None:
        args = desk_radar.build_parser().parse_args([])
        self.assertEqual(args.interval, 120)
        self.assertEqual(args.rounds, 1)
        self.assertFalse(args.once)
        self.assertFalse(args.allow_loop)
        self.assertEqual(args.min_pts, 800)
        self.assertEqual(args.exclude_max, 1226)
        self.assertIsNone(args.log)

    def test_all_overrides_are_parsed(self) -> None:
        args = desk_radar.build_parser().parse_args(
            ["--interval", "5", "--rounds", "2", "--min-pts", "100", "--exclude-max", "200",
             "--log", "x.log", "--once", "--allow-loop"]
        )
        self.assertEqual(args.interval, 5)
        self.assertEqual(args.rounds, 2)
        self.assertEqual(args.min_pts, 100)
        self.assertEqual(args.exclude_max, 200)
        self.assertEqual(args.log, "x.log")
        self.assertTrue(args.once)
        self.assertTrue(args.allow_loop)


class DeskRadarCliTest(unittest.TestCase):
    """Black-box checks that never reach the network."""

    def run_cli(self, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=60,
        )

    def test_help_prints_usage_and_exits_zero(self) -> None:
        proc = self.run_cli("--help")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("usage:", proc.stdout)
        self.assertIn("--once", proc.stdout)
        self.assertIn("--interval", proc.stdout)

    def test_invalid_rounds_exits_two_without_polling(self) -> None:
        proc = self.run_cli("--rounds", "0")
        self.assertEqual(proc.returncode, 2)
        self.assertIn("--rounds must be positive", proc.stderr)
        self.assertNotIn("RADAR START", proc.stdout)

    def test_multi_round_requires_allow_loop(self) -> None:
        proc = self.run_cli("--rounds", "2")
        self.assertEqual(proc.returncode, 2)
        self.assertIn("--allow-loop", proc.stderr)
        self.assertNotIn("RADAR START", proc.stdout)

    def test_invalid_interval_exits_two_without_polling(self) -> None:
        proc = self.run_cli("--interval", "-1")
        self.assertEqual(proc.returncode, 2)
        self.assertIn("--interval must be positive", proc.stderr)
        self.assertNotIn("RADAR START", proc.stdout)


if __name__ == "__main__":
    unittest.main()

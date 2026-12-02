#!/usr/bin/env python3
"""Single-source-of-truth (SSOT) invariant tests for ``verify.py`` and
``scripts/to_delivery_fragment.py``.

Verifies that:
1. ``verify.discover_ordered_modules`` discovers every file under
   ``lean/GoldbachCircleToolkit/*.lean`` plus ``Examples`` in a valid topological
   import order (dependencies always precede dependents);
2. ``to_delivery_fragment.discover_toolkit_modules`` discovers the exact same
   pure-Mathlib module set without hardcoded list drift;
3. Circular toolkit imports raise a clear ``RuntimeError``;
4. Governance files (``.github/CODEOWNERS``, ``AGENTS.md``, ``SECURITY.md``)
   exist and protect the CI guard layer.

Run from the repository root:
  python -m unittest discover -s tests -p test_ssot_invariants.py -v
"""
from __future__ import annotations

import re
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"

for p in (str(REPO_ROOT), str(SCRIPTS_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import to_delivery_fragment as tdf  # noqa: E402
import verify as verify_mod  # noqa: E402


class SsotModuleDiscoveryTest(unittest.TestCase):
    def test_verify_and_fragment_discover_all_disk_modules(self) -> None:
        disk = {p.stem for p in (REPO_ROOT / "lean" / "GoldbachCircleToolkit").glob("*.lean")}
        self.assertTrue(disk)

        ordered = verify_mod.discover_ordered_modules(REPO_ROOT / "lean")
        self.assertEqual(ordered[-1][0], "Examples")
        verify_kits = [name.split(".", 1)[1] for name, _ in ordered[:-1]]
        self.assertEqual(set(verify_kits), disk)
        self.assertEqual(len(verify_kits), len(disk))

        frag_kits = tdf.discover_toolkit_modules(REPO_ROOT)
        self.assertEqual(set(frag_kits), disk)
        self.assertEqual(len(frag_kits), len(disk))

    def test_verify_module_order_respects_toolkit_imports(self) -> None:
        ordered = verify_mod.discover_ordered_modules(REPO_ROOT / "lean")
        pos = {mod_name: idx for idx, (mod_name, _) in enumerate(ordered)}
        import_re = re.compile(r"^\s*import\s+(GoldbachCircleToolkit\.[A-Za-z0-9_']+)\b")
        for mod_name, src in ordered:
            for line in src.read_text(encoding="utf-8").splitlines():
                m = import_re.match(line)
                if m:
                    dep = m.group(1)
                    self.assertIn(dep, pos, f"{mod_name} imports unknown module {dep}")
                    self.assertLess(
                        pos[dep],
                        pos[mod_name],
                        f"dependency {dep} must be built before {mod_name}",
                    )

    def test_discover_ordered_modules_detects_import_cycle(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean_root = Path(tmp) / "lean"
            kit = lean_root / "GoldbachCircleToolkit"
            kit.mkdir(parents=True)
            (kit / "A.lean").write_text("import GoldbachCircleToolkit.B\n", encoding="utf-8", newline="\n")
            (kit / "B.lean").write_text("import GoldbachCircleToolkit.A\n", encoding="utf-8", newline="\n")
            with self.assertRaises(RuntimeError):
                verify_mod.discover_ordered_modules(lean_root)

    def test_discover_ordered_modules_deduplicates_repeated_imports(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean_root = Path(tmp) / "lean"
            kit = lean_root / "GoldbachCircleToolkit"
            kit.mkdir(parents=True)
            (kit / "A.lean").write_text("import Mathlib\n", encoding="utf-8", newline="\n")
            (kit / "Z.lean").write_text("import Mathlib\n", encoding="utf-8", newline="\n")
            (kit / "B.lean").write_text(
                "import GoldbachCircleToolkit.A\n"
                "import GoldbachCircleToolkit.A\n"
                "import GoldbachCircleToolkit.Z\n",
                encoding="utf-8",
                newline="\n",
            )
            ordered = [name for name, _ in verify_mod.discover_ordered_modules(lean_root)]
            self.assertEqual(
                ordered,
                ["GoldbachCircleToolkit.A", "GoldbachCircleToolkit.Z", "GoldbachCircleToolkit.B"],
            )

    def test_governance_files_protect_ci_guard(self) -> None:
        codeowners = (REPO_ROOT / ".github" / "CODEOWNERS").read_text(encoding="utf-8")
        self.assertIn("/.github/ @Crescent12138", codeowners)
        self.assertIn("/verify.py @Crescent12138", codeowners)
        self.assertTrue((REPO_ROOT / "AGENTS.md").is_file())
        self.assertTrue((REPO_ROOT / "SECURITY.md").is_file())


if __name__ == "__main__":
    unittest.main()

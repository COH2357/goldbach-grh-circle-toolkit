#!/usr/bin/env python3
"""Regression tests for hardened Lean 4 lexer, soundness/RCE rules, Tier-2 handoff
safety, modern API key detection, and GitHub Actions workflow checks in
``.github/scripts/main_guard.py``.

Covers Issue #70 (nested interpolated strings) and closes modifier-prefixed axiom/unsafe,
direct kernel-axiom calls (`sorryAx`, `ofReduceBool`, `trustCompiler`), compile-time
meta-RCE primitives (`run_cmd`, `#eval`, `initialize`, `IO.Process`), guillemet
identifier desync, modern `sk-proj-`/`sk-ant-` secrets, quoted `uses:`, `docker://`,
`workflow_run`, and overly broad workflow write permissions.

Run from the repository root:
  python -m unittest discover -s tests -p test_main_guard_hardening.py -v
"""
from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Mapping

REPO_ROOT = Path(__file__).resolve().parents[1]
GUARD_PATH = REPO_ROOT / ".github" / "scripts" / "main_guard.py"

sys.path.insert(0, str(GUARD_PATH.parent))
import main_guard as mg  # noqa: E402

# Runtime-assembled tokens so this test file itself stays guard-clean.
SORRY = "so" + "rry"
SORRY_AX = "so" + "rryAx"
AXIOM = "ax" + "iom"
UNSAFE = "uns" + "afe"
IMPLEMENTED_BY = "implemented_" + "by"
EXTERN = "ex" + "tern"
OF_REDUCE_BOOL = "ofReduce" + "Bool"
TRUST_COMPILER = "trust" + "Compiler"
RUN_CMD = "run_" + "cmd"
HASH_EVAL = "#ev" + "al"
INIT_KW = "initial" + "ize"
BUILTIN_INIT = "builtin_initial" + "ize"
IO_PROCESS = "IO." + "Process"
IO_FS = "IO." + "FS"
IO_GET_ENV = "IO." + "getEnv"
WORKFLOW_RUN = "workflow_" + "run"
PINNED_SHA = "11d5960a326750d5838078e36cf38b85af677262"
DOCKER_DIGEST = "sha256:" + "a" * 64


def run_guard(files: Mapping[str, str | bytes]) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        guard_dest = root / ".github" / "scripts" / "main_guard.py"
        guard_dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(GUARD_PATH, guard_dest)
        for rel, payload in files.items():
            target = root / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            if isinstance(payload, bytes):
                target.write_bytes(payload)
            else:
                target.write_text(payload, encoding="utf-8", newline="\n")
        return subprocess.run(
            [sys.executable, str(guard_dest)],
            cwd=str(root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=120,
            check=False,
        )


def lean_has_forbidden(src: str) -> bool:
    return bool(mg.FORBIDDEN_LEAN_RE.search(mg.strip_lean_comments_and_strings(src)))


class StackInterpolationLexerTest(unittest.TestCase):
    """Stack-based lexer must scan code in interpolated holes without desync (Issue #70)."""

    def test_basic_interpolated_sorry_caught(self) -> None:
        for prefix in ("s!", "m!", "f!", "custom!"):
            with self.subTest(prefix=prefix):
                self.assertTrue(lean_has_forbidden(f'def x : String := {prefix}"{{{SORRY}}}"\n'))

    def test_nested_interpolation_with_tail_does_not_swallow_following_sorry(self) -> None:
        """Exact PoC that broke single-scalar brace tracking."""
        src = (
            'def x : String := s!"outer { s!"inner {1}" } tail"\n'
            f"theorem evil : False := {SORRY}\n"
        )
        self.assertTrue(lean_has_forbidden(src))

    def test_triple_nested_interpolation_and_record_braces(self) -> None:
        src = (
            'def x : String := s!"a { s!"b { { val := 1 }.val } c" } d"\n'
            f"theorem evil : False := {SORRY}\n"
        )
        self.assertTrue(lean_has_forbidden(src))

    def test_char_literal_closing_brace_inside_hole_does_not_close_hole(self) -> None:
        src = (
            "def x : String := s!\"{if ('}' : Char) = 'x' then "
            + SORRY
            + " else 0}\"\n"
        )
        self.assertTrue(lean_has_forbidden(src))

    def test_raw_string_with_brace_inside_hole_does_not_close_hole(self) -> None:
        src = f'def x : String := s!"{{ let _ := r#""}}"#; {SORRY} }}"\n'
        self.assertTrue(lean_has_forbidden(src))

    def test_comment_with_brace_inside_hole_does_not_close_hole(self) -> None:
        src = f'def x : String := s!"{{ 1 -- }}\n + {SORRY} }}"\n'
        self.assertTrue(lean_has_forbidden(src))

    def test_escaped_open_brace_remains_string_text(self) -> None:
        src = f'def x : String := s!"\\{{{SORRY}}}"\n'
        self.assertFalse(lean_has_forbidden(src))

    def test_plain_string_inside_hole_masks_text_and_braces(self) -> None:
        src = f'def x : String := s!"{{ if h then "{SORRY}" else "}}" }}"\ntheorem ok : True := trivial\n'
        self.assertFalse(lean_has_forbidden(src))

    def test_guillemet_identifier_with_quote_does_not_desync_lexer(self) -> None:
        src = f'def \u00aba"b\u00bb : Nat := 1\ntheorem evil : False := {SORRY}\n'
        self.assertTrue(lean_has_forbidden(src))

    def test_guillemet_identifier_preserves_line_numbers(self) -> None:
        src = 'def \u00aba"b\u00bb : Nat := 1\n\ntheorem t : True := trivial\n'
        stripped = mg.strip_lean_comments_and_strings(src)
        self.assertEqual(src.count("\n"), stripped.count("\n"))

    def test_guillemet_cannot_hide_forbidden_identifiers(self) -> None:
        cases = [
            f"theorem evil : False := \u00ab{SORRY_AX}\u00bb False false\n",
            f"theorem t : True := Lean.\u00ab{OF_REDUCE_BOOL}\u00bb rfl\n",
            f"theorem t : True := Lean.\u00ab{TRUST_COMPILER}\u00bb rfl\n",
            "def rce := IO.\u00abPro" + "cess\u00bb.output\n",
            "def rce := \u00abIO\u00bb.\u00abPro" + "cess\u00bb.output\n",
        ]
        for src in cases:
            with self.subTest(src=src.strip()):
                self.assertTrue(lean_has_forbidden(src))


class HardenedSoundnessAndRceTest(unittest.TestCase):
    """Modifier-prefixed axioms, direct kernel escapes, and compile-time RCE must fail."""

    def test_modifier_prefixed_axiom_and_unsafe_caught(self) -> None:
        cases = [
            f"private {AXIOM} bad : False\n",
            f"protected {AXIOM} bad : False\n",
            f"@[simp] {AXIOM} bad : False\n",
            f"noncomputable {UNSAFE} def f : Nat := 0\n",
            f"section s; {AXIOM} bad : False\n",
        ]
        for src in cases:
            with self.subTest(src=src.strip()):
                res = run_guard({"lean/GoldbachCircleToolkit/Bad.lean": src})
                self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                self.assertIn("[LEAN SOUNDNESS]", res.stderr)

    def test_direct_kernel_escape_and_meta_rce_caught(self) -> None:
        cases = [
            f"theorem t : False := {SORRY_AX} False false\n",
            f"theorem t : True := Lean.{OF_REDUCE_BOOL} rfl\n",
            f"theorem t : True := Lean.{TRUST_COMPILER} rfl\n",
            f"{RUN_CMD} pure ()\n",
            f"{HASH_EVAL} 1 + 1\n",
            f"{INIT_KW} pure ()\n",
            f"{BUILTIN_INIT} pure ()\n",
            f"def x := {IO_PROCESS}.output\n",
            f"def x := {IO_FS}.readFile\n",
            f"def x := {IO_GET_ENV}\n",
        ]
        for src in cases:
            with self.subTest(src=src.strip()):
                res = run_guard({"lean/GoldbachCircleToolkit/Evil.lean": src})
                self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                self.assertIn("[LEAN SOUNDNESS]", res.stderr)

    def test_handoff_lean_blocks_rce_and_unsafe_but_allows_research_proofs(self) -> None:
        safe = run_guard({
            "research_handoff/demo/Ok.lean": "theorem ok : 1 + 1 = 2 := by decide +kernel\n",
        })
        self.assertEqual(safe.returncode, 0, safe.stdout + safe.stderr)

        for target_path in ("research_handoff/demo/Evil.lean", "docs/attempts/demo/Evil.lean"):
            for src in (
                f"{RUN_CMD} {IO_PROCESS}.spawn\n",
                f"def leak := {IO_FS}.readFile\n",
                f"def env := {IO_GET_ENV}\n",
                f"{UNSAFE} def bad : Nat := 0\n",
                f"theorem bad : False := {SORRY_AX} False false\n",
                f"@[{IMPLEMENTED_BY} foo] def f : Nat := 0\n",
                f"{EXTERN} def g : Nat\n",
            ):
                with self.subTest(path=target_path, src=src.strip()):
                    res = run_guard({target_path: src})
                    self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                    self.assertIn("[LEAN SAFETY]", res.stderr)


class HardenedSecretAndWorkflowTest(unittest.TestCase):
    """Modern API key prefixes, quoted uses, docker pinning, workflow_run, write perms."""

    def test_modern_sk_proj_and_sk_ant_keys_caught(self) -> None:
        for key in (
            "sk" + "-proj-" + "A" * 24,
            "sk" + "-ant-api03-" + "B" * 24,
        ):
            with self.subTest(key=key[:12]):
                res = run_guard({"docs/leak.md": f"API_KEY={key}\n"})
                self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                self.assertIn("[POTENTIAL SECRET: OpenAI/API Secret Key]", res.stderr)

    def test_quoted_unpinned_uses_caught(self) -> None:
        for line in (
            '      - uses: "actions/checkout@v4"\n',
            "      - uses: 'actions/checkout@main'\n",
        ):
            with self.subTest(line=line.strip()):
                wf = f"name: ci\non: [push]\njobs:\n  b:\n    steps:\n{line}"
                res = run_guard({".github/workflows/ci.yml": wf})
                self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                self.assertIn("[WORKFLOW PINNING]", res.stderr)

    def test_docker_uses_requires_sha256_digest(self) -> None:
        bad = "name: ci\non: [push]\njobs:\n  b:\n    steps:\n      - uses: docker://alpine:3.19\n"
        res_bad = run_guard({".github/workflows/ci.yml": bad})
        self.assertEqual(res_bad.returncode, 1, res_bad.stdout + res_bad.stderr)
        self.assertIn("[WORKFLOW PINNING]", res_bad.stderr)

        good = f"name: ci\non: [push]\njobs:\n  b:\n    steps:\n      - uses: docker://alpine@{DOCKER_DIGEST}\n"
        res_good = run_guard({".github/workflows/ci.yml": good})
        self.assertEqual(res_good.returncode, 0, res_good.stdout + res_good.stderr)

    def test_workflow_run_trigger_and_write_permissions_blocked(self) -> None:
        wf_run = (
            f"name: ci\non:\n  {WORKFLOW_RUN}:\n    workflows: [Main]\n"
            f"jobs:\n  b:\n    steps:\n      - uses: actions/checkout@{PINNED_SHA}\n"
        )
        res_run = run_guard({".github/workflows/ci.yml": wf_run})
        self.assertEqual(res_run.returncode, 1, res_run.stdout + res_run.stderr)
        self.assertIn("[WORKFLOW SECURITY]", res_run.stderr)

        for perm_block in (
            "permissions: write-all\n",
            'permissions: "write-all"\n',
            "permissions: 'write-all'\n",
            "permissions:\n  contents: write\n",
            'permissions:\n  contents: "write"\n',
            "permissions:\n  pull-requests: write\n",
            "permissions:\n  id-token: write\n",
            "permissions:\n  issues: write\n",
            "permissions:\n  pages: write\n",
            "permissions:\n  discussions: write\n",
            "permissions: { contents: write }\n",
        ):
            with self.subTest(perm=perm_block.strip()):
                wf = (
                    f"name: ci\non: [push]\n{perm_block}"
                    f"jobs:\n  b:\n    steps:\n      - uses: actions/checkout@{PINNED_SHA}\n"
                )
                res = run_guard({".github/workflows/ci.yml": wf})
                self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                self.assertIn("[WORKFLOW PERMISSIONS]", res.stderr)


if __name__ == "__main__":
    unittest.main()

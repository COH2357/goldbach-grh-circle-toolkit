#!/usr/bin/env python3
"""Check the hand-written repository counts against the real ``lean/`` state.

The source of truth is derived from the repository, never from prose:

* **pure Mathlib modules** -- number of ``lean/GoldbachCircleToolkit/*.lean`` files;
* **declarations** -- length of ``AUDIT_DECLS`` in ``verify.py``; the file is parsed
  with :mod:`ast` and is never imported (importing would drag in the Lean toolchain);
* **Lean modules** -- pure Mathlib modules + 1 (``lean/Examples.lean``);
* **examples** -- top-level example declarations in ``lean/Examples.lean``.

An example declaration is a top-level ``theorem`` / ``lemma`` / ``def`` / ``abbrev``
whose name ends in ``Demo`` *or* that is directly preceded by an ``/-- Example`` doc
comment.  The doc-comment arm matters: README's count of 39 includes Example 1
(``fareyUnitIntegralOrderThree``), so a ``Demo``-only rule would undercount by one.

The hand-written sentences to compare live in :data:`CLAIMS`.  A sentence that is
not found is reported as ``未找到`` instead of being skipped silently.

Usage::

    python scripts/check_readme_counts.py
    python scripts/check_readme_counts.py --root /tmp/fixture --json

Exit codes: ``0`` every claim found and equal, ``1`` any mismatch or missing
sentence, ``2`` the truth could not be derived (for example a missing ``verify.py``).
"""
from __future__ import annotations

import argparse
import ast
import json
import re
import sys
from pathlib import Path

KIND_MODULES = "pure_mathlib_modules"
KIND_DECLARATIONS = "declarations"
KIND_LEAN_MODULES = "lean_modules"
KIND_EXAMPLES = "examples"

# (relative file, human label, kind, regular expression with one or more groups).
# Every group is a number that must equal the derived value for ``kind``.
# The patterns are deliberately narrow: they only match sentences that state a
# count of *this* repository (upstream counts such as "26 个官方圆法工具模块" or
# "25/25 公开声明" for TwistedPrimeSumGRH are out of scope).
CLAIMS: tuple[tuple[str, str, str, str], ...] = (
    # ---- README.md --------------------------------------------------------
    ("README.md", "功能分组标题模块数", KIND_MODULES,
     r"本仓\s*(\d+)\s*个纯 Mathlib 模块功能分组"),
    ("README.md", "清单标题模块数", KIND_MODULES,
     r"[（(]\s*(\d+)\s*大模块"),
    ("README.md", "verify.py 通过比（声明数）", KIND_DECLARATIONS,
     r"`verify\.py`\s*(\d+)\s*/\s*(\d+)\s*通过"),
    ("README.md", "local_check_proof 比（模块数）", KIND_MODULES,
     r"(\d+)\s*/\s*(\d+)\s*`local_check_proof`"),
    ("README.md", "端到端可编译调用示例数", KIND_EXAMPLES,
     r"(\d+)\s*个端到端可编译调用示例"),
    ("README.md", "覆盖全部纯 Mathlib 模块数", KIND_MODULES,
     r"覆盖全部\s*(\d+)\s*个纯 Mathlib 模块"),
    ("README.md", "自动编译 Lean 模块数", KIND_LEAN_MODULES,
     r"自动编译全部\s*\*\*(\d+)\s*个 Lean 模块\*\*"),
    ("README.md", "公开声明数（axioms 审计）", KIND_DECLARATIONS,
     r"\*\*(\d+)\s*条公开声明\*\*"),
    ("README.md", "无头交付复检比（模块数）", KIND_MODULES,
     r"`local_check_proof` 复检（(\d+)\s*/\s*(\d+)\s*全过）"),
    ("README.md", "import Mathlib 模块数", KIND_LEAN_MODULES,
     r"顺序编译全部\s*(\d+)\s*个 `import Mathlib` 模块"),
    ("README.md", "实测通过比（模块数）", KIND_MODULES,
     r"\*\*(\d+)\s*/\s*(\d+)\s*全部纯 Mathlib 模块实测通过\*\*"),
    ("README.md", "无头片段导出模块数", KIND_MODULES,
     r"导出全部\s*(\d+)\s*个无头交付片段"),
    # ---- ATTRIBUTION.md ---------------------------------------------------
    ("ATTRIBUTION.md", "端到端调用示例数", KIND_EXAMPLES,
     r"独立编写的\s*(\d+)\s*个端到端调用示例"),
    ("ATTRIBUTION.md", "示例覆盖模块数", KIND_MODULES,
     r"演示全部\s*(\d+)\s*个纯 Mathlib 模块"),
    ("ATTRIBUTION.md", "verify.py 自动编译 Lean 模块数", KIND_LEAN_MODULES,
     r"将全部\s*(\d+)\s*个 Lean 模块编译"),
    ("ATTRIBUTION.md", "公开声明数", KIND_DECLARATIONS,
     r"对\s*(\d+)\s*条公开声明执行"),
    # ---- docs/COMMUNITY_TOOLS_CATALOG.md ----------------------------------
    ("docs/tooling/COMMUNITY_TOOLS_CATALOG.md", "verify.py 三公理审计比（声明数）", KIND_DECLARATIONS,
     r"`verify\.py`\s*(\d+)\s*/\s*(\d+)\s*三公理审计"),
    ("docs/tooling/COMMUNITY_TOOLS_CATALOG.md", "to_delivery_fragment 守卫比（模块数）", KIND_MODULES,
     r"`to_delivery_fragment\.py`\s*(\d+)\s*/\s*(\d+)\s*`local_check_proof`"),
    ("docs/tooling/COMMUNITY_TOOLS_CATALOG.md", "无头交付模块数", KIND_MODULES,
     r"`to_delivery_fragment\.py`（(\d+)\s*/\s*(\d+)\s*模块过上游"),
    ("docs/tooling/COMMUNITY_TOOLS_CATALOG.md", "脚本表 verify.py 审计比（声明数）", KIND_DECLARATIONS,
     r"`verify\.py`（(\d+)\s*/\s*(\d+)\s*三公理审计）"),
    ("docs/tooling/COMMUNITY_TOOLS_CATALOG.md", "选型表 local_check_proof 比（模块数）", KIND_MODULES,
     r"(\d+)\s*/\s*(\d+)\s*过 `local_check_proof`"),
    # ---- docs/TOOLKIT_GUIDE.md -------------------------------------------
    ("docs/tooling/TOOLKIT_GUIDE.md", "决策图无头片段模块数", KIND_MODULES,
     r"to_delivery_fragment\.py\s*\((\d+)\s*/\s*(\d+)\)"),
    ("docs/tooling/TOOLKIT_GUIDE.md", "模块实测通过比", KIND_MODULES,
     r"全部\s*(\d+)\s*/\s*(\d+)\s*模块实测通过"),
    ("docs/tooling/TOOLKIT_GUIDE.md", "一键复验模块数", KIND_MODULES,
     r"一键复验[^\n]*?[（(]\s*(\d+)\s*模块、"),
    ("docs/tooling/TOOLKIT_GUIDE.md", "一键复验声明数", KIND_DECLARATIONS,
     r"一键复验[^\n]*?模块、\s*(\d+)\s*条声明"),
    ("docs/tooling/TOOLKIT_GUIDE.md", "local_check_proof 全过比（模块数）", KIND_MODULES,
     r"local_check_proof（(\d+)\s*/\s*(\d+)\s*全过）"),
)

TOP_LEVEL_DECL_RE = re.compile(
    r"^(?:(?:private|protected)[ \t]+)?(?:theorem|lemma|def|abbrev)[ \t]+([^\s:(]+)"
)


class DeriveError(RuntimeError):
    """The repository state cannot be turned into a trustworthy count."""


def _configure_stdout() -> None:
    """Keep Chinese diagnostics printable when stdout is a pipe (Windows cp936)."""
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8", errors="replace")
        except (AttributeError, ValueError):
            pass


def count_pure_mathlib_modules(root: Path) -> tuple[int, list[str]]:
    module_dir = root / "lean" / "GoldbachCircleToolkit"
    if not module_dir.is_dir():
        raise DeriveError(f"missing directory: {module_dir}")
    files = sorted(p.name for p in module_dir.glob("*.lean") if p.is_file())
    if not files:
        raise DeriveError(f"no .lean files under {module_dir}")
    return len(files), files


def _literal_list_length(node: ast.AST, source: Path) -> int:
    if isinstance(node, (ast.List, ast.Tuple)):
        return len(node.elts)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        return _literal_list_length(node.left, source) + _literal_list_length(node.right, source)
    raise DeriveError(f"{source}: AUDIT_DECLS is not a statically known list literal")


def count_audit_decls(verify_py: Path) -> int:
    if not verify_py.is_file():
        raise DeriveError(f"missing file: {verify_py}")
    try:
        source = verify_py.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(verify_py))
    except (OSError, SyntaxError) as exc:
        raise DeriveError(f"cannot parse {verify_py}: {exc}") from exc

    assignments: list[ast.AST] = []
    for node in tree.body:  # module level only
        value: ast.AST | None = None
        if isinstance(node, ast.Assign):
            value = node.value
        elif isinstance(node, ast.AnnAssign) and node.value is not None:
            value = node.value
        if value is None:
            continue
        targets = node.targets if isinstance(node, ast.Assign) else [node.target]
        if any(isinstance(t, ast.Name) and t.id == "AUDIT_DECLS" for t in targets):
            assignments.append(value)

    if not assignments:
        raise DeriveError(f"{verify_py}: no module-level AUDIT_DECLS assignment found")
    if len(assignments) > 1:
        raise DeriveError(f"{verify_py}: AUDIT_DECLS is assigned more than once")
    return _literal_list_length(assignments[0], verify_py)


def count_examples(examples_lean: Path) -> tuple[int, int]:
    """Return ``(examples, demo_suffixed)`` for top-level declarations.

    ``demo_suffixed`` is only diagnostics; the examples count also accepts a
    declaration introduced by an ``/-- Example`` doc comment even when its name
    does not end in ``Demo`` (Example 1 in this repository).
    """
    if not examples_lean.is_file():
        raise DeriveError(f"missing file: {examples_lean}")
    try:
        lines = examples_lean.read_text(encoding="utf-8").splitlines()
    except OSError as exc:
        raise DeriveError(f"cannot read {examples_lean}: {exc}") from exc

    examples = 0
    demo_suffixed = 0
    pending_example_doc = False
    for line in lines:
        stripped = line.lstrip()
        if stripped.startswith("/--"):
            # A new doc block starts; only its first line decides whether the
            # declaration that follows is an example.
            pending_example_doc = stripped.startswith("/-- Example")
        match = TOP_LEVEL_DECL_RE.match(line)
        if match is None:
            continue
        name = match.group(1)
        if name.endswith("Demo"):
            demo_suffixed += 1
        if pending_example_doc or name.endswith("Demo"):
            examples += 1
        pending_example_doc = False
    return examples, demo_suffixed


def derive_truth(root: Path) -> tuple[dict[str, int], dict[str, object]]:
    module_count, module_files = count_pure_mathlib_modules(root)
    declarations = count_audit_decls(root / "verify.py")
    examples, demo_suffixed = count_examples(root / "lean" / "Examples.lean")
    derived = {
        KIND_MODULES: module_count,
        KIND_DECLARATIONS: declarations,
        KIND_LEAN_MODULES: module_count + 1,
        KIND_EXAMPLES: examples,
    }
    details = {
        "module_files": module_files,
        "demo_suffixed_examples": demo_suffixed,
    }
    return derived, details


def check_claims(root: Path, derived: dict[str, int]) -> tuple[list[dict], list[dict], list[dict]]:
    checks: list[dict] = []
    mismatches: list[dict] = []
    missing: list[dict] = []

    files: dict[str, list[tuple[str, str, str, re.Pattern[str]]]] = {}
    for rel, label, kind, pattern in CLAIMS:
        files.setdefault(rel, []).append((label, kind, pattern, re.compile(pattern)))

    for rel, claims in files.items():
        path = root / rel
        if not path.is_file():
            missing.append({"file": rel, "label": "文件不存在", "kind": None, "expected": None})
            continue
        try:
            text = path.read_text(encoding="utf-8")
        except OSError as exc:
            missing.append({"file": rel, "label": f"无法读取: {exc}", "kind": None, "expected": None})
            continue

        for label, kind, pattern, compiled in claims:
            matches = list(compiled.finditer(text))
            if not matches:
                missing.append({
                    "file": rel,
                    "label": label,
                    "kind": kind,
                    "expected": derived[kind],
                })
                continue
            for match in matches:
                line_no = text.count("\n", 0, match.start()) + 1
                expected = derived[kind]
                found = [int(match.group(group)) for group in range(1, compiled.groups + 1)]
                # A ratio claim ("20/20") states the same quantity twice; both
                # numbers must agree with the derived value.
                record = {
                    "file": rel,
                    "line": line_no,
                    "label": label,
                    "kind": kind,
                    "expected": expected,
                    "found": found if len(found) > 1 else found[0],
                    "ok": all(number == expected for number in found),
                }
                checks.append(record)
                if not record["ok"]:
                    mismatches.append(record)

    return checks, mismatches, missing


def _print_human(
    root: Path,
    derived: dict[str, int],
    details: dict[str, object],
    checks: list[dict],
    mismatches: list[dict],
    missing: list[dict],
) -> None:
    module_files = details.get("module_files", [])
    print(
        f"derived from {root}: "
        f"{derived[KIND_MODULES]} pure-Mathlib modules "
        f"({len(module_files)} files under lean/GoldbachCircleToolkit/), "
        f"{derived[KIND_DECLARATIONS]} declarations, "
        f"{derived[KIND_LEAN_MODULES]} Lean modules, "
        f"{derived[KIND_EXAMPLES]} examples"
    )
    for record in mismatches:
        found = record["found"]
        found_text = "/".join(str(number) for number in found) if isinstance(found, list) else str(found)
        print(
            f"{record['file']}:{record['line']}: expected {record['expected']} (derived), "
            f"found {found_text}  [{record['label']}]"
        )
    for record in missing:
        expected = "" if record["expected"] is None else f"（expected {record['expected']} (derived)）"
        print(f"{record['file']}: 未找到「{record['label']}」句式{expected}")

    if mismatches or missing:
        print(
            f"FAIL: {len(mismatches)} mismatch(es), {len(missing)} missing phrase(s), "
            f"{len(checks)} claim number(s) checked.",
            file=sys.stderr,
        )
    else:
        print(f"OK: all {len(checks)} hand-written count claims match the derived truth.")


def main(argv: list[str] | None = None) -> int:
    _configure_stdout()
    parser = argparse.ArgumentParser(
        description="Check hand-written repository counts in README/ATTRIBUTION/docs "
        "against the real lean/ state.",
    )
    parser.add_argument(
        "--root",
        default=None,
        help="repository root to inspect (default: the checkout containing this script)",
    )
    parser.add_argument("--json", action="store_true", help="emit a machine-readable JSON report")
    args = parser.parse_args(argv)

    root = Path(args.root).resolve() if args.root else Path(__file__).resolve().parents[1]
    try:
        derived, details = derive_truth(root)
    except DeriveError as exc:
        print(f"error: {exc}", file=sys.stderr)
        if args.json:
            print(json.dumps({"ok": False, "root": str(root), "error": str(exc)}, ensure_ascii=False))
        return 2

    checks, mismatches, missing = check_claims(root, derived)
    ok = not mismatches and not missing

    if args.json:
        payload = {
            "ok": ok,
            "root": str(root),
            "derived": derived,
            "details": details,
            "checks": checks,
            "mismatches": mismatches,
            "missing": missing,
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        _print_human(root, derived, details, checks, mismatches, missing)

    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

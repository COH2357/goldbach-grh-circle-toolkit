#!/usr/bin/env python3
"""Strip file headers and local toolkit imports so GoldbachCircleToolkit modules
can be pasted directly into goldbach-proofs single-file submissions while passing
the upstream static guard (`tools/goldbach.py::local_check_proof`).

Background (see Issue #2):
  `local_check_proof` stops scanning `import` lines at the very first non-import
  line (e.g. a leading `/- Copyright ... -/` header block) and also forbids whole
  words such as `Lean`, `extern`, `import`, etc. anywhere after the import header
  (in both code and comments).

Usage:
  # Check and export all 21 pure-Mathlib toolkit modules against upstream guard:
  python scripts/to_delivery_fragment.py --all --repo <goldbach-proofs> --drop-header --out /tmp/frag

  # Export one or more specific modules (without needing goldbach-proofs repo):
  python scripts/to_delivery_fragment.py --module PolynomialEnergyKit --out /tmp/frag
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path


def discover_toolkit_modules(repo_root: Path | None = None) -> list[str]:
    """Discover all pure-Mathlib toolkit module names under ``lean/GoldbachCircleToolkit``.

    Uses ``docs/tool_catalog.json`` order when available and appends any newly added
    ``.lean`` files on disk in sorted order, eliminating manual list drift.
    """
    root = (repo_root or Path(__file__).resolve().parent.parent).resolve()
    kit_dir = root / "lean" / "GoldbachCircleToolkit"
    disk_modules = sorted(p.stem for p in kit_dir.glob("*.lean") if p.is_file()) if kit_dir.is_dir() else []
    disk_set = set(disk_modules)

    ordered: list[str] = []
    catalog_path = root / "docs" / "tool_catalog.json"
    if catalog_path.is_file():
        try:
            data = json.loads(catalog_path.read_text(encoding="utf-8"))
            for entry in data.get("entries", []):
                if entry.get("kind") != "lean":
                    continue
                path_val = str(entry.get("path", "")).replace("\\", "/")
                if path_val.startswith("lean/GoldbachCircleToolkit/") and path_val.endswith(".lean"):
                    stem = Path(path_val).stem
                    if stem in disk_set and stem not in ordered:
                        ordered.append(stem)
        except (OSError, json.JSONDecodeError, TypeError):
            pass

    for stem in disk_modules:
        if stem not in ordered:
            ordered.append(stem)
    return ordered


TOOLKIT_MODULES = discover_toolkit_modules()


def to_delivery_fragment(text: str, drop_header: bool = True, drop_local_imports: bool = True) -> str:
    """Return an LF-only delivery fragment suitable for pasting into a submission file."""
    text = text.lstrip("\ufeff")
    lines = text.replace("\r\n", "\n").replace("\r", "\n").splitlines()
    start_idx = 0
    if drop_header:
        for i, line in enumerate(lines):
            if line.startswith("import "):
                start_idx = i
                break

    out_lines: list[str] = []
    in_imports = True
    for line in lines[start_idx:]:
        if in_imports:
            if line.startswith("import "):
                if drop_local_imports and line.startswith("import GoldbachCircleToolkit."):
                    continue
                out_lines.append(line)
                continue
            if line.strip() == "":
                out_lines.append(line)
                continue
            in_imports = False
        out_lines.append(line)

    # Ensure at least `import Mathlib` appears on line 1 when standalone checking
    if not out_lines or not out_lines[0].startswith("import "):
        out_lines = ["import Mathlib", ""] + out_lines
    return "\n".join(out_lines).rstrip("\n") + "\n"


def main() -> int:
    repo_here = Path(__file__).resolve().parent.parent
    kit_dir = repo_here / "lean" / "GoldbachCircleToolkit"

    ap = argparse.ArgumentParser(
        description="Convert GoldbachCircleToolkit modules into local_check_proof-clean delivery fragments."
    )
    ap.add_argument("--all", action="store_true", help="Process all pure-Mathlib toolkit modules under lean/GoldbachCircleToolkit/")
    ap.add_argument("--module", action="append", default=[], help="Specific module name(s), e.g. PolynomialEnergyKit")
    ap.add_argument("--drop-header", action="store_true", default=True, help="Drop leading copyright/doc header before first import (default: True)")
    ap.add_argument("--keep-header", action="store_true", help="Keep the leading copyright/doc header instead of dropping it")
    ap.add_argument("--keep-local-imports", action="store_true", help="Keep `import GoldbachCircleToolkit.*` lines")
    ap.add_argument("--out", type=Path, default=None, help="Optional output directory to write fragment .lean files")
    ap.add_argument("--repo", type=Path, default=None, help="Optional goldbach-proofs repo root to run upstream local_check_proof")
    args = ap.parse_args()

    targets: list[str] = []
    if args.all:
        targets.extend(TOOLKIT_MODULES)
    for m in args.module:
        name = m[:-5] if m.endswith(".lean") else m
        if name not in targets:
            targets.append(name)
    if not targets:
        ap.error("Pass --all or at least one --module <Name>.")

    guard_fn = None
    repo_root = None
    if args.repo is not None:
        repo_root = args.repo.resolve()
        tools_dir = repo_root / "tools"
        if not (tools_dir / "goldbach.py").exists():
            print(f"ERROR: tools/goldbach.py not found under {repo_root}", file=sys.stderr)
            return 2
        sys.path.insert(0, str(tools_dir))
        import goldbach  # type: ignore
        guard_fn = goldbach.local_check_proof

    if args.out is not None:
        args.out.mkdir(parents=True, exist_ok=True)

    passed = 0
    failed = 0
    dummy_gap = {"id": "L-delivery-fragment-check", "imports": []}

    for name in targets:
        src = kit_dir / f"{name}.lean"
        if not src.exists():
            print(f"[MISS] {src}", file=sys.stderr)
            failed += 1
            continue
        frag = to_delivery_fragment(
            src.read_text(encoding="utf-8"),
            drop_header=not args.keep_header,
            drop_local_imports=not args.keep_local_imports,
        )
        frag_bytes = frag.encode("utf-8")
        if args.out is not None:
            (args.out / f"{name}.lean").write_bytes(frag_bytes)

        if guard_fn is not None and repo_root is not None:
            try:
                guard_fn(frag_bytes, dummy_gap, repo_root)
                print(f"[PASS] {name}.lean ({len(frag.splitlines())} lines)")
                passed += 1
            except SystemExit as e:
                print(f"[FAIL] {name}.lean: {e}", file=sys.stderr)
                failed += 1
        else:
            print(f"[OK]   {name}.lean ({len(frag.splitlines())} lines)")
            passed += 1

    print(f"\nSummary: {passed}/{passed + failed} passed")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())

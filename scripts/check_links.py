#!/usr/bin/env python3
"""Offline relative-link checker for the repository's Markdown files.

Scans every ``*.md`` file under the repository root (or ``--root``), parses
inline links ``[text](target)`` and images ``![alt](target)``, and verifies that
relative targets exist on disk. Nothing is fetched: the check is entirely local.

Skipped targets (never reported as broken):
  * ``http://`` / ``https://`` URLs and ``mailto:`` links;
  * pure anchors (``#section``);
  * absolute paths (``/...``);
  * empty targets.

Code inside fenced blocks (``` or ~~~) is ignored, so example links in
documentation do not fail the check. A relative target is resolved against the
directory containing the Markdown file; ``#fragment`` suffixes are stripped
before the existence check, and the target may be a file or a directory.

Usage:
    python scripts/check_links.py [--root PATH] [--quiet]

Output: one ``path:line: target`` line per broken link, then a summary
``checked N links in M files, broken K``. ``--quiet`` prints only the summary.
Exit code 1 when at least one link is broken, 0 otherwise.
"""
from __future__ import annotations

import argparse
import os
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SKIP_DIR_NAMES = {".git", "__pycache__", "node_modules"}
FENCE_RE = re.compile(r"^(`{3,}|~{3,})(.*)$")
# Inline link/image: [text](target) or ![alt](target), with an optional title.
LINK_RE = re.compile(r"!?\[[^\]]*\]\(\s*([^)\s]+?)(?:\s+(?:\"[^\"]*\"|'[^']*'))?\s*\)")


def iter_markdown(root: Path) -> list[Path]:
    """Return every Markdown file under ``root``, sorted, with cache dirs pruned."""
    found: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(name for name in dirnames if name not in SKIP_DIR_NAMES)
        for name in filenames:
            if name.endswith(".md"):
                found.append(Path(dirpath) / name)
    return sorted(found)


def _is_skipped(target: str) -> bool:
    """Return True when a target is external, an anchor, absolute, or empty."""
    if not target:
        return True
    lowered = target.lower()
    if lowered.startswith(("http://", "https://", "mailto:")):
        return True
    if target.startswith("#"):
        return True
    if target.startswith("/"):
        return True
    return False


def check_file(path: Path, root: Path) -> tuple[int, list[str]]:
    """Check one Markdown file and return (checked links, broken-link lines)."""
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError as exc:
        rel = path.relative_to(root).as_posix()
        return 0, [f"{rel}:1: <unreadable: {exc}>"]

    rel = path.relative_to(root).as_posix()
    base = path.parent
    checked = 0
    broken: list[str] = []
    fence: tuple[str, int] | None = None

    for lineno, line in enumerate(text.splitlines(), 1):
        stripped = line.lstrip()
        fence_match = FENCE_RE.match(stripped)
        if fence is None:
            if fence_match:
                marker = fence_match.group(1)
                fence = (marker[0], len(marker))
                continue
        else:
            if (
                fence_match
                and fence_match.group(1)[0] == fence[0]
                and len(fence_match.group(1)) >= fence[1]
                and not fence_match.group(2).strip()
            ):
                fence = None
            continue

        for match in LINK_RE.finditer(line):
            target = match.group(1)
            if _is_skipped(target):
                continue
            checked += 1
            local = target.split("#", 1)[0]
            if not local:
                continue
            if not (base / local).exists():
                broken.append(f"{rel}:{lineno}: {target}")
    return checked, broken


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Check relative links in the repository's Markdown files.")
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="repository root to scan (default: this repository)")
    parser.add_argument("--quiet", action="store_true", help="print only the summary line")
    args = parser.parse_args(argv)

    root = args.root.resolve()
    if not root.is_dir():
        print(f"error: root is not a directory: {root}", file=sys.stderr)
        return 2

    files = iter_markdown(root)
    checked_total = 0
    broken_total = 0
    for path in files:
        checked, broken = check_file(path, root)
        checked_total += checked
        broken_total += len(broken)
        if not args.quiet:
            for line in broken:
                print(line)

    print(f"checked {checked_total} links in {len(files)} files, broken {broken_total}")
    return 1 if broken_total else 0


if __name__ == "__main__":
    raise SystemExit(main())

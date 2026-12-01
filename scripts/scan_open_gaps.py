#!/usr/bin/env python3
"""Local gap & community-import closure scanner for goldbach-proofs checkouts.

Reads the gaps metadata (gaps.json at the checkout root, or research/gaps.json
on the current upstream layout) and lean/Conjectures/ in a local checkout to
list unresolved named (non-cut) gaps and inspect transitive community-module
import counts.

Independently authored; reads upstream metadata format from
CGandGameEngineLearner/goldbach-proofs.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)

# Probed in order so both the historical checkout-root layout and the current
# upstream research/gaps.json layout work without extra flags.
DEFAULT_GAPS_CANDIDATES = ("gaps.json", "research/gaps.json")


def module_to_path(lean_dir: Path, mod: str) -> Path:
    return lean_dir.joinpath(*mod.split(".")).with_suffix(".lean")


def community_closure(lean_dir: Path, root_mod: str, cache: dict[str, set[str]]) -> set[str]:
    if root_mod in cache:
        return cache[root_mod]
    p = module_to_path(lean_dir, root_mod)
    if not p.exists():
        cache[root_mod] = set()
        return set()
    seen: set[str] = set()
    stack = [root_mod]
    while stack:
        cur = stack.pop()
        cp = module_to_path(lean_dir, cur)
        if not cp.exists():
            continue
        for imp in IMPORT_RE.findall(cp.read_text(encoding="utf-8", errors="ignore")):
            if imp.startswith("Conjectures.") and imp not in seen:
                seen.add(imp)
                stack.append(imp)
    cache[root_mod] = seen
    return seen


def _configure_stdio() -> None:
    """Make Unicode gap statements printable on legacy Windows consoles (cp936/cp1252).

    When stdout is a pipe, Python picks the locale codec; some statements contain
    characters that codec cannot encode. Prefer UTF-8 and never crash on output.
    """
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is None:
            continue
        try:
            reconfigure(encoding="utf-8", errors="replace")
        except (ValueError, OSError):
            pass


def find_gaps_path(repo: Path, explicit: Path | None = None) -> tuple[Path | None, list[Path]]:
    """Return the gaps metadata file to read and every candidate that was tried.

    An explicit path (--gaps) wins when supplied; otherwise the default
    candidates are probed in order. The second element always lists the paths
    that were considered, so callers can report them when nothing was found.
    """
    if explicit is not None:
        return (explicit if explicit.is_file() else None), [explicit]
    attempts = [repo / rel for rel in DEFAULT_GAPS_CANDIDATES]
    for path in attempts:
        if path.is_file():
            return path, attempts
    return None, attempts


def load_gaps(path: Path) -> list[dict]:
    """Load the gap list from a bare JSON array or an object with a gaps array."""
    try:
        raw = json.loads(path.read_text(encoding="utf-8"))
    except OSError as exc:
        raise ValueError(f"cannot read {path}: {exc}") from exc
    except json.JSONDecodeError as exc:
        raise ValueError(f"{path} is not valid JSON: {exc}") from exc
    gaps = raw.get("gaps") if isinstance(raw, dict) else raw
    if not isinstance(gaps, list):
        raise ValueError(
            f"{path} does not contain a gap list "
            "(expected a JSON array or an object with a 'gaps' array)"
        )
    return gaps


def main() -> int:
    ap = argparse.ArgumentParser(description="List unresolved non-cut gaps and inspect community closure sizes")
    ap.add_argument("--repo", required=True, type=Path, help="Path to local goldbach-proofs checkout")
    ap.add_argument("--include-cuts", action="store_true", help="Include L-goldbach-cut-* tasks")
    ap.add_argument("--check-module", default=None, help="Print transitive Conjectures.* import closure for one module")
    ap.add_argument(
        "--gaps",
        type=Path,
        default=None,
        help="Path to the gaps metadata file (default: auto-detect <repo>/gaps.json, then <repo>/research/gaps.json)",
    )
    args = ap.parse_args()

    _configure_stdio()
    repo = args.repo.resolve()
    lean_dir = repo / "lean"

    if args.check_module:
        cl = sorted(community_closure(lean_dir, args.check_module, {}))
        print(f"{args.check_module}: {len(cl)} Conjectures.* transitive imports")
        for m in cl:
            print(" ", m)
        return 0

    explicit = args.gaps
    if explicit is not None:
        explicit = explicit.expanduser()
        if not explicit.is_absolute():
            explicit = Path.cwd() / explicit
    gaps_path, attempts = find_gaps_path(repo, explicit)
    if gaps_path is None:
        print(f"error: no gaps metadata found for {repo}", file=sys.stderr)
        for path in attempts:
            print(f"  tried: {path}", file=sys.stderr)
        print("hint: pass --gaps PATH to select the metadata file explicitly", file=sys.stderr)
        return 2
    try:
        gaps = load_gaps(gaps_path)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    missing = []
    for g in gaps:
        gid = g.get("id", "")
        if not args.include_cuts and "-cut-" in gid:
            continue
        rel = g.get("file", "")
        if rel and not (repo / rel).exists():
            missing.append(g)

    print(f"Total in {gaps_path.name}: {len(gaps)}, missing on local checkout: {len(missing)}")
    for g in missing:
        gid = g.get("id", "")
        imps = ",".join(g.get("imports", []))
        stmt = g.get("statement", "").replace("\n", " ")[:110]
        print(f"  {gid:52s} | {imps:20s} | {stmt}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

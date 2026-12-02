#!/usr/bin/env python3
"""Generate a lightweight scratch-only GRH axiom stub (.olean) for fast local Lean iteration.

WARNING:
  NEVER commit or submit the generated stub! CI always compiles against the real
  unconditional `Main.olean` / `Statements.olean` from `lsernau/grh-lean` migrated
  into `CGandGameEngineLearner/goldbach-proofs`.

Attribution:
  The statement signatures mirror `lean/Migrated/lsernau/grh-lean/grh_show_term/src/`
  (`Statements.lean`, `New/Reduction/OneSidedBound.lean`, `New/Main.lean`, `Main.lean`)
  by lsernau (migrated into `CGandGameEngineLearner/goldbach-proofs`).
  This builder script itself was written independently for local development speed.
"""
from __future__ import annotations

import argparse
import os
import subprocess
from pathlib import Path

from lean_project import find_exe, lake_lean_path, project_env

STATEMENTS_SRC = """import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation

-- SCRATCH-ONLY STUB mirroring lean/Migrated/lsernau/grh-lean/grh_show_term/src/Statements.lean
-- Credit: lsernau/grh-lean (migrated into CGandGameEngineLearner/goldbach-proofs).
-- NEVER commit or submit this stub.
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
"""

NEW_ONESIDED_SRC = """import Statements

-- SCRATCH-ONLY STUB mirroring lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Reduction/OneSidedBound.lean
-- Credit: lsernau/grh-lean (migrated into CGandGameEngineLearner/goldbach-proofs).
-- NEVER commit or submit this stub.
namespace New

axiom grh : DirichletLNonvanishingRightOfHalf

end New
"""

NEW_MAIN_SRC = """import New.Reduction.OneSidedBound

-- SCRATCH-ONLY STUB mirroring lean/Migrated/lsernau/grh-lean/grh_show_term/src/New/Main.lean
-- Credit: lsernau/grh-lean (migrated into CGandGameEngineLearner/goldbach-proofs).
-- NEVER commit or submit this stub.
axiom New.zeros_on_line (h : DirichletLNonvanishingRightOfHalf) : DirichletLZerosOnLine
axiom New.zeta_zeros_on_line (h : DirichletLNonvanishingRightOfHalf) : RiemannZetaZerosOnLine
"""

MAIN_SRC = """import Statements

-- SCRATCH-ONLY STUB mirroring lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean
-- Credit: lsernau/grh-lean (migrated into CGandGameEngineLearner/goldbach-proofs).
-- NEVER commit or submit this stub; CI compiles against the real unconditional Main.olean.
axiom riemannHypothesis : RiemannHypothesis
axiom riemannZeta_eq_zero_re : RiemannZetaZerosOnLine
axiom LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf
axiom LFunction_eq_zero_re : DirichletLZerosOnLine
axiom LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine
"""

STUB_MODULES: tuple[tuple[str, str], ...] = (
    ("Statements", STATEMENTS_SRC),
    ("New/Reduction/OneSidedBound", NEW_ONESIDED_SRC),
    ("New/Main", NEW_MAIN_SRC),
    ("Main", MAIN_SRC),
)


def main() -> int:
    ap = argparse.ArgumentParser(description="Build lightweight local GRH signature stub .oleans")
    ap.add_argument("--repo", required=True, type=Path, help="Path to local goldbach-proofs checkout")
    ap.add_argument("--out", required=True, type=Path, help="Output directory for stub .lean/.olean files")
    ap.add_argument("--cache-lean-path", type=Path, help="Optional file to cache base LEAN_PATH")
    ap.add_argument("--elan-home", type=Path, default=Path(os.environ["ELAN_HOME"]) if "ELAN_HOME" in os.environ else None)
    args = ap.parse_args()

    lean_dir = args.repo.resolve() / "lean"
    out_dir = args.out.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    env = project_env(lean_dir, args.elan_home)
    lake_exe = find_exe("lake", args.elan_home)
    lean_exe = find_exe("lean", args.elan_home)
    base_lean_path = lake_lean_path(
        lean_dir, env, lake_exe, args.cache_lean_path, read_cache=False, write_cache=True
    )

    for mod, src_text in STUB_MODULES:
        src = out_dir / f"{mod}.lean"
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_bytes(src_text.encode("utf-8"))

    env["LEAN_PATH"] = str(out_dir) + os.pathsep + base_lean_path

    for mod, _ in STUB_MODULES:
        src = out_dir / f"{mod}.lean"
        olean = out_dir / f"{mod}.olean"
        print(f"Building {mod}.olean ...")
        subprocess.run([lean_exe, "-R", str(out_dir), "-o", str(olean), str(src)], cwd=lean_dir, env=env, check=True)
        print(f"  OK: {olean} ({olean.stat().st_size:,d} bytes)")

    print("Done. Remember: NEVER commit or submit the stub directory!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

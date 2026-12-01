/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

窗口素数幂污染修正：任意子窗口上 von Mangoldt 权与素数权之差不超过 `4 * sqrt n * (log n)^2`。

Windowed prime-power correction for von Mangoldt Goldbach convolutions.

Contents:
  - `window_correction_le`: for every `n >= 4` and every `W` contained in
    `range (n + 1)`, the von Mangoldt Goldbach sum over `W` minus the prime-log
    Goldbach sum over `W` is at most `4 * sqrt n * (log n)^2`, where
    `w k = if Nat.Prime k then log k else 0`.
  - `window_correction_ico_le`: the same window difference on the frozen window
    `Ico (n / 2) (n / 2 + n / 8)` is at most `8 * sqrt n * (log n)^2`.

Proof idea: `vonMangoldt >= w >= 0` termwise, and `vonMangoldt k = w k` unless `k` is a
*proper* prime power (`IsPrimePow k` and not `Nat.Prime k`). Hence the difference splits as
`(vonMangoldt m - w m) * vonMangoldt (n - m) + w m * (vonMangoldt (n - m) - w (n - m))`,
and each factor `vonMangoldt k - w k` is the nonnegative weight
`f k = if IsPrimePow k and not Nat.Prime k then vonMangoldt k else 0` supported on proper
prime powers. Bounding `vonMangoldt (n - m) <= log n` and `w m <= log n` reduces the window
difference to `(log n) * (sum f over W + sum (f (n - .)) over W)`. Both window sums are
dominated by the full sum `sum_{k <= n} f k`, which is exactly Chebyshev's `psi - theta` and
is therefore `<= 2 * sqrt n * log n` (`Chebyshev.psi_sub_theta_le`). The total is
`2 (log n) * 2 sqrt n log n = 4 sqrt n (log n)^2`. No Goldbach input is used: the correction
is a prime-power *counting* statement.

Attribution: independently authored for this toolkit (zero upstream module dependencies,
pure Mathlib). The window form sharpens the platform `ProperPowerCorrection` target from
`C * sqrt n * (log n)^3` to `4 * sqrt n * (log n)^2`, and localizes
`PlancherelMellinPrimeKit.mangoldtConv_le_primePairCount` (a full-range trimming bound)
to an arbitrary subwindow.
Depends ONLY on Mathlib (zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib

section WindowCorrectionKitSection

open Finset
open scoped BigOperators ArithmeticFunction

namespace GoldbachCircleToolkit

/-! ## Section 1: Windowed Prime-Power Correction -/

/-- **Window prime-power correction, general form.**
For any set `W` of naturals below `n`, the von Mangoldt Goldbach sum minus the prime-log
Goldbach sum over `W` is at most `4 * sqrt n * (log n)^2`.  (The von Mangoldt side can only
be bigger, so the difference is nonnegative, but only the upper bound is needed.) -/
theorem window_correction_le (n : ℕ) (hn : 4 ≤ n) (W : Finset ℕ)
    (hWsub : W ⊆ Finset.range (n + 1)) :
    (∑ m ∈ W,
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m)) -
      (∑ m ∈ W,
        (if Nat.Prime m then Real.log (m : ℝ) else 0) *
          (if Nat.Prime (n - m) then Real.log ((n - m : ℕ) : ℝ) else 0)) ≤
      (4 : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ) := by
  let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
  let f : ℕ → ℝ :=
    fun k => if IsPrimePow k ∧ ¬ Nat.Prime k then ArithmeticFunction.vonMangoldt k else 0
  change (∑ m ∈ W, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m)) -
      (∑ m ∈ W, w m * w (n - m)) ≤
    (4 : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ)
  -- ## basic facts about `Λ`, `w` and the proper-prime-power weight `f`
  have hΛ_nonneg : ∀ k : ℕ, (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt k := fun k =>
    ArithmeticFunction.vonMangoldt_nonneg
  have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := by
    intro k
    dsimp only [f]
    split_ifs with h
    · exact hΛ_nonneg k
    · exact le_rfl
  have hw_le : ∀ k : ℕ, w k ≤ ArithmeticFunction.vonMangoldt k := by
    intro k
    by_cases hk : Nat.Prime k
    · simp [w, hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
    · simp [w, hk, hΛ_nonneg k]
  have hdiff : ∀ k : ℕ, ArithmeticFunction.vonMangoldt k - w k = f k := by
    intro k
    by_cases hk : Nat.Prime k
    · simp [w, f, hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
    · by_cases hkpp : IsPrimePow k
      · simp [w, f, hk, hkpp]
      · have hzero : ArithmeticFunction.vonMangoldt k = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hkpp
        simp [w, f, hk, hkpp, hzero]
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hΛ_log : ∀ k : ℕ, k ≤ n → ArithmeticFunction.vonMangoldt k ≤ Real.log (n : ℝ) := by
    intro k hk
    trans Real.log (k : ℝ)
    · exact ArithmeticFunction.vonMangoldt_le_log
    · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · simp [hlog_nonneg]
      · exact Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hk)
  have hw_log : ∀ k : ℕ, k ≤ n → w k ≤ Real.log (n : ℝ) := by
    intro k hk
    by_cases hkprime : Nat.Prime k
    · have hkpos : 0 < (k : ℝ) := by exact_mod_cast hkprime.pos
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      simpa [w, hkprime] using Real.log_le_log hkpos hkn
    · simp [w, hkprime, hlog_nonneg]
  have hWle : ∀ m ∈ W, m ≤ n := by
    intro m hm
    have := hWsub hm
    simpa using this
  -- ## termwise bound
  have hterm : ∀ m ∈ W,
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m) -
          w m * w (n - m) ≤
        f m * Real.log (n : ℝ) + Real.log (n : ℝ) * f (n - m) := by
    intro m hm
    have hmn : m ≤ n := hWle m hm
    have hqn : n - m ≤ n := Nat.sub_le _ _
    have hb : ArithmeticFunction.vonMangoldt (n - m) ≤ Real.log (n : ℝ) := hΛ_log _ hqn
    have ha : w m ≤ Real.log (n : ℝ) := hw_log m hmn
    have hf1 : 0 ≤ f m := hf_nonneg m
    have hf2 : 0 ≤ f (n - m) := hf_nonneg _
    have key : ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m) -
        w m * w (n - m) = f m * ArithmeticFunction.vonMangoldt (n - m) + w m * f (n - m) := by
      rw [← hdiff m, ← hdiff (n - m)]
      ring
    rw [key]
    have s1 : f m * ArithmeticFunction.vonMangoldt (n - m) ≤ f m * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hb hf1
    have s2 : w m * f (n - m) ≤ Real.log (n : ℝ) * f (n - m) :=
      mul_le_mul_of_nonneg_right ha hf2
    linarith
  -- ## split the difference into the two contamination sums
  have hD_le :
      (∑ m ∈ W, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m)) -
          (∑ m ∈ W, w m * w (n - m)) ≤
        (∑ m ∈ W, f m) * Real.log (n : ℝ) +
          Real.log (n : ℝ) * (∑ m ∈ W, f (n - m)) := by
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ m ∈ W, (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m) -
          w m * w (n - m)))
          ≤ ∑ m ∈ W, (f m * Real.log (n : ℝ) + Real.log (n : ℝ) * f (n - m)) :=
            Finset.sum_le_sum hterm
      _ = (∑ m ∈ W, f m) * Real.log (n : ℝ) +
            Real.log (n : ℝ) * (∑ m ∈ W, f (n - m)) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
  -- ## both window sums are dominated by the full sum
  have hS1 : (∑ m ∈ W, f m) ≤ ∑ k ∈ Finset.range (n + 1), f k :=
    Finset.sum_le_sum_of_subset_of_nonneg hWsub (fun k _ _ => hf_nonneg k)
  have hS2' : (∑ m ∈ W, f (n - m)) ≤ ∑ k ∈ Finset.range (n + 1), f (n - k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hWsub (fun k _ _ => hf_nonneg (n - k))
  have hrefl : (∑ k ∈ Finset.range (n + 1), f (n - k)) = ∑ k ∈ Finset.range (n + 1), f k := by
    rw [← Finset.sum_range_reflect f (n + 1)]
    simp
  have hS2 : (∑ m ∈ W, f (n - m)) ≤ ∑ k ∈ Finset.range (n + 1), f k := by
    rw [← hrefl]
    exact hS2'
  -- ## the full sum is Chebyshev's `ψ - θ`
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hS_le_psi : (∑ k ∈ Finset.range (n + 1), f k) ≤
      Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime (x := (n : ℝ)), Nat.floor_natCast]
    rw [show (∑ k ∈ Finset.range (n + 1), f k) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k),
          ArithmeticFunction.vonMangoldt k by
      simp [f, Finset.sum_filter]]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hk2 : 2 ≤ k := hk.2.1.two_le
      have hkn : k ≤ n := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hk.2.2⟩
    · intro k _ _
      exact hΛ_nonneg k
  have hS_bound : (∑ k ∈ Finset.range (n + 1), f k) ≤ 2 * √(n : ℝ) * Real.log (n : ℝ) :=
    le_trans hS_le_psi (Chebyshev.psi_sub_theta_le hn1)
  -- ## assemble the constants: `D <= 2 (log n) S <= 4 sqrt n (log n)^2`
  have hfin : (∑ m ∈ W, f m) * Real.log (n : ℝ) +
      Real.log (n : ℝ) * (∑ m ∈ W, f (n - m)) ≤
      (4 : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ) := by
    have hL := hlog_nonneg
    have h1 : (∑ m ∈ W, f m) * Real.log (n : ℝ) ≤
        (∑ k ∈ Finset.range (n + 1), f k) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hS1 hL
    have h2 : Real.log (n : ℝ) * (∑ m ∈ W, f (n - m)) ≤
        Real.log (n : ℝ) * (∑ k ∈ Finset.range (n + 1), f k) :=
      mul_le_mul_of_nonneg_left hS2 hL
    have h3 : 2 * Real.log (n : ℝ) * (2 * √(n : ℝ) * Real.log (n : ℝ)) =
        4 * (√(n : ℝ) * (Real.log (n : ℝ) * Real.log (n : ℝ))) := by ring
    have h4 : (4 : ℝ) * (√(n : ℝ) * (Real.log (n : ℝ) * Real.log (n : ℝ))) ≤
        (4 : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ) := by
      have hsq : (Real.log (n : ℝ)) ^ (2 : ℕ) = Real.log (n : ℝ) * Real.log (n : ℝ) := by ring
      rw [hsq]
      exact le_of_eq (by ring)
    nlinarith [h1, h2, h3, h4]
  linarith [hD_le, hfin]

/-- **Window `Ico (n / 2) (n / 2 + n / 8)` frozen form.**  For every `n >= 4` the von
Mangoldt Goldbach convolution over `[n / 2, n / 2 + n / 8)` exceeds the prime-log one by at
most `8 * sqrt n * (log n)^2`.  This weakens the constant `4` of `window_correction_le` to
`8` on the window used by the minor-arc correction step. -/
theorem window_correction_ico_le :
    ∀ (n : ℕ), 4 ≤ n →
      (∑ m ∈ Finset.Ico (n / 2) (n / 2 + n / 8),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m)) -
      (∑ m ∈ Finset.Ico (n / 2) (n / 2 + n / 8),
        (if Nat.Prime m then Real.log (m : ℝ) else 0) *
          (if Nat.Prime (n - m) then Real.log ((n - m : ℕ) : ℝ) else 0)) ≤
      (8 : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ) := by
  intro n hn
  have hW : Finset.Ico (n / 2) (n / 2 + n / 8) ⊆ Finset.range (n + 1) := by
    intro m hm
    simp only [Finset.mem_Ico] at hm
    simp only [Finset.mem_range]
    have h2 : n / 2 + n / 8 ≤ n := by omega
    omega
  refine le_trans (window_correction_le n hn _ hW) ?_
  have hs : (0 : ℝ) ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hl : (0 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  nlinarith [mul_nonneg hs (sq_nonneg (Real.log (n : ℝ))), sq_nonneg (Real.log (n : ℝ))]

end GoldbachCircleToolkit

end WindowCorrectionKitSection

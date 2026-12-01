/-
Task `L-goldbach-cut-b664f921e8f212184b4e75cd` (odd-character-interference):
structural layer.

Contents (all sorry-free):

* `BH_eq`      : `2^(k/4-3) * 2^(k-k/4) = 2^(k-3)` for `k ≥ 12`.
* `pow_two_div_two` : `2^k / 2 = 2^(k-1)` for `k ≥ 1`.
* `sum_range_mul_range` : regrouping of a double range sum along the division
  algorithm (the abstract content of the tiling).
* `tiling`     : the exact-summand bijection: the `B × H` block
  `(j,s) ↦ 2^k/2 + j*2^(k-k/4) + s` enumerates the window
  `[2^k/2, 2^k/2 + 2^(k-3))` without overlap and without gaps.
* `target_of_window` : if the von Mangoldt bilinear mass on the central window
  `[2^(k-1), 2^(k-1) + 2^(k-3))` is at least `(8951/80000 + 1/1000)·2^k`
  for all large `k`, then the frozen proposition of the task holds.

The frozen proposition is *not* proved here: the window floor is a hypothesis
(conjectural, `P(k)/2^k ≈ 0.165` numerically vs. threshold `0.1128875`).
-/
import Mathlib

open scoped BigOperators
open Finset

noncomputable section

namespace GoldbachCut

/-! ## Elementary arithmetic of the dyadic scales -/

/-- For `k ≥ 12` the block count times the block width is `2^(k-3)`,
i.e. the blocks exactly fill a window of length `n/8`. -/
lemma BH_eq (k : ℕ) (hk : 12 ≤ k) :
    (2 : ℕ) ^ (k / 4 - 3) * 2 ^ (k - k / 4) = 2 ^ (k - 3) := by
  rw [← pow_add]
  congr 1
  omega

/-- `2^k / 2 = 2^(k-1)` in `ℕ`. -/
lemma pow_two_div_two (k : ℕ) (hk : 1 ≤ k) : (2 : ℕ) ^ k / 2 = 2 ^ (k - 1) := by
  have hk' : (2 : ℕ) ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hk', Nat.mul_comm (2 ^ (k - 1)) 2]
  exact Nat.mul_div_right _ (by norm_num : 0 < 2)

/-- The threshold really is `0.1128875`. -/
example : ((8951 : ℝ) / 80000 + 1 / 1000) = 0.1128875 := by norm_num

/-! ## Regrouping a double range sum -/

/-- The division algorithm regroups a double range sum into a single one. -/
lemma sum_range_mul_range {M : Type*} [AddCommMonoid M] (G : ℕ → M) (a b : ℕ) (hb : 0 < b) :
    ∑ j ∈ Finset.range a, ∑ s ∈ Finset.range b, G (j * b + s)
      = ∑ q ∈ Finset.range (a * b), G q := by
  have hprod : ∑ p ∈ (Finset.range a) ×ˢ (Finset.range b), G (p.1 * b + p.2)
      = ∑ j ∈ Finset.range a, ∑ s ∈ Finset.range b, G (j * b + s) := by
    rw [Finset.sum_product]
  rw [← hprod]
  refine Finset.sum_nbij' (fun p : ℕ × ℕ => p.1 * b + p.2) (fun q : ℕ => (q / b, q % b))
    ?_ ?_ ?_ ?_ ?_
  · -- the block index lands in `range (a*b)`
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]
    obtain ⟨h1, h2⟩ := hp
    have h3 : p.1 * b + p.2 < (p.1 + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h3 (Nat.mul_le_mul_right b (by omega))
  · -- the division algorithm lands back in the block box
    intro q hq
    rw [Finset.mem_range] at hq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨(Nat.div_lt_iff_lt_mul hb).mpr hq, Nat.mod_lt q hb⟩
  · -- left inverse
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    obtain ⟨h1, h2⟩ := hp
    have hdiv : (p.1 * b + p.2) / b = p.1 := by
      rw [Nat.mul_comm p.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt h2, Nat.add_zero]
    have hmod : (p.1 * b + p.2) % b = p.2 := by
      rw [Nat.add_comm (p.1 * b) p.2, Nat.mul_comm p.1 b, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h2]
    rw [hdiv, hmod]
  · -- right inverse
    intro q hq
    rw [Finset.mem_range] at hq
    show (q / b) * b + q % b = q
    rw [Nat.mul_comm (q / b) b]
    exact Nat.div_add_mod q b
  · -- the summands agree
    intro p hp
    rfl

/-! ## The tiling identity for the frozen window -/

/-- **Tiling.** For `k ≥ 12` the map `(j,s) ↦ 2^k/2 + j·2^(k-k/4) + s` is a
bijection from `range 2^(k/4-3) × range 2^(k-k/4)` onto the half-open window
`[2^k/2, 2^k/2 + 2^(k-3))`. Hence any sum over the blocks is the sum over the
window with no multiplicity. -/
theorem tiling (k : ℕ) (hk : 12 ≤ k) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 ^ (k / 4 - 3)),
        ∑ s ∈ Finset.range (2 ^ (k - k / 4)), F (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s)
      = ∑ m ∈ Finset.Ico (2 ^ k / 2) (2 ^ k / 2 + 2 ^ (k - 3)), F m := by
  have hH : 0 < 2 ^ (k - k / 4) := by positivity
  have hsub : 2 ^ k / 2 + 2 ^ (k - 3) - 2 ^ k / 2 = 2 ^ (k - 3) := by
    generalize 2 ^ k / 2 = A
    generalize 2 ^ (k - 3) = B
    omega
  rw [Finset.sum_Ico_eq_sum_range, hsub, ← BH_eq k hk]
  rw [← sum_range_mul_range (fun q => F (2 ^ k / 2 + q)) (2 ^ (k / 4 - 3)) (2 ^ (k - k / 4)) hH]
  simp only [Nat.add_assoc]

/-! ## The conditional reduction -/

/-- **Reduction.** A uniform lower bound of `(8951/80000 + 1/1000)·2^k` for the
von Mangoldt bilinear mass on the central window implies the frozen
proposition of the task (after replacing the block double sum by the window
sum via `tiling`). -/
theorem target_of_window
    (h : ∃ K : ℕ, ∀ k ≥ K,
      ((8951 : ℝ) / 80000 + 1 / 1000) * (2 : ℝ) ^ k ≤
        ∑ m ∈ Finset.Ico (2 ^ (k - 1)) (2 ^ (k - 1) + 2 ^ (k - 3)),
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (2 ^ k - m)) :
    ∃ (x1 : ℕ), ∀ x2 ≥ x1,
      have x4 : ℕ := (2 : ℕ) ^ x2
      have x5 : ℕ := (2 : ℕ) ^ (x2 - x2 / (4 : ℕ))
      have x6 : ℕ := (2 : ℕ) ^ (x2 / (4 : ℕ) - (3 : ℕ))
      have x7 : ℕ → ℕ → ℕ := fun (x7 x8 : ℕ) => x4 / (2 : ℕ) + x7 * x5 + x8
      (8951 : ℝ) * ↑x4 / (80000 : ℝ) + ↑x4 / (1000 : ℝ) ≤
        ∑ x8 ∈ Finset.range x6, ∑ x9 ∈ Finset.range x5,
          ArithmeticFunction.vonMangoldt (x7 x8 x9) *
            ArithmeticFunction.vonMangoldt (x4 - x7 x8 x9) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨max K 12, ?_⟩
  intro k hk
  have hkK : K ≤ k := (le_max_left K 12).trans hk
  have hk12 : 12 ≤ k := (le_max_right K 12).trans hk
  dsimp only
  rw [tiling k hk12
    (fun m => ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (2 ^ k - m))]
  rw [pow_two_div_two k (by omega)]
  have hx : (((2 : ℕ) ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
  rw [hx]
  linarith [hK k hkK]

end GoldbachCut

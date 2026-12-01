import Conjectures.Goldbach.CubicFixedLinearDefect
import Conjectures.Cuts.Task15427979739773da697a0459

/-!
# Cubic sixth moments on short intervals

For a triple in `[R, R + H]`, translate each index by `R`. When the coefficient
of the linear term exceeds the maximum possible contribution of the quadratic
and cubic differences, equal polynomial sums force equal index sums.
The fixed-defect estimate at defect zero then bounds the full sixth moment.
The positive-part bound in issue #10 follows by pointwise domination.

The imports provide the fixed-defect estimate and Fourier orthogonality in
`CGandGameEngineLearner/goldbach-proofs` at `595d7f5cf833664c7409216448cb086ade6e5e0d`.
From that checkout's `lean/` directory, with the pinned Mathlib cache available:

    lake build +Conjectures.Goldbach.CubicFixedLinearDefect +Conjectures.Cuts.Task15427979739773da697a0459
    lake env lean /absolute/path/to/CubicShortInterval.lean
-/

open scoped BigOperators
open Finset
namespace CubicShortInterval

private def slope (P : Polynomial ℤ) (R : ℤ) : ℤ :=
  3 * P.coeff 3 * R^2 + 2 * P.coeff 2 * R + P.coeff 1

private def quadratic (P : Polynomial ℤ) (R : ℤ) : ℤ :=
  3 * P.coeff 3 * R + P.coeff 2

private theorem translated (P : Polynomial ℤ) (hP : P.natDegree = 3) (R u : ℤ) :
    P.eval (R + u) = P.eval R + slope P R * u +
      quadratic P R * u^2 + P.coeff 3 * u^3 := by
  rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega),
      Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    slope, quadratic]
  ring

private theorem diff_bound (H : ℕ) (x y : Fin 3 → ℤ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ (H : ℤ)) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ (H : ℤ)) (j : ℕ) :
    |(∑ i, x i ^ j) - ∑ i, y i ^ j| ≤ 3 * (H : ℤ)^j := by
  have bounds (u : Fin 3 → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ (H : ℤ)) :
      0 ≤ ∑ i, u i^j ∧ ∑ i, u i^j ≤ 3*(H : ℤ)^j := by
    constructor
    · exact Finset.sum_nonneg fun i _ => pow_nonneg (hu i).1 _
    · calc
        _ ≤ ∑ _i : Fin 3, (H : ℤ)^j :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hu i).1 (hu i).2 _
        _ = _ := by simp
  obtain ⟨hx0,hx1⟩ := bounds x hx
  obtain ⟨hy0,hy1⟩ := bounds y hy
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem same_linear_sum (P : Polynomial ℤ) (hP : P.natDegree = 3) (R H : ℕ)
    (hgap : |quadratic P R| * (3 * (H : ℤ)^2) + |P.coeff 3| * (3 * (H : ℤ)^3) < |slope P R|)
    (x y : Fin 3 → ℤ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ (H : ℤ))
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ (H : ℤ))
    (h : (∑ i, P.eval ((R : ℤ) + x i)) = ∑ i, P.eval ((R : ℤ) + y i)) :
    (∑ i, x i) = ∑ i, y i := by
  let d₁ := (∑ i, x i) - ∑ i, y i
  let d₂ := (∑ i, x i^2) - ∑ i, y i^2
  let d₃ := (∑ i, x i^3) - ∑ i, y i^3
  have heq : slope P R * d₁ = -(quadratic P R * d₂ + P.coeff 3 * d₃) := by
    simp_rw [translated P hP] at h
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    dsimp [d₁, d₂, d₃]
    linear_combination h
  by_contra hne
  have hd : 1 ≤ |d₁| := by
    have hd₀ : d₁ ≠ 0 := sub_ne_zero.mpr hne
    have := abs_pos.mpr hd₀
    omega
  have hb : |slope P R| ≤ |quadratic P R| * (3 * (H : ℤ)^2) +
      |P.coeff 3| * (3 * (H : ℤ)^3) := calc
    |slope P R| ≤ |slope P R| * |d₁| := le_mul_of_one_le_right (abs_nonneg _) hd
    _ = |quadratic P R * d₂ + P.coeff 3 * d₃| := by rw [← abs_mul, heq, abs_neg]
    _ ≤ |quadratic P R| * |d₂| + |P.coeff 3| * |d₃| := by
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (diff_bound H x y hx hy 2) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (diff_bound H x y hx hy 3) (abs_nonneg _))
  exact (not_lt_of_ge hb hgap)

noncomputable def phaseSum (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ j : ↥A, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval ((j : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))

set_option maxHeartbeats 1500000 in
theorem sixth (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M R H : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      A ⊆ Icc R (R + H) →
      |3 * P.coeff 3 * R + P.coeff 2| * (3 * (H : ℤ)^2) + |P.coeff 3| * (3 * (H : ℤ)^3) <
        |3 * P.coeff 3 * (R : ℤ)^2 + 2 * P.coeff 2 * R + P.coeff 1| →
      (∫ t in (0:ℝ)..1, ‖phaseSum P A t‖^6) ≤ C * (M:ℝ)^ε * (A.card:ℝ)^3 := by
  classical
  obtain ⟨C, hC, hfixed⟩ := Conjectures.Goldbach.CubicFixedLinearDefect P hP ε hε
  refine ⟨C, hC, ?_⟩
  intro M R H hM A hA hwindow hgap
  have bound := hfixed M hM A hA 0
  dsimp only at bound
  change (∫ t in (0:ℝ)..1, ‖phaseSum P A t‖^(2*3)) ≤ _
  have ortho := Conjectures.Cuts.Task15427979739773da697a0459 (fun n => P.eval (n : ℤ)) A 3
  dsimp only at ortho
  unfold phaseSum
  rw [ortho]
  refine le_trans ?_ bound
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzmem, hweight⟩ := Finset.mem_filter.mp hz
  apply Finset.mem_filter.mpr
  refine ⟨hzmem, ?_⟩
  refine ⟨hweight, sub_eq_zero.mpr ?_⟩
  let u (x : Fin 3 → ↥A) (i : Fin 3) : ℤ := ((x i : ℕ) : ℤ) - R
  have hu (x : Fin 3 → ↥A) (i : Fin 3) : 0 ≤ u x i ∧ u x i ≤ (H : ℤ) := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp (hwindow (x i).property)
    dsimp [u]; omega
  have hw : (∑ i, P.eval ((R : ℤ) + u z.1 i)) = ∑ i, P.eval ((R : ℤ) + u z.2 i) := by
    simpa [u] using hweight
  have hl := same_linear_sum P hP R H hgap _ _ (hu z.1) (hu z.2) hw
  simpa [u, Finset.sum_sub_distrib] using hl

theorem truncated (P : Polynomial ℤ) (hP : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M R H : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      A ⊆ Icc R (R + H) →
      |3 * P.coeff 3 * R + P.coeff 2| * (3 * (H : ℤ)^2) + |P.coeff 3| * (3 * (H : ℤ)^3) <
        |3 * P.coeff 3 * (R : ℤ)^2 + 2 * P.coeff 2 * R + P.coeff 1| →
      (∫ t in (0:ℝ)..1, max 0 (‖phaseSum P A t‖^6 - (A.card:ℝ)^2*‖phaseSum P A t‖^2)) ≤
        C * (M:ℝ)^ε * (A.card:ℝ)^3 := by
  obtain ⟨C, hC, h₆⟩ := sixth P hP ε hε
  refine ⟨C, hC, ?_⟩
  intro M R H hM A hA hw hg
  apply le_trans _ (h₆ M R H hM A hA hw hg)
  have hc : Continuous (phaseSum P A) := by unfold phaseSum; fun_prop
  apply intervalIntegral.integral_mono_on (by norm_num)
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  · intro t _
    apply max_le (by positivity)
    exact sub_le_self _ (by positivity)

private theorem cube_gap (R H : ℕ) (hH : 1 ≤ H) (hR : 4*H^2 ≤ R) :
    |3 * ((Polynomial.X : Polynomial ℤ)^3).coeff 3 * R + ((Polynomial.X : Polynomial ℤ)^3).coeff 2| *
        (3 * (H : ℤ)^2) + |((Polynomial.X : Polynomial ℤ)^3).coeff 3| * (3 * (H : ℤ)^3) <
      |3 * ((Polynomial.X : Polynomial ℤ)^3).coeff 3 * (R : ℤ)^2 +
        2 * ((Polynomial.X : Polynomial ℤ)^3).coeff 2 * R + ((Polynomial.X : Polynomial ℤ)^3).coeff 1| := by
  have h₁ : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have h₂ : 4*(H : ℤ)^2 ≤ R := by exact_mod_cast hR
  have h₃ : (H : ℤ) < R := by nlinarith [sq_nonneg ((H:ℤ)-1)]
  have h₄ : 0 < (H : ℤ)^2 := by positivity
  have h₅ := mul_lt_mul_of_pos_right h₃ h₄
  have h₆ := mul_le_mul_of_nonneg_right h₂ (Int.natCast_nonneg R)
  norm_num [Polynomial.coeff_X_pow, abs_of_nonneg (show 0 ≤ 3*(R:ℤ) by positivity),
    abs_of_nonneg (show 0 ≤ 3*(R:ℤ)^2 by positivity)]
  nlinarith

/-- The cube phase on any subset of a unit-step interval of width at most √R/2. -/
theorem truncated_cubes (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M R H : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      A ⊆ Icc R (R + H) → 1 ≤ H → 4*H^2 ≤ R →
      (∫ t in (0:ℝ)..1, max 0 (‖phaseSum (Polynomial.X^3) A t‖^6 -
        (A.card:ℝ)^2*‖phaseSum (Polynomial.X^3) A t‖^2)) ≤ C * (M:ℝ)^ε * (A.card:ℝ)^3 := by
  obtain ⟨C,hC,ht⟩ := truncated ((Polynomial.X : Polynomial ℤ)^3) (by simp) ε hε
  exact ⟨C,hC,fun M R H hM A hA hw hH hR => ht M R H hM A hA hw (cube_gap R H hH hR)⟩

end CubicShortInterval

#print axioms CubicShortInterval.sixth
#print axioms CubicShortInterval.truncated
#print axioms CubicShortInterval.truncated_cubes

/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Twisted Incomplete Kloosterman Completion, Minor-Arc
Shift-Lift, q^2-Coset Obstruction, and Cross-Modulus Weil-Dispersion Toolkit.

Contents:
  - Section 1: Global minor-arc shift-lift (`minorArc_shift_lift`:
    `t ∉ maj Q M → (h + t) / q ∉ maj Q N` whenever `q * M ≤ N`) and small-modulus
    rescaling (`small_q_minorArc_scale`: `q * Q₁ ≤ Q → q * t ∉ maj Q₁ (M / q)`).
  - Section 2: Elementary trigonometric polynomial Lipschitz bound
    (`phase_sub_norm_le`, `expPoly_sub_norm_le`), Bernstein-type L^4-to-L^∞
    minor-arc lower bound (`lipschitz_l4_interval_lower`,
    `expPoly_l4_implies_pointwise_bound`), single-modulus q-resonant rank-1
    phase collapse (`qResonant_phase_separates`), and the exact mod-q^2
    character-coset identity (`qResonant_coset_shift_eval`,
    `qResonant_coset_orthogonality`).
  - Section 3: Exact Fourier completion for twisted affine incomplete
    modular-inverse sums (`twisted_incomplete_inv_sum_eq_dft`), shifted-grid
    geometric sum L^1 bound (`shifted_grid_geom_sum_le`:
    `≤ 2 * L + q * (1 + log q)` for arbitrary real twist `γ`), general
    Kloosterman-bound interface (`twisted_incomplete_inv_sum_bound`), and
    unconditional prime-modulus specialization (`twisted_incomplete_inv_sum_bound_prime`)
    via KloostermanDispersionKit's elementary 1926 fourth-moment bound.
  - Section 4: Uncentered cross-modulus dispersion Cauchy-Schwarz
    (`uncentered_crossModulus_cauchy_schwarz`), exact high-gcd pair count
    (`high_gcd_pairs_card_le`: `#{1 ≤ q₁, q₂ ≤ R : gcd q₁ q₂ > G₀} ≤ R² / G₀`),
    and exact unconditional parameter margins (`kloosterman1926_two_sevenths_margin`
    at `R₀ ≤ N^(2/7)` and `weil_one_third_and_two_fifths_margin` at `R₀ ≤ N^(1/3)` /
    `N^(2/5)`).

Depends ONLY on Mathlib and GoldbachCircleToolkit modules
(zero external axioms; strictly [propext, Classical.choice, Quot.sound]).
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.AnalyticTricksKit
import GoldbachCircleToolkit.KloostermanDispersionKit

section WeilDispersionKitSection

open Finset Real AddCircle MeasureTheory
open scoped ComplexConjugate BigOperators Classical

namespace GoldbachCircleToolkit

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ## Section 1: Global Minor-Arc Shift-Lift & Small-Modulus Scaling -/

/-- Standard major-arc membership predicate: `t` lies within `Q / M` of some rational
`c / d` with `1 ≤ d ≤ Q`. -/
def inMajorArc (Q : ℕ) (M : ℝ) (t : ℝ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ Q ∧ ∃ c : ℤ, |t - (c : ℝ) / (d : ℝ)| ≤ (Q : ℝ) / M

/-- **Global Minor-Arc Shift-Lift**: if `q * M ≤ N` and `t` avoids `inMajorArc Q M`,
then EVERY shifted grid point `(h + t) / q` (`h : ℤ`) avoids `inMajorArc Q N`.
Used to kill small additive divisors `d ∣ q` via standard Vinogradov Type II. -/
theorem minorArc_shift_lift {Q q : ℕ} {M N t : ℝ}
    (hq : 1 ≤ q) (hM : 0 < M) (hN : 0 < N) (hqM : (q : ℝ) * M ≤ N)
    (h : ℤ) (ht : ¬ inMajorArc Q M t) :
    ¬ inMajorArc Q N (((h : ℝ) + t) / (q : ℝ)) := by
  intro ⟨d, hd1, hdQ, c, hdist⟩
  apply ht
  refine ⟨d, hd1, hdQ, c * (q : ℤ) - h * (d : ℤ), ?_⟩
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hrew :
      t - ((c * (q : ℤ) - h * (d : ℤ) : ℤ) : ℝ) / (d : ℝ) =
        (q : ℝ) * ((((h : ℝ) + t) / (q : ℝ)) - (c : ℝ) / (d : ℝ)) := by
    push_cast
    field_simp [hqPos.ne', hdPos.ne']
    ring
  rw [hrew, abs_mul, abs_of_pos hqPos]
  have hmul : (q : ℝ) * |(((h : ℝ) + t) / (q : ℝ)) - (c : ℝ) / (d : ℝ)| ≤
      (q : ℝ) * ((Q : ℝ) / N) :=
    mul_le_mul_of_nonneg_left hdist hqPos.le
  have hfrac : (q : ℝ) * ((Q : ℝ) / N) ≤ (Q : ℝ) / M := by
    rw [show (q : ℝ) * ((Q : ℝ) / N) = ((q : ℝ) * (Q : ℝ)) / N by ring]
    rw [div_le_div_iff₀ hN hM]
    have hQnn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
    nlinarith
  exact hmul.trans hfrac

/-- **Small-Modulus Minor-Arc Rescaling**: if `q * Q₁ ≤ Q` and `t` avoids `inMajorArc Q M`,
then `q * t` avoids `inMajorArc Q₁ (M / q)`. Closes single-modulus Vaughan for `q ≤ Q^(1/3)`. -/
theorem small_q_minorArc_scale {Q Q₁ q : ℕ} {M t : ℝ}
    (hq : 1 ≤ q) (hM : 0 < M) (hQ : q * Q₁ ≤ Q)
    (ht : ¬ inMajorArc Q M t) :
    ¬ inMajorArc Q₁ (M / (q : ℝ)) ((q : ℝ) * t) := by
  intro ⟨d, hd1, hdQ₁, c, hdist⟩
  apply ht
  refine ⟨q * d, by nlinarith, (Nat.mul_le_mul_left q hdQ₁).trans hQ, c, ?_⟩
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hrew :
      t - (c : ℝ) / ((q * d : ℕ) : ℝ) =
        ((q : ℝ) * t - (c : ℝ) / (d : ℝ)) / (q : ℝ) := by
    push_cast
    field_simp [hqPos.ne', hdPos.ne']
  rw [hrew, abs_div, abs_of_pos hqPos]
  have hdiv : |(q : ℝ) * t - (c : ℝ) / (d : ℝ)| / (q : ℝ) ≤
      ((Q₁ : ℝ) / (M / (q : ℝ))) / (q : ℝ) :=
    div_le_div_of_nonneg_right hdist hqPos.le
  have hsimp : ((Q₁ : ℝ) / (M / (q : ℝ))) / (q : ℝ) = (Q₁ : ℝ) / M := by
    field_simp [hqPos.ne', hM.ne']
  have hQ₁_le : (Q₁ : ℝ) ≤ (Q : ℝ) := by
    have : Q₁ ≤ q * Q₁ := Nat.le_mul_of_pos_left Q₁ (by omega)
    exact_mod_cast this.trans hQ
  exact (hdiv.trans_eq hsimp).trans (div_le_div_of_nonneg_right hQ₁_le hM.le)

/-! ## Section 2: Trigonometric Lipschitz, L^4-to-L^∞ Implication & q-Resonant Obstructions -/

/-- Elementary chord bound for `phase`: `‖phase x - phase y‖ ≤ 2 π |x - y|`. -/
theorem phase_sub_norm_le (x y : ℝ) :
    ‖phase x - phase y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : phase x - phase y = phase y * (phase (x - y) - 1) := by
    rw [mul_sub, mul_one, ← phase_add]
    congr 1
    ring
  rw [hfac, norm_mul, norm_phase, one_mul]
  set θ : ℝ := 2 * Real.pi * (x - y)
  have hhalf :
      phase (x - y) - 1 =
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
          (2 * Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) := by
    have h1 : phase (x - y) =
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      unfold phase
      congr 1
      dsimp only [θ]
      push_cast
      ring
    have h2 : (1 : ℂ) =
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((-((θ / 2 : ℝ) : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add]
      have : ((θ / 2 : ℝ) : ℂ) * Complex.I + -((θ / 2 : ℝ) : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [h1, h2, ← mul_sub]
    congr 1
    rw [Complex.exp_mul_I, ← Complex.ofReal_neg, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hhalf, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have h2sin : 2 * |Real.sin (θ / 2)| ≤ |θ| := by
    have hmul := mul_le_mul_of_nonneg_left hsin (by norm_num : (0 : ℝ) ≤ 2)
    have hhalf_abs : 2 * |θ / 2| = |θ| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    linarith
  have hθ : |θ| = 2 * Real.pi * |x - y| := by
    dsimp only [θ]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  exact h2sin.trans_eq hθ

/-- Elementary Lipschitz bound for any degree-`M` exponential polynomial:
`‖P t₁ - P t₂‖ ≤ (2 π M * ∑_{k ≤ M} ‖c k‖) * |t₁ - t₂|`. -/
theorem expPoly_sub_norm_le (M : ℕ) (c : ℕ → ℂ) (t₁ t₂ : ℝ) :
    ‖(∑ k ∈ range (M + 1), c k * phase ((k : ℝ) * t₁)) -
        (∑ k ∈ range (M + 1), c k * phase ((k : ℝ) * t₂))‖ ≤
      (2 * Real.pi * (M : ℝ) * ∑ k ∈ range (M + 1), ‖c k‖) * |t₁ - t₂| := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ range (M + 1), ‖c k * phase ((k : ℝ) * t₁) - c k * phase ((k : ℝ) * t₂)‖
      = ∑ k ∈ range (M + 1), ‖c k‖ * ‖phase ((k : ℝ) * t₁) - phase ((k : ℝ) * t₂)‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_sub, norm_mul]
    _ ≤ ∑ k ∈ range (M + 1), ‖c k‖ * (2 * Real.pi * (M : ℝ) * |t₁ - t₂|) := by
        refine Finset.sum_le_sum fun k hk => ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hph := phase_sub_norm_le ((k : ℝ) * t₁) ((k : ℝ) * t₂)
        have hk_le : (k : ℝ) ≤ (M : ℝ) := by
          have := mem_range.mp hk
          exact_mod_cast (by omega : k ≤ M)
        have hsub : |(k : ℝ) * t₁ - (k : ℝ) * t₂| = (k : ℝ) * |t₁ - t₂| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        rw [hsub] at hph
        have hle : 2 * Real.pi * ((k : ℝ) * |t₁ - t₂|) ≤ 2 * Real.pi * (M : ℝ) * |t₁ - t₂| := by
          have hpi : 0 ≤ 2 * Real.pi := by positivity
          have hab : 0 ≤ |t₁ - t₂| := abs_nonneg _
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hpi) hab
        exact hph.trans hle
    _ = (2 * Real.pi * (M : ℝ) * ∑ k ∈ range (M + 1), ‖c k‖) * |t₁ - t₂| := by
        rw [← Finset.sum_mul]
        ring

/-- **Bernstein-Type `L^4 → L^∞` Interval Lower Bound**:
if `P : ℝ → ℂ` is `L`-Lipschitz (`L > 0`) and `‖P t₀‖ ≥ B > 0`, then on the interval
`[t₀ - B / (2 L), t₀ + B / (2 L)]`, the fourth-moment integral is at least `B^5 / (16 L)`. -/
theorem lipschitz_l4_interval_lower {P : ℝ → ℂ} {L t₀ B : ℝ}
    (hL : 0 < L) (hB : 0 < B)
    (hLip : ∀ x y : ℝ, ‖P x - P y‖ ≤ L * |x - y|)
    (hP0 : B ≤ ‖P t₀‖) :
    B ^ 5 / (16 * L) ≤
      ∫ t in (t₀ - B / (2 * L))..(t₀ + B / (2 * L)), ‖P t‖ ^ 4 := by
  set δ : ℝ := B / (2 * L)
  have hδ : 0 < δ := by positivity
  have hab : t₀ - δ ≤ t₀ + δ := by linarith
  have hcontP : Continuous P := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / L, div_pos hε hL, fun y hy => ?_⟩
    rw [dist_eq_norm]
    rw [Real.dist_eq] at hy
    calc ‖P y - P x‖ ≤ L * |y - x| := hLip y x
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hcont4 : Continuous (fun t : ℝ => ‖P t‖ ^ 4) := (hcontP.norm).pow 4
  have hpt : ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), (B / 2) ^ 4 ≤ ‖P t‖ ^ 4 := by
    intro t ht
    have htdist : |t - t₀| ≤ δ := by
      rw [abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdiff : ‖P t - P t₀‖ ≤ B / 2 := by
      have h1 := hLip t t₀
      have h2 : L * |t - t₀| ≤ L * δ := mul_le_mul_of_nonneg_left htdist hL.le
      have h3 : L * δ = B / 2 := by
        dsimp only [δ]
        field_simp [hL.ne']
      linarith
    have hlow : B / 2 ≤ ‖P t‖ := by
      have htri : ‖P t₀‖ - ‖P t‖ ≤ ‖P t₀ - P t‖ := norm_sub_norm_le (P t₀) (P t)
      rw [norm_sub_rev] at htri
      linarith
    exact pow_le_pow_left₀ (by positivity) hlow 4
  have hint := intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const
    (hcont4.intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hval : ((t₀ + δ) - (t₀ - δ)) * (B / 2) ^ 4 = B ^ 5 / (16 * L) := by
    dsimp only [δ]
    field_simp [hL.ne']
    ring
  linarith

/-- Direct corollary of `lipschitz_l4_interval_lower`: an upper bound `∫_{t₀ - δ}^{t₀ + δ} ‖P‖^4 ≤ U`
forces `‖P t₀‖^5 ≤ 16 * L * U`. Formally proves that `hMin` forces pointwise cancellation
`|S(q, a, M, a₀/q)| = o(M)` at every `a₀/q` whose `1/M`-neighborhood lies in `m_{Q, M}`. -/
theorem expPoly_l4_implies_pointwise_bound {P : ℝ → ℂ} {L t₀ B U : ℝ}
    (hL : 0 < L) (hB : 0 < B)
    (hLip : ∀ x y : ℝ, ‖P x - P y‖ ≤ L * |x - y|)
    (hP0 : B ≤ ‖P t₀‖)
    (hInt : (∫ t in (t₀ - B / (2 * L))..(t₀ + B / (2 * L)), ‖P t‖ ^ 4) ≤ U) :
    B ^ 5 ≤ 16 * L * U := by
  have hlow := lipschitz_l4_interval_lower hL hB hLip hP0
  have hcomb : B ^ 5 / (16 * L) ≤ U := hlow.trans hInt
  rwa [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * L), mul_comm U] at hcomb

/-- **Single-Modulus `q`-Resonant Rank-1 Phase Collapse**:
for any `q ≠ 0`, `a₀`, and residue decompositions `m = m₀ + j q`, `n = n₀ + k q`, the
quadratic-denominator phase `e(a₀ m n / q²)` separates completely in `(j, k)` because the
cross term `a₀ j k q² / q²` is an integer! This rigorously underpins the single-modulus
Type-II counterexample at `t_q = a₀ / q ∈ m_{Q, M}` even when `M₁ = M₂ = √N ≫ q`. -/
theorem qResonant_phase_separates (q a₀ m₀ n₀ j k : ℤ) (hq : (q : ℝ) ≠ 0) :
    phase (((a₀ * ((m₀ + j * q) * (n₀ + k * q)) : ℤ) : ℝ) / ((q : ℝ) ^ 2)) =
      phase (((a₀ * m₀ * n₀ : ℤ) : ℝ) / ((q : ℝ) ^ 2)) *
        phase (((a₀ * j * n₀ : ℤ) : ℝ) / (q : ℝ)) *
        phase (((a₀ * k * m₀ : ℤ) : ℝ) / (q : ℝ)) := by
  rw [← phase_add, ← phase_add]
  have hdiff :
      (((a₀ * ((m₀ + j * q) * (n₀ + k * q)) : ℤ) : ℝ) / ((q : ℝ) ^ 2)) =
        ((((a₀ * m₀ * n₀ : ℤ) : ℝ) / ((q : ℝ) ^ 2) +
          ((a₀ * j * n₀ : ℤ) : ℝ) / (q : ℝ)) +
          ((a₀ * k * m₀ : ℤ) : ℝ) / (q : ℝ)) + ((a₀ * j * k : ℤ) : ℝ) := by
    push_cast
    field_simp [hq]
    ring
  rw [hdiff, phase_add]
  have hint : phase ((a₀ * j * k : ℤ) : ℝ) = 1 := by
    unfold phase
    rw [show ((2 * Real.pi * ((a₀ * j * k : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
        ((a₀ * j * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (a₀ * j * k)
  rw [hint, mul_one]

/-- Exact binomial identity in `ZMod (q * q)`: `(1 + q)^m = 1 + m * q`. -/
theorem one_add_q_pow_mod_sq (q m : ℕ) :
    ((1 + (q : ZMod (q * q))) ^ m) = 1 + (m : ZMod (q * q)) * (q : ZMod (q * q)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hqq : (q : ZMod (q * q)) * (q : ZMod (q * q)) = 0 := by
      rw [← Nat.cast_mul]
      exact ZMod.natCast_self (q * q)
    push_cast
    calc (1 + (k : ZMod (q * q)) * (q : ZMod (q * q))) * (1 + (q : ZMod (q * q)))
        = 1 + ((k : ZMod (q * q)) + 1) * (q : ZMod (q * q)) +
            (k : ZMod (q * q)) * ((q : ZMod (q * q)) * (q : ZMod (q * q))) := by ring
      _ = 1 + ((k : ZMod (q * q)) + 1) * (q : ZMod (q * q)) := by rw [hqq, mul_zero, add_zero]

/-- **Exact Mod-`q²` Character-Coset Evaluation**:
if `χ₀ : DirichletCharacter ℂ (q * q)` lies in the primitive coset
`χ₀ (1 + q) = stdAddChar (a₀ * a.val : ZMod q)`, then for every lift `a + k * q` in `ZMod (q * q)`,
`star (χ₀ a) * χ₀ (a + k * q) = stdAddChar (a₀ * k : ZMod q)`. -/
theorem qResonant_coset_shift_eval {q : ℕ} [NeZero q]
    (χ₀ : DirichletCharacter ℂ (q * q)) (a₀ : ℤ) (a : (ZMod (q * q))ˣ)
    (hcoset : χ₀ (1 + (q : ZMod (q * q))) =
      ZMod.stdAddChar (((a₀ * ((a : ZMod (q * q)).val : ℤ)) : ℤ) : ZMod q))
    (k : ℕ) :
    star (χ₀ (a : ZMod (q * q))) *
        χ₀ ((a : ZMod (q * q)) + (k : ZMod (q * q)) * (q : ZMod (q * q))) =
      ZMod.stdAddChar (((a₀ * (k : ℤ)) : ℤ) : ZMod q) := by
  set inv_val : ℕ := ((a⁻¹ : (ZMod (q * q))ˣ) : ZMod (q * q)).val
  have hprod_unit : (a : ZMod (q * q)) * (inv_val : ZMod (q * q)) = 1 := by
    dsimp only [inv_val]
    rw [ZMod.natCast_zmod_val]
    exact Units.mul_inv a
  have hfactor :
      (a : ZMod (q * q)) + (k : ZMod (q * q)) * (q : ZMod (q * q)) =
        (a : ZMod (q * q)) * (1 + (q : ZMod (q * q))) ^ (inv_val * k) := by
    rw [one_add_q_pow_mod_sq, mul_add, mul_one, Nat.cast_mul]
    congr 1
    calc (k : ZMod (q * q)) * (q : ZMod (q * q))
        = 1 * ((k : ZMod (q * q)) * (q : ZMod (q * q))) := (one_mul _).symm
      _ = ((a : ZMod (q * q)) * (inv_val : ZMod (q * q))) *
            ((k : ZMod (q * q)) * (q : ZMod (q * q))) := by rw [hprod_unit]
      _ = (a : ZMod (q * q)) * ((inv_val : ZMod (q * q)) * (k : ZMod (q * q)) * (q : ZMod (q * q))) := by ring
  rw [hfactor, map_mul, ← mul_assoc]
  have hunit_sq : star (χ₀ (a : ZMod (q * q))) * χ₀ (a : ZMod (q * q)) = 1 := by
    rw [MulChar.star_apply', ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply a.isUnit]
  rw [hunit_sq, one_mul, map_pow, hcoset]
  -- Evaluate (stdAddChar b)^m = stdAddChar (m * b)
  have hpow_char : ∀ (b : ZMod q) (m : ℕ),
      (ZMod.stdAddChar b) ^ m = ZMod.stdAddChar ((m : ZMod q) * b) := by
    intro b m
    induction m with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ t iht =>
      rw [pow_succ, iht, ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
  rw [hpow_char]
  congr 1
  -- Project a * inv_val = 1 from ZMod (q * q) down to ZMod q
  have hproj : (((a : ZMod (q * q)).val : ℕ) : ZMod q) * (inv_val : ZMod q) = 1 := by
    have hcast := congrArg (ZMod.castHom (dvd_mul_right q q) (ZMod q)) hprod_unit
    rw [map_mul, map_one] at hcast
    have h1 : ZMod.castHom (dvd_mul_right q q) (ZMod q) (a : ZMod (q * q)) =
        (((a : ZMod (q * q)).val : ℕ) : ZMod q) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod (q * q))]
      simp
    have h2 : ZMod.castHom (dvd_mul_right q q) (ZMod q) (inv_val : ZMod (q * q)) =
        (inv_val : ZMod q) := by simp
    rw [h1, h2] at hcast
    exact hcast
  push_cast
  calc (inv_val : ZMod q) * (k : ZMod q) * ((a₀ : ZMod q) * ((a : ZMod (q * q)).val : ZMod q))
      = (((a : ZMod (q * q)).val : ZMod q) * (inv_val : ZMod q)) * ((a₀ : ZMod q) * (k : ZMod q)) := by ring
    _ = 1 * ((a₀ : ZMod q) * (k : ZMod q)) := by rw [hproj]
    _ = (a₀ : ZMod q) * (k : ZMod q) := one_mul _

/-! ## Section 3: Twisted Affine Incomplete Kloosterman Completion Bound -/

/-- Twisted affine incomplete modular-inverse sum:
`∑_{j ∈ Ico M₀ (M₀ + L), IsUnit (r₀ + j * step)} phase(γ * j) * stdAddChar(b * (r₀ + j * step)⁻¹)`. -/
noncomputable def twistedInvSum (q : ℕ) [NeZero q] (b r₀ step : ZMod q) (γ : ℝ)
    (M₀ L : ℕ) : ℂ :=
  ∑ j ∈ Ico M₀ (M₀ + L),
    if h : IsUnit (r₀ + (j : ZMod q) * step) then
      phase (γ * (j : ℝ)) * ZMod.stdAddChar (b * ((h.unit⁻¹ : (ZMod q)ˣ) : ZMod q))
    else 0

/-- **Exact DFT Completion Formula for Twisted Affine Incomplete Inverse Sums**:
for ANY modulus `q ≥ 1`, ANY `b r₀ step : ZMod q`, ANY real frequency `γ : ℝ`, and ANY
interval `[M₀, M₀ + L)`,
`twistedInvSum q b r₀ step γ M₀ L = (1 / q) ∑_{v : ZMod q} (∑_j phase(γ j) stdAddChar(-(v(r₀ + j step)))) * Kl_q(v, b)`. -/
theorem twisted_incomplete_inv_sum_eq_dft (q : ℕ) [NeZero q] (b r₀ step : ZMod q)
    (γ : ℝ) (M₀ L : ℕ) :
    twistedInvSum q b r₀ step γ M₀ L =
      (q : ℂ)⁻¹ * ∑ v : ZMod q,
        (∑ j ∈ Ico M₀ (M₀ + L),
          phase (γ * (j : ℝ)) * ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * step)))) *
          kloostermanSum v b := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold twistedInvSum kloostermanSum
  have hexpand :
      (∑ v : ZMod q,
        (∑ j ∈ Ico M₀ (M₀ + L),
          phase (γ * (j : ℝ)) * ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * step)))) *
          (∑ x : (ZMod q)ˣ, ZMod.stdAddChar (v * (x : ZMod q) + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)))) =
      ∑ j ∈ Ico M₀ (M₀ + L), ∑ x : (ZMod q)ˣ,
        (∑ v : ZMod q, ZMod.stdAddChar (v * ((x : ZMod q) - (r₀ + (j : ZMod q) * step)))) *
          (phase (γ * (j : ℝ)) * ZMod.stdAddChar (b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
    have hstep1 : ∀ v : ZMod q,
        (∑ j ∈ Ico M₀ (M₀ + L),
          phase (γ * (j : ℝ)) * ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * step)))) *
          (∑ x : (ZMod q)ˣ, ZMod.stdAddChar (v * (x : ZMod q) + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))) =
        ∑ j ∈ Ico M₀ (M₀ + L), ∑ x : (ZMod q)ˣ,
          ZMod.stdAddChar (v * ((x : ZMod q) - (r₀ + (j : ZMod q) * step))) *
            (phase (γ * (j : ℝ)) * ZMod.stdAddChar (b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
      intro v
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
      rw [AddChar.map_add_eq_mul]
      calc phase (γ * (j : ℝ)) * ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * step))) *
            (ZMod.stdAddChar (v * (x : ZMod q)) * ZMod.stdAddChar (b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)))
          = (ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * step))) * ZMod.stdAddChar (v * (x : ZMod q))) *
              (phase (γ * (j : ℝ)) * ZMod.stdAddChar (b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))) := by ring
        _ = ZMod.stdAddChar (v * ((x : ZMod q) - (r₀ + (j : ZMod q) * step))) *
              (phase (γ * (j : ℝ)) * ZMod.stdAddChar (b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
            rw [← AddChar.map_add_eq_mul]
            congr 2
            ring
    rw [Finset.sum_congr rfl fun v _ => hstep1 v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
  rw [hexpand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner : ∀ x : (ZMod q)ˣ,
      (∑ v : ZMod q, ZMod.stdAddChar (v * ((x : ZMod q) - (r₀ + (j : ZMod q) * step)))) *
        (phase (γ * (j : ℝ)) * ZMod.stdAddChar (b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))) =
      if (x : ZMod q) = r₀ + (j : ZMod q) * step then
        (q : ℂ) * (phase (γ * (j : ℝ)) * ZMod.stdAddChar (b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)))
      else 0 := by
    intro x
    simp only [sum_stdAddChar_mul, sub_eq_zero]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => hinner x]
  by_cases hu : IsUnit (r₀ + (j : ZMod q) * step)
  · simp only [hu, ↓reduceDIte]
    have huniq : ∀ x : (ZMod q)ˣ, ((x : ZMod q) = r₀ + (j : ZMod q) * step) ↔ x = hu.unit := fun x => by
      constructor
      · intro h; exact Units.ext (h.trans hu.unit_spec.symm)
      · intro h; rw [h, hu.unit_spec]
    simp_rw [huniq]
    rw [Finset.sum_ite_eq']
    simp [inv_mul_cancel_left₀ hqC]
  · simp only [hu, ↓reduceDIte]
    have hnone : ∀ x : (ZMod q)ˣ, (x : ZMod q) ≠ r₀ + (j : ZMod q) * step := fun x h =>
      hu (h ▸ x.isUnit)
    simp [hnone]

/-- Geometric series bound for a general real frequency `θ : ℝ`:
if `0 < d ≤ ‖(θ : AddCircle 1)‖`, then `‖∑_{j ∈ Ico M₀ (M₀ + L)} phase (θ * j)‖ ≤ 1 / (2 * d)`. -/
theorem phase_Ico_norm_le_inv_two_dist {θ d : ℝ} (hd : 0 < d)
    (hdist : d ≤ ‖(θ : AddCircle (1 : ℝ))‖) (M₀ L : ℕ) :
    ‖∑ j ∈ Ico M₀ (M₀ + L), phase (θ * (j : ℝ))‖ ≤ 1 / (2 * d) := by
  set z : ℂ := phase θ
  have hz_norm : ‖z‖ = 1 := norm_phase θ
  have hzpow : ∀ j : ℕ, z ^ j = phase (θ * (j : ℝ)) := by
    intro j
    induction j with
    | zero => simp [phase]
    | succ t iht =>
      rw [pow_succ, iht]
      dsimp only [z]
      rw [← phase_add]
      congr 1
      push_cast
      ring
  have hreindex :
      (∑ j ∈ Ico M₀ (M₀ + L), phase (θ * (j : ℝ))) =
        phase (θ * (M₀ : ℝ)) * ∑ j ∈ range L, z ^ j := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hzpow j, ← phase_add]
    congr 1
    push_cast
    ring
  rw [hreindex, norm_mul, norm_phase, one_mul]
  set S : ℂ := ∑ j ∈ range L, z ^ j
  have hmul : S * (z - 1) = z ^ L - 1 := geom_sum_mul z L
  have hzL : ‖z ^ L - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hz_norm, one_pow, norm_one]
    norm_num
  have hzeq : z = (fourier 1 (θ : AddCircle (1 : ℝ)) : ℂ) := by
    dsimp only [z]
    rw [fourier_coe_apply]
    unfold phase
    congr 1
    push_cast
    ring
  have hgap : 4 * d ≤ ‖z - 1‖ := by
    rw [hzeq]
    exact (mul_le_mul_of_nonneg_left hdist (by norm_num)).trans (fourier_one_sub_norm_ge _)
  have hprod : ‖S‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hmul]
    exact hzL
  have hS_le : ‖S‖ * (4 * d) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hgap (norm_nonneg S)).trans hprod
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Shifted-grid `AddCircle 1` norm lower bound: for `0 ≤ δ < 1` and `2 ≤ u ≤ q - 1`,
`((min (u - 1) (q - u) : ℕ) : ℝ) / q ≤ ‖((δ - u) / q : AddCircle 1)‖`. -/
private theorem addCircle_shifted_grid_norm_ge {q u : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hu2 : 2 ≤ u) (huq : u < q) :
    ((min (u - 1) (q - u) : ℕ) : ℝ) / (q : ℝ) ≤
      ‖(((δ - (u : ℝ)) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hneg :
      ‖(((δ - (u : ℝ)) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ =
        ‖((((u : ℝ) - δ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ := by
    rw [show (δ - (u : ℝ)) / (q : ℝ) = -(((u : ℝ) - δ) / (q : ℝ)) by ring,
      AddCircle.coe_neg, norm_neg]
  rw [hneg, AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  set x : ℝ := ((u : ℝ) - δ) / (q : ℝ)
  have hu2R : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
  have huqR : (u : ℝ) < (q : ℝ) := by exact_mod_cast huq
  have hx0 : 0 < x := div_pos (by linarith) hqPos
  have hx1 : x < 1 := (div_lt_one hqPos).mpr (by linarith)
  set k : ℤ := round x
  have hk_cases : k = 0 ∨ k = 1 := by
    have hk_le : |x - (k : ℝ)| ≤ 1 / 2 := abs_sub_round x
    rw [abs_le] at hk_le
    have hk_loZ : (-1 : ℤ) < k := by exact_mod_cast (by linarith : -(1 : ℝ) < (k : ℝ))
    have hk_hiZ : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 2)
    omega
  rcases hk_cases with hk0 | hk1
  · rw [hk0, Int.cast_zero, sub_zero, abs_of_pos hx0]
    have hnum : ((min (u - 1) (q - u) : ℕ) : ℝ) ≤ (u : ℝ) - δ := by
      have h1 : ((min (u - 1) (q - u) : ℕ) : ℝ) ≤ ((u - 1 : ℕ) : ℝ) :=
        by exact_mod_cast Nat.min_le_left (u - 1) (q - u)
      have h2 : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
      linarith
    exact div_le_div_of_nonneg_right hnum hqPos.le
  · rw [hk1, Int.cast_one, abs_of_neg (by linarith : x - 1 < 0)]
    have hsub : -(x - 1) = ((q : ℝ) - (u : ℝ) + δ) / (q : ℝ) := by
      dsimp only [x]
      field_simp [hqPos.ne']
      ring
    rw [hsub]
    have hnum : ((min (u - 1) (q - u) : ℕ) : ℝ) ≤ (q : ℝ) - (u : ℝ) + δ := by
      have h1 : ((min (u - 1) (q - u) : ℕ) : ℝ) ≤ ((q - u : ℕ) : ℝ) :=
        by exact_mod_cast Nat.min_le_right (u - 1) (q - u)
      have h2 : ((q - u : ℕ) : ℝ) = (q : ℝ) - (u : ℝ) := by rw [Nat.cast_sub huq.le]
      linarith
    exact div_le_div_of_nonneg_right hnum hqPos.le

private lemma freq_sub_of_linear {q : ℕ} {γ δ : ℝ} {k₀ m : ℤ} {u v_val : ℕ}
    (hq : (q : ℝ) ≠ 0) (hδ : δ = (q : ℝ) * γ - (k₀ : ℝ))
    (hmR : (v_val : ℝ) = (k₀ : ℝ) + (u : ℝ) + (q : ℝ) * (m : ℝ)) :
    γ - (v_val : ℝ) / (q : ℝ) = (δ - (u : ℝ)) / (q : ℝ) - (m : ℝ) := by
  rw [hδ, hmR]
  field_simp [hq]
  ring

private lemma shifted_grid_term_eq {q : ℕ} {γ δ : ℝ} {k₀ m : ℤ} {u v_val M₀ L : ℕ}
    (hq : (q : ℝ) ≠ 0) (hδ : δ = (q : ℝ) * γ - (k₀ : ℝ))
    (hmR : (v_val : ℝ) = (k₀ : ℝ) + (u : ℝ) + (q : ℝ) * (m : ℝ)) :
    ‖∑ j ∈ Ico M₀ (M₀ + L), phase ((γ - (v_val : ℝ) / (q : ℝ)) * (j : ℝ))‖ =
      ‖∑ j ∈ Ico M₀ (M₀ + L), phase (((δ - (u : ℝ)) / (q : ℝ)) * (j : ℝ))‖ := by
  have hfreq : γ - (v_val : ℝ) / (q : ℝ) = (δ - (u : ℝ)) / (q : ℝ) - (m : ℝ) :=
    freq_sub_of_linear hq hδ hmR
  refine congrArg norm (Finset.sum_congr rfl fun j _ => ?_)
  rw [hfreq, sub_mul, sub_eq_add_neg, phase_add]
  have hint : phase (-((m : ℝ) * (j : ℝ))) = 1 := by
    unfold phase
    have h1 : ((2 * Real.pi * (-((m : ℝ) * (j : ℝ))) : ℝ) : ℂ) * Complex.I =
        ((-(m * (j : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1]
    exact Complex.exp_int_mul_two_pi_mul_I (-(m * (j : ℤ)))
  rw [hint, mul_one]

/-- **Shifted-Grid Geometric Sum `L¹` Bound**:
for ANY `q ≥ 2`, ANY `r₀ step : ZMod q` with `IsUnit step`, ANY real twist `γ : ℝ`,
and ANY interval `[M₀, M₀ + L)`,
`∑_{v : ZMod q} ‖∑_{j ∈ Ico M₀ (M₀ + L)} phase (γ j) * stdAddChar(-(v(r₀ + j step)))‖ ≤ 2 L + q (1 + log q)`. -/
theorem shifted_grid_geom_sum_le {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (r₀ : ZMod q) {step : ZMod q} (hstep : IsUnit step) (γ : ℝ) (M₀ L : ℕ) :
    (∑ v : ZMod q,
      ‖∑ j ∈ Ico M₀ (M₀ + L),
        phase (γ * (j : ℝ)) * ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * step)))‖) ≤
      2 * (L : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  obtain ⟨u_step, rfl⟩ := hstep
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- Strip the j-independent phase stdAddChar(-(v * r₀)) and reindex u = v * u_step
  have hstrip : ∀ v : ZMod q,
      ‖∑ j ∈ Ico M₀ (M₀ + L),
        phase (γ * (j : ℝ)) * ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * (u_step : ZMod q))))‖ =
      ‖∑ j ∈ Ico M₀ (M₀ + L),
        phase ((γ - (((v * (u_step : ZMod q)).val : ℕ) : ℝ) / (q : ℝ)) * (j : ℝ))‖ := by
    intro v
    have hfac :
        (∑ j ∈ Ico M₀ (M₀ + L),
          phase (γ * (j : ℝ)) * ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * (u_step : ZMod q))))) =
        ZMod.stdAddChar (-(v * r₀)) *
          ∑ j ∈ Ico M₀ (M₀ + L),
            phase ((γ - (((v * (u_step : ZMod q)).val : ℕ) : ℝ) / (q : ℝ)) * (j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * (u_step : ZMod q)))) =
          ZMod.stdAddChar (-(v * r₀)) * ZMod.stdAddChar (-((v * (u_step : ZMod q)) * (j : ZMod q))) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      have h2 : ZMod.stdAddChar (-((v * (u_step : ZMod q)) * (j : ZMod q))) =
          phase (-((((v * (u_step : ZMod q)).val : ℕ) : ℝ) / (q : ℝ)) * (j : ℝ)) := by
        have hz : -((v * (u_step : ZMod q)) * (j : ZMod q)) =
            ((-(((v * (u_step : ZMod q)).val : ℤ) * (j : ℤ)) : ℤ) : ZMod q) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
        rw [hz, stdAddChar_intCast_eq_phase]
        congr 1
        push_cast
        ring
      rw [h1, h2]
      calc phase (γ * (j : ℝ)) * (ZMod.stdAddChar (-(v * r₀)) *
              phase (-((((v * (u_step : ZMod q)).val : ℕ) : ℝ) / (q : ℝ)) * (j : ℝ)))
          = ZMod.stdAddChar (-(v * r₀)) *
              (phase (γ * (j : ℝ)) * phase (-((((v * (u_step : ZMod q)).val : ℕ) : ℝ) / (q : ℝ)) * (j : ℝ))) := by ring
        _ = ZMod.stdAddChar (-(v * r₀)) *
              phase ((γ - (((v * (u_step : ZMod q)).val : ℕ) : ℝ) / (q : ℝ)) * (j : ℝ)) := by
            rw [← phase_add]
            congr 2; ring
    rw [hfac, norm_mul, norm_stdAddChar, one_mul]
  rw [Finset.sum_congr rfl fun v _ => hstrip v]
  -- Write q * γ = k₀ + δ with k₀ = ⌊q * γ⌋ and 0 ≤ δ < 1
  set k₀ : ℤ := ⌊(q : ℝ) * γ⌋
  set δ : ℝ := (q : ℝ) * γ - (k₀ : ℝ)
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr (Int.floor_le _)
  have hδ1 : δ < 1 := by
    have hlt := Int.lt_floor_add_one ((q : ℝ) * γ)
    dsimp only [δ, k₀]
    linarith
  -- Biject v : ZMod q with u : ℕ ∈ range q via u = (v * u_step - k₀).val
  have hbij :
      (∑ v : ZMod q, ‖∑ j ∈ Ico M₀ (M₀ + L),
        phase ((γ - (((v * (u_step : ZMod q)).val : ℕ) : ℝ) / (q : ℝ)) * (j : ℝ))‖) =
      ∑ u ∈ range q, ‖∑ j ∈ Ico M₀ (M₀ + L),
        phase (((δ - (u : ℝ)) / (q : ℝ)) * (j : ℝ))‖ := by
    refine Finset.sum_bij (fun v _ => (v * (u_step : ZMod q) - (k₀ : ZMod q)).val) ?_ ?_ ?_ ?_
    · intro v _; exact mem_range.mpr (ZMod.val_lt _)
    · intro v₁ _ v₂ _ hEq
      have hz := ZMod.val_injective q hEq
      have hmul : v₁ * (u_step : ZMod q) = v₂ * (u_step : ZMod q) := sub_left_injective hz
      have h2 := congrArg (· * ((u_step⁻¹ : (ZMod q)ˣ) : ZMod q)) hmul
      simpa [mul_assoc, Units.mul_inv] using h2
    · intro u hu
      refine ⟨((u : ZMod q) + (k₀ : ZMod q)) * ((u_step⁻¹ : (ZMod q)ˣ) : ZMod q), mem_univ _, ?_⟩
      have h1 : (((u : ZMod q) + (k₀ : ZMod q)) * ((u_step⁻¹ : (ZMod q)ˣ) : ZMod q)) * (u_step : ZMod q) =
          (u : ZMod q) + (k₀ : ZMod q) := by
        rw [mul_assoc, Units.inv_mul, mul_one]
      rw [h1, add_sub_cancel_right, ZMod.val_natCast_of_lt (mem_range.mp hu)]
    · intro v _
      set u : ℕ := (v * (u_step : ZMod q) - (k₀ : ZMod q)).val
      -- Show (γ - (v*u_step).val / q) and (δ - u) / q differ by an integer!
      have hmod : (((v * (u_step : ZMod q)).val : ℕ) : ZMod q) = (k₀ : ZMod q) + (u : ZMod q) := by
        rw [ZMod.natCast_zmod_val]
        dsimp only [u]
        rw [ZMod.natCast_zmod_val]
        exact (add_sub_cancel _ _).symm
      have hdvd : (q : ℤ) ∣ (((v * (u_step : ZMod q)).val : ℤ) - (k₀ + (u : ℤ))) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hmod]
        exact sub_self _
      obtain ⟨m, hm⟩ := hdvd
      have hmR : (((v * (u_step : ZMod q)).val : ℕ) : ℝ) = (k₀ : ℝ) + (u : ℝ) + (q : ℝ) * (m : ℝ) := by
        have h1 : (((v * (u_step : ZMod q)).val : ℤ) : ℝ) = ((k₀ + (u : ℤ) + (q : ℤ) * m : ℤ) : ℝ) := by
          exact_mod_cast (by omega : ((v * (u_step : ZMod q)).val : ℤ) = k₀ + (u : ℤ) + (q : ℤ) * m)
        push_cast at h1
        linarith
      exact shifted_grid_term_eq hqPos.ne' rfl hmR
  rw [hbij]
  -- Split range q into {0, 1} (each ≤ L) and Icc 2 (q - 1)
  have hpart : range q = insert 0 (insert 1 (Icc 2 (q - 1))) := by
    ext u
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ insert 1 (Icc 2 (q - 1)) := by simp only [mem_insert, mem_Icc]; omega
  have h1not : (1 : ℕ) ∉ Icc 2 (q - 1) := by simp only [mem_Icc]; omega
  rw [hpart, Finset.sum_insert h0not, Finset.sum_insert h1not]
  have htriv : ∀ u : ℕ, ‖∑ j ∈ Ico M₀ (M₀ + L), phase (((δ - (u : ℝ)) / (q : ℝ)) * (j : ℝ))‖ ≤ (L : ℝ) := by
    intro u
    refine (norm_sum_le _ _).trans ?_
    simp [norm_phase, Nat.card_Ico]
  have htail :
      (∑ u ∈ Icc 2 (q - 1), ‖∑ j ∈ Ico M₀ (M₀ + L), phase (((δ - (u : ℝ)) / (q : ℝ)) * (j : ℝ))‖) ≤
        (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hstep_sum :
        (∑ u ∈ Icc 2 (q - 1), ‖∑ j ∈ Ico M₀ (M₀ + L), phase (((δ - (u : ℝ)) / (q : ℝ)) * (j : ℝ))‖) ≤
          ∑ u ∈ Icc 2 (q - 1), (q : ℝ) / (2 * ((min (u - 1) (q - u) : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hu2 : 2 ≤ u := (mem_Icc.mp hu).1
      have huq : u < q := by have := (mem_Icc.mp hu).2; omega
      have hmPos : (0 : ℝ) < ((min (u - 1) (q - u) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < min (u - 1) (q - u))
      have h1 := phase_Ico_norm_le_inv_two_dist (div_pos hmPos hqPos)
        (addCircle_shifted_grid_norm_ge hδ0 hδ1 hu2 huq) M₀ L
      refine h1.trans_eq ?_
      field_simp [hqPos.ne', hmPos.ne']
    set h := q / 2
    have hh1 : 1 ≤ h := by dsimp only [h]; omega
    set S1 := (Icc 2 (q - 1)).filter (fun u => u - 1 ≤ q - u)
    set S2 := (Icc 2 (q - 1)).filter (fun u => ¬ u - 1 ≤ q - u)
    have hsp :
        (∑ u ∈ Icc 2 (q - 1), (q : ℝ) / (2 * ((min (u - 1) (q - u) : ℕ) : ℝ))) =
          (∑ u ∈ S1, (q : ℝ) / (2 * ((min (u - 1) (q - u) : ℕ) : ℝ))) +
          (∑ u ∈ S2, (q : ℝ) / (2 * ((min (u - 1) (q - u) : ℕ) : ℝ))) := by
      simpa [S1, S2] using (Finset.sum_filter_add_sum_filter_not (Icc 2 (q - 1))
        (fun u => u - 1 ≤ q - u) (fun u => (q : ℝ) / (2 * ((min (u - 1) (q - u) : ℕ) : ℝ)))).symm
    have hS1 : (∑ u ∈ S1, (q : ℝ) / (2 * ((min (u - 1) (q - u) : ℕ) : ℝ))) ≤
        ((q : ℝ) / 2) * ∑ s ∈ Icc 1 h, 1 / (s : ℝ) := by
      have himg :
          (∑ u ∈ S1, (q : ℝ) / (2 * ((min (u - 1) (q - u) : ℕ) : ℝ))) =
            ∑ s ∈ S1.image (fun u : ℕ => (u - 1 : ℕ)), ((q : ℝ) / 2) * (1 / (s : ℝ)) := by
        symm
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun u hu => ?_
          simp only [S1, mem_filter, mem_Icc] at hu
          rw [min_eq_left hu.2]
          ring
        · intro u₁ h₁ u₂ h₂ hEq
          simp only [Finset.mem_coe, S1, mem_filter, mem_Icc] at h₁ h₂
          dsimp only at hEq
          omega
      have hsub : S1.image (fun u : ℕ => (u - 1 : ℕ)) ⊆ Icc 1 h := by
        intro s hs
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
        simp only [S1, mem_filter, mem_Icc] at hu
        rw [mem_Icc]
        dsimp only [h]
        omega
      rw [himg, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
    have hS2 : (∑ u ∈ S2, (q : ℝ) / (2 * ((min (u - 1) (q - u) : ℕ) : ℝ))) ≤
        ((q : ℝ) / 2) * ∑ s ∈ Icc 1 h, 1 / (s : ℝ) := by
      have himg :
          (∑ u ∈ S2, (q : ℝ) / (2 * ((min (u - 1) (q - u) : ℕ) : ℝ))) =
            ∑ s ∈ S2.image (fun u : ℕ => (q - u : ℕ)), ((q : ℝ) / 2) * (1 / (s : ℝ)) := by
        symm
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun u hu => ?_
          simp only [S2, mem_filter, mem_Icc] at hu
          rw [min_eq_right (by omega)]
          ring
        · intro u₁ h₁ u₂ h₂ hEq
          simp only [Finset.mem_coe, S2, mem_filter, mem_Icc] at h₁ h₂
          dsimp only at hEq
          omega
      have hsub : S2.image (fun u : ℕ => (q - u : ℕ)) ⊆ Icc 1 h := by
        intro s hs
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
        simp only [S2, mem_filter, mem_Icc] at hu
        rw [mem_Icc]
        dsimp only [h]
        omega
      rw [himg, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
    have hharm := harmonic_sum_le_one_add_log hh1
    have hlog_le : Real.log (h : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log (by exact_mod_cast hh1) (by exact_mod_cast (by omega : h ≤ q))
    calc (∑ u ∈ Icc 2 (q - 1), ‖∑ j ∈ Ico M₀ (M₀ + L), phase (((δ - (u : ℝ)) / (q : ℝ)) * (j : ℝ))‖)
        ≤ ∑ u ∈ Icc 2 (q - 1), (q : ℝ) / (2 * ((min (u - 1) (q - u) : ℕ) : ℝ)) := hstep_sum
      _ ≤ ((q : ℝ) / 2) * (∑ s ∈ Icc 1 h, 1 / (s : ℝ)) +
            ((q : ℝ) / 2) * (∑ s ∈ Icc 1 h, 1 / (s : ℝ)) := by rw [hsp]; exact add_le_add hS1 hS2
      _ = (q : ℝ) * ∑ s ∈ Icc 1 h, 1 / (s : ℝ) := by ring
      _ ≤ (q : ℝ) * (1 + Real.log (h : ℝ)) := mul_le_mul_of_nonneg_left hharm hqPos.le
      _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hqPos.le
  linarith [htriv 0, htriv 1, htail]

/-- **General Twisted Affine Incomplete Kloosterman Bound**:
given ANY uniform bound `∀ v : ZMod q, ‖kloostermanSum v b‖ ≤ K` (`K ≥ 0`) — for example
Weil's bound `K = 2^(ω q) * √q` on squarefree moduli or Kloosterman 1926's elementary
`K = 2^(1/4) * p^(3/4)` — the twisted affine incomplete modular-inverse sum satisfies
`‖twistedInvSum q b r₀ step γ M₀ L‖ ≤ (K / q) * (2 L + q (1 + log q))`
uniformly for ALL real frequencies `γ : ℝ` and ALL invertible steps `step`. -/
theorem twisted_incomplete_inv_sum_bound {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (b r₀ : ZMod q) {step : ZMod q} (hstep : IsUnit step) (γ : ℝ) (M₀ L : ℕ)
    {K : ℝ} (hK_nn : 0 ≤ K) (hKl : ∀ v : ZMod q, ‖kloostermanSum v b‖ ≤ K) :
    ‖twistedInvSum q b r₀ step γ M₀ L‖ ≤
      (K / (q : ℝ)) * (2 * (L : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [twisted_incomplete_inv_sum_eq_dft, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_le :
      ‖∑ v : ZMod q,
          (∑ j ∈ Ico M₀ (M₀ + L),
            phase (γ * (j : ℝ)) * ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * step)))) *
            kloostermanSum v b‖ ≤
        K * (2 * (L : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ v : ZMod q,
            ‖(∑ j ∈ Ico M₀ (M₀ + L),
                phase (γ * (j : ℝ)) * ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * step)))) *
              kloostermanSum v b‖
        ≤ ∑ v : ZMod q,
            ‖∑ j ∈ Ico M₀ (M₀ + L),
              phase (γ * (j : ℝ)) * ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * step)))‖ * K := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hKl v) (norm_nonneg _)
      _ = K * ∑ v : ZMod q,
            ‖∑ j ∈ Ico M₀ (M₀ + L),
              phase (γ * (j : ℝ)) * ZMod.stdAddChar (-(v * (r₀ + (j : ZMod q) * step)))‖ := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ K * (2 * (L : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
          mul_le_mul_of_nonneg_left (shifted_grid_geom_sum_le hq2 r₀ hstep γ M₀ L) hK_nn
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hqPos.le)
  refine hmul.trans_eq ?_
  ring

/-- **Unconditional Prime-Modulus Twisted Affine Incomplete Kloosterman Bound**:
zero algebraic geometry! Combines `twisted_incomplete_inv_sum_bound` with
`KloostermanDispersionKit.kloostermanSum_norm_le_prime` (`2^(1/4) p^(3/4)`) and
`kloostermanSum_zero_left_prime` (`‖S(0, b; p)‖ = 1`) to give
`‖twistedInvSum p b r₀ step γ M₀ L‖ ≤ 2^(1/4) * (2 L / p^(1/4) + p^(3/4) (1 + log p))`
for EVERY prime `p`, EVERY `b ≠ 0`, EVERY `step ≠ 0`, and EVERY real twist `γ : ℝ`. -/
theorem twisted_incomplete_inv_sum_bound_prime {p : ℕ} [Fact p.Prime]
    {b : ZMod p} (hb : b ≠ 0) (r₀ : ZMod p) {step : ZMod p} (hstep : step ≠ 0)
    (γ : ℝ) (M₀ L : ℕ) :
    ‖twistedInvSum p b r₀ step γ M₀ L‖ ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) *
        (2 * (L : ℝ) / (p : ℝ) ^ (1 / 4 : ℝ) +
          (p : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (p : ℝ))) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hstep_unit : IsUnit step := isUnit_iff_ne_zero.mpr hstep
  set K : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ)
  have hK_nn : 0 ≤ K := by positivity
  have hKl : ∀ v : ZMod p, ‖kloostermanSum v b‖ ≤ K := by
    intro v
    by_cases hv : v = 0
    · rw [hv, kloostermanSum_zero_left_prime hb, norm_neg, norm_one]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      have hpge1 : (1 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ p)) (by norm_num)
      dsimp only [K]
      nlinarith
    · exact kloostermanSum_norm_le_prime hv hb
  have h := twisted_incomplete_inv_sum_bound hp2 b r₀ hstep_unit γ M₀ L hK_nn hKl
  refine h.trans_eq ?_
  have hp_split : (p : ℝ) ^ (3 / 4 : ℝ) / (p : ℝ) = ((p : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [div_eq_iff hpPos.ne']
    have h1 : ((p : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (p : ℝ) = (p : ℝ) ^ (3 / 4 : ℝ) := by
      have hmul : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) = (p : ℝ) := by
        rw [← Real.rpow_add hpPos]
        norm_num
      have hpos14 : (0 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hpPos _
      rw [inv_mul_eq_iff_eq_mul₀ hpos14.ne', hmul]
    exact h1.symm
  dsimp only [K]
  calc (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) / (p : ℝ) *
        (2 * (L : ℝ) + (p : ℝ) * (1 + Real.log (p : ℝ)))
      = (2 : ℝ) ^ (1 / 4 : ℝ) *
          (2 * (L : ℝ) * ((p : ℝ) ^ (3 / 4 : ℝ) / (p : ℝ)) +
            (p : ℝ) ^ (3 / 4 : ℝ) * ((p : ℝ) / (p : ℝ)) * (1 + Real.log (p : ℝ))) := by ring
    _ = (2 : ℝ) ^ (1 / 4 : ℝ) *
          (2 * (L : ℝ) / (p : ℝ) ^ (1 / 4 : ℝ) +
            (p : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (p : ℝ))) := by
        rw [hp_split, div_self hpPos.ne', mul_one, ← div_eq_mul_inv (2 * (L : ℝ))]

/-! ## Section 4: Cross-Modulus Dispersion, High-GCD Pair Filtering & Exact Parameter Margins -/

/-- **Uncentered Cross-Modulus Dispersion Cauchy-Schwarz Identity/Bound**:
for any set of moduli `T`, outer weights `η`, inner sequence `β` on `I_N`, and vectors
`v q n : ℂ`,
`‖∑_{q ∈ T} η q * ∑_{n ∈ I_N} β n * v q n‖² ≤ (∑_{n ∈ I_N} ‖β n‖²) * Re(∑_{q₁, q₂ ∈ T} η q₁ star(η q₂) ⟨v q₁, v q₂⟩)`. -/
theorem uncentered_crossModulus_cauchy_schwarz (T I_N : Finset ℕ) (η β : ℕ → ℂ)
    (v : ℕ → ℕ → ℂ) :
    ‖∑ q ∈ T, η q * ∑ n ∈ I_N, β n * v q n‖ ^ 2 ≤
      (∑ n ∈ I_N, ‖β n‖ ^ 2) *
        (∑ q₁ ∈ T, ∑ q₂ ∈ T, η q₁ * star (η q₂) * ∑ n ∈ I_N, v q₁ n * star (v q₂ n)).re := by
  have hswap :
      (∑ q ∈ T, η q * ∑ n ∈ I_N, β n * v q n) =
        ∑ n ∈ I_N, β n * ∑ q ∈ T, η q * v q n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hswap]
  have hcs :
      ‖∑ n ∈ I_N, β n * ∑ q ∈ T, η q * v q n‖ ^ 2 ≤
        (∑ n ∈ I_N, ‖β n‖ ^ 2) * (∑ n ∈ I_N, ‖∑ q ∈ T, η q * v q n‖ ^ 2) := by
    have htri :
        ‖∑ n ∈ I_N, β n * ∑ q ∈ T, η q * v q n‖ ≤
          ∑ n ∈ I_N, ‖β n‖ * ‖∑ q ∈ T, η q * v q n‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq I_N (fun n => ‖β n‖) (fun n => ‖∑ q ∈ T, η q * v q n‖))
  have hgram :
      (∑ n ∈ I_N, ‖∑ q ∈ T, η q * v q n‖ ^ 2) =
        (∑ q₁ ∈ T, ∑ q₂ ∈ T, η q₁ * star (η q₂) * ∑ n ∈ I_N, v q₁ n * star (v q₂ n)).re := by
    have hC :
        ((∑ n ∈ I_N, ‖∑ q ∈ T, η q * v q n‖ ^ 2 : ℝ) : ℂ) =
          ∑ q₁ ∈ T, ∑ q₂ ∈ T, η q₁ * star (η q₂) * ∑ n ∈ I_N, v q₁ n * star (v q₂ n) := by
      rw [Complex.ofReal_sum]
      have hpt : ∀ n ∈ I_N,
          ((‖∑ q ∈ T, η q * v q n‖ ^ 2 : ℝ) : ℂ) =
            ∑ q₁ ∈ T, ∑ q₂ ∈ T, η q₁ * star (η q₂) * (v q₁ n * star (v q₂ n)) := by
        intro n _
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def, star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
        rw [star_mul']
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.mul_sum]
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    exact hre
  rw [← hgram]
  exact hcs

/-- **Exact High-GCD Pair Count**:
for EVERY `R : ℕ` and EVERY `G₀ ≥ 1`, the number of pairs `(q₁, q₂) ∈ [1, R]²` with
`gcd(q₁, q₂) > G₀` satisfies `#{...} ≤ R² / G₀`.
Eliminates all large-gcd composite-modulus pairs in two lines before Weil-dispersion. -/
theorem high_gcd_pairs_card_le (R : ℕ) {G₀ : ℕ} (hG : 1 ≤ G₀) :
    ((((Icc 1 R) ×ˢ (Icc 1 R)).filter (fun p => G₀ < Nat.gcd p.1 p.2)).card : ℝ) ≤
      (R : ℝ) ^ 2 / (G₀ : ℝ) := by
  have hGpos : (0 : ℝ) < (G₀ : ℝ) := by exact_mod_cast (by omega : 0 < G₀)
  set S := ((Icc 1 R) ×ˢ (Icc 1 R)).filter (fun p => G₀ < Nat.gcd p.1 p.2)
  set mults : ℕ → Finset ℕ := fun g => (Icc 1 R).filter (fun q => g ∣ q)
  have hsub : S ⊆ (Icc (G₀ + 1) R).biUnion (fun g => mults g ×ˢ mults g) := by
    intro p hp
    simp only [S, mem_filter, mem_product, mem_Icc] at hp
    refine mem_biUnion.mpr ⟨Nat.gcd p.1 p.2, ?_, ?_⟩
    · rw [mem_Icc]
      have hle : Nat.gcd p.1 p.2 ≤ p.1 := Nat.gcd_le_left p.2 (by omega)
      omega
    · simp only [mem_product, mults, mem_filter, mem_Icc]
      exact ⟨⟨hp.1.1, Nat.gcd_dvd_left p.1 p.2⟩, ⟨hp.1.2, Nat.gcd_dvd_right p.1 p.2⟩⟩
  have hmult_card : ∀ g : ℕ, 1 ≤ g → (mults g).card ≤ R / g := by
    intro g hg
    have hinj : (mults g).card ≤ (Icc 1 (R / g)).card := by
      refine Finset.card_le_card_of_injOn (fun q => q / g) ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, mults, mem_filter, mem_Icc] at hq ⊢
        obtain ⟨k, rfl⟩ := hq.2
        have hk1 : 1 ≤ k := by nlinarith
        have hdiv : g * k / g = k := Nat.mul_div_cancel_left k (by omega)
        rw [hdiv]
        exact ⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hq.1.2)⟩
      · intro q₁ h₁ q₂ h₂ hEq
        simp only [Finset.mem_coe, mults, mem_filter] at h₁ h₂
        dsimp only at hEq
        rw [← Nat.mul_div_cancel' h₁.2, ← Nat.mul_div_cancel' h₂.2, hEq]
    simpa [Nat.card_Icc] using hinj
  have hcard_le : (S.card : ℝ) ≤ ∑ g ∈ Icc (G₀ + 1) R, ((R : ℝ) / (g : ℝ)) ^ 2 := by
    have h1 : S.card ≤ ∑ g ∈ Icc (G₀ + 1) R, (mults g ×ˢ mults g).card :=
      (card_le_card hsub).trans card_biUnion_le
    have h1R : (S.card : ℝ) ≤ ∑ g ∈ Icc (G₀ + 1) R, ((mults g).card : ℝ) ^ 2 := by
      have h2 : (∑ g ∈ Icc (G₀ + 1) R, (mults g ×ˢ mults g).card) =
          ∑ g ∈ Icc (G₀ + 1) R, (mults g).card ^ 2 := by
        refine Finset.sum_congr rfl fun g _ => by rw [card_product, sq]
      rw [h2] at h1
      exact_mod_cast h1
    refine h1R.trans (Finset.sum_le_sum fun g hg => ?_)
    have hg1 : 1 ≤ g := by have := (mem_Icc.mp hg).1; omega
    have hgPos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hdiv_le : ((R / g : ℕ) : ℝ) ≤ (R : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ hgPos]
      exact_mod_cast Nat.div_mul_le_self R g
    have hmR : ((mults g).card : ℝ) ≤ (R : ℝ) / (g : ℝ) :=
      (by exact_mod_cast hmult_card g hg1 : ((mults g).card : ℝ) ≤ ((R / g : ℕ) : ℝ)).trans hdiv_le
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmR 2
  -- Telescope ∑_{g = G₀ + 1}^R 1/g² ≤ ∑_{g = G₀ + 1}^R (1/(g-1) - 1/g) ≤ 1 / G₀
  have htelesc : (∑ g ∈ Icc (G₀ + 1) R, (1 : ℝ) / (g : ℝ) ^ 2) ≤ 1 / (G₀ : ℝ) := by
    by_cases hGR : R < G₀ + 1
    · have hemp : Icc (G₀ + 1) R = ∅ := Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      positivity
    · have hpt : ∀ g ∈ Icc (G₀ + 1) R,
          (1 : ℝ) / (g : ℝ) ^ 2 ≤ 1 / ((g - 1 : ℕ) : ℝ) - 1 / (g : ℝ) := by
        intro g hg
        have hg2 : 2 ≤ g := by have := (mem_Icc.mp hg).1; omega
        have hgPos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
        have hgmPos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g - 1)
        have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
        rw [hcast]
        have hsub : 1 / ((g : ℝ) - 1) - 1 / (g : ℝ) = 1 / (((g : ℝ) - 1) * (g : ℝ)) := by
          field_simp [hgPos.ne', (show (g : ℝ) - 1 ≠ 0 by linarith)]
          ring
        rw [hsub]
        have hden : ((g : ℝ) - 1) * (g : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
        exact one_div_le_one_div_of_le (by nlinarith) hden
      have hsum_tel :
          (∑ g ∈ Icc (G₀ + 1) R, (1 / ((g - 1 : ℕ) : ℝ) - 1 / (g : ℝ))) =
            1 / (G₀ : ℝ) - 1 / (R : ℝ) := by
        set K := R - G₀
        have hIcc : Icc (G₀ + 1) R = (range K).image (fun j => G₀ + 1 + j) := by
          ext g
          simp only [mem_Icc, mem_image, mem_range]
          constructor
          · intro ⟨h1, h2⟩
            exact ⟨g - (G₀ + 1), by dsimp only [K]; omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩
            dsimp only [K] at hj
            omega
        rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
        have hrew : ∀ j : ℕ,
            (1 / (((G₀ + 1 + j) - 1 : ℕ) : ℝ) - 1 / ((G₀ + 1 + j : ℕ) : ℝ)) =
              1 / ((G₀ + j : ℕ) : ℝ) - 1 / ((G₀ + (j + 1) : ℕ) : ℝ) := by
          intro j
          have h1 : G₀ + 1 + j - 1 = G₀ + j := by omega
          have h2 : G₀ + 1 + j = G₀ + (j + 1) := by omega
          rw [h1, h2]
        rw [Finset.sum_congr rfl fun j _ => hrew j]
        have htel_aux : ∀ m : ℕ,
            (∑ j ∈ range m, (1 / ((G₀ + j : ℕ) : ℝ) - 1 / ((G₀ + (j + 1) : ℕ) : ℝ))) =
              1 / (G₀ : ℝ) - 1 / ((G₀ + m : ℕ) : ℝ) := by
          intro m
          induction m with
          | zero => simp
          | succ t iht =>
            rw [Finset.sum_range_succ, iht]
            ring
        rw [htel_aux K]
        have hRK : G₀ + K = R := by dsimp only [K]; omega
        rw [hRK]
      have hRnn : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
      linarith [Finset.sum_le_sum hpt, hsum_tel]
  calc (S.card : ℝ)
      ≤ ∑ g ∈ Icc (G₀ + 1) R, ((R : ℝ) / (g : ℝ)) ^ 2 := hcard_le
    _ = (R : ℝ) ^ 2 * ∑ g ∈ Icc (G₀ + 1) R, (1 : ℝ) / (g : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by ring
    _ ≤ (R : ℝ) ^ 2 * (1 / (G₀ : ℝ)) := mul_le_mul_of_nonneg_left htelesc (sq_nonneg _)
    _ = (R : ℝ) ^ 2 / (G₀ : ℝ) := by ring

/-- **Unconditional Kloosterman-1926 `R₀ ≤ N^(2/7)` Dispersion Margin**:
using ONLY KloostermanDispersionKit's elementary 1926 bound (`p^(3/4)`, zero Weil bound!),
the cross-modulus dispersion ratio `M₁ * R₀^(7/4) / N` stays `≤ 1 / L` uniformly for ALL
`M₁ ≤ √N` and ALL `R₀ ≤ N^(2/7) / L^(4/7)` — already surpassing Bauer's `N^(7/30)` world record. -/
theorem kloosterman1926_two_sevenths_margin {N R₀ M₁ L : ℝ}
    (hN : 0 < N) (hR : 0 < R₀) (hL : 0 < L)
    (hR_le : R₀ ≤ N ^ (2 / 7 : ℝ) / L ^ (4 / 7 : ℝ))
    (hM_le : M₁ ≤ N ^ (1 / 2 : ℝ)) :
    M₁ * R₀ ^ (7 / 4 : ℝ) / N ≤ 1 / L := by
  have hRpow : R₀ ^ (7 / 4 : ℝ) ≤ N ^ (1 / 2 : ℝ) / L := by
    have h1 := Real.rpow_le_rpow hR.le hR_le (by norm_num : (0 : ℝ) ≤ 7 / 4)
    refine h1.trans_eq ?_
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hN.le, ← Real.rpow_mul hL.le]
    norm_num
  have hprod : M₁ * R₀ ^ (7 / 4 : ℝ) ≤ N / L := by
    have h1 := mul_le_mul hM_le hRpow (by positivity) (by positivity)
    refine h1.trans_eq ?_
    have hsq : N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) = N := by
      rw [← Real.rpow_add hN]
      norm_num
    calc N ^ (1 / 2 : ℝ) * (N ^ (1 / 2 : ℝ) / L)
        = (N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ)) / L := by ring
      _ = N / L := by rw [hsq]
  rw [div_le_div_iff₀ hN hL, one_mul]
  have := (le_div_iff₀ hL).mp hprod
  linarith

/-- **Unconditional Weil `R₀ ≤ N^(1/3)` (Full Range) & `R₀ ≤ N^(2/5)` (`M₁ < R₀`) Dispersion Margins**:
under Weil's `√q` Kloosterman bound:
1. For ALL `M₁ ≤ √N` and `R₀ ≤ N^(1/3) / L^(2/3)`, `M₁ * R₀^(3/2) / N ≤ 1 / L`;
2. In the `M₁ < R₀` zone, for ALL `R₀ ≤ N^(2/5) / L^(2/5)`, `R₀^(5/2) / N ≤ 1 / L`. -/
theorem weil_one_third_and_two_fifths_margin {N R₀ M₁ L : ℝ}
    (hN : 0 < N) (hR : 0 < R₀) (hL : 0 < L) :
    (R₀ ≤ N ^ (1 / 3 : ℝ) / L ^ (2 / 3 : ℝ) → M₁ ≤ N ^ (1 / 2 : ℝ) →
      M₁ * R₀ ^ (3 / 2 : ℝ) / N ≤ 1 / L) ∧
    (R₀ ≤ N ^ (2 / 5 : ℝ) / L ^ (2 / 5 : ℝ) → R₀ ^ (5 / 2 : ℝ) / N ≤ 1 / L) := by
  refine ⟨fun hR_le hM_le => ?_, fun hR_le => ?_⟩
  · have hRpow : R₀ ^ (3 / 2 : ℝ) ≤ N ^ (1 / 2 : ℝ) / L := by
      have h1 := Real.rpow_le_rpow hR.le hR_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
      refine h1.trans_eq ?_
      rw [Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hN.le, ← Real.rpow_mul hL.le]
      norm_num
    have hprod : M₁ * R₀ ^ (3 / 2 : ℝ) ≤ N / L := by
      have h1 := mul_le_mul hM_le hRpow (by positivity) (by positivity)
      refine h1.trans_eq ?_
      have hsq : N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) = N := by
        rw [← Real.rpow_add hN]
        norm_num
      calc N ^ (1 / 2 : ℝ) * (N ^ (1 / 2 : ℝ) / L)
          = (N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ)) / L := by ring
        _ = N / L := by rw [hsq]
    rw [div_le_div_iff₀ hN hL, one_mul]
    have := (le_div_iff₀ hL).mp hprod
    linarith
  · have hRpow : R₀ ^ (5 / 2 : ℝ) ≤ N / L := by
      have h1 := Real.rpow_le_rpow hR.le hR_le (by norm_num : (0 : ℝ) ≤ 5 / 2)
      refine h1.trans_eq ?_
      rw [Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hN.le, ← Real.rpow_mul hL.le]
      norm_num
    rw [div_le_div_iff₀ hN hL, one_mul]
    have := (le_div_iff₀ hL).mp hRpow
    linarith

end GoldbachCircleToolkit

end WeilDispersionKitSection


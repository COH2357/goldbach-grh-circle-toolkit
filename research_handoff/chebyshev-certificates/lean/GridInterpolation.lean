import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ChebyshevCertificates.Grid

noncomputable section

def controlLeft (a b c d : ℝ) : ℝ := (-2 * a + 15 * b + 6 * c - d) / 18

def controlRight (a b c d : ℝ) : ℝ := (-a + 6 * b + 15 * c - 2 * d) / 18

def interp4 (a b c d t : ℝ) : ℝ :=
  -(t * (t - 1) * (t - 2)) / 6 * a
  + (t + 1) * (t - 1) * (t - 2) / 2 * b
  - (t + 1) * t * (t - 2) / 2 * c
  + (t + 1) * t * (t - 1) / 6 * d

theorem interpolant_bound {a b c d t M : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hb : b ≤ M) (hc : c ≤ M)
    (hl : controlLeft a b c d ≤ M) (hr : controlRight a b c d ≤ M) :
    interp4 a b c d t ≤ M := by
  have ht : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have h₁ : 0 ≤ (1 - t) ^ 3 := pow_nonneg ht _
  have h₂ : 0 ≤ 3 * t * (1 - t) ^ 2 := by positivity
  have h₃ : 0 ≤ 3 * t ^ 2 * (1 - t) := by positivity
  have h₄ : 0 ≤ t ^ 3 := pow_nonneg ht₀ _
  calc
    interp4 a b c d t =
        (1 - t) ^ 3 * b
        + (3 * t * (1 - t) ^ 2) * controlLeft a b c d
        + (3 * t ^ 2 * (1 - t)) * controlRight a b c d
        + t ^ 3 * c := by
          unfold interp4 controlLeft controlRight
          ring
    _ ≤ (1 - t) ^ 3 * M
        + (3 * t * (1 - t) ^ 2) * M
        + (3 * t ^ 2 * (1 - t)) * M
        + t ^ 3 * M := by
          gcongr
    _ = M := by ring

private theorem fourth_polynomial (a b c d e x : ℝ) :
    iteratedDeriv 4 (fun v : ℝ => a + b * v + c * v ^ 2 + d * v ^ 3 + e * v ^ 4) x =
      24 * e := by
  have heq : (fun v : ℝ => a + b * v + c * v ^ 2 + d * v ^ 3 + e * v ^ 4) =
      fun v : ℝ => a + b * v ^ 1 + c * v ^ 2 + d * v ^ 3 + e * v ^ 4 := by
    funext v
    rw [pow_one]
  rw [heq]
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  have hlin : iteratedDeriv 4 (fun v : ℝ => b * v) x = 0 := by
    change iteratedDeriv 4 (b * id ·) x = 0
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_id]
    norm_num
  simp [hlin, iteratedDeriv_const, iteratedDeriv_const_mul_field, iteratedDeriv_pow, mul_comm]

private theorem root_between {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b)
    (ha : g a = 0) (hb : g b = 0) : ∃ z, a < z ∧ z < b ∧ deriv g z = 0 := by
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_zero hab hg.continuousOn (ha.trans hb.symm)
  exact ⟨z, hz.1, hz.2, he⟩

private theorem fourth_root {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {a b t c d : ℝ} (hab : a < b) (hbt : b < t) (htc : t < c) (hcd : c < d)
    (ha : f a = 0) (hb : f b = 0) (ht : f t = 0) (hc : f c = 0) (hd : f d = 0) :
    ∃ z, a < z ∧ z < d ∧ iteratedDeriv 4 f z = 0 := by
  have h1 : Continuous (iteratedDeriv 1 f) := hf.continuous_iteratedDeriv 1 (by decide)
  have h2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 (by decide)
  have h3 : Continuous (iteratedDeriv 3 f) := hf.continuous_iteratedDeriv 3 (by decide)
  obtain ⟨a₁,haL,haR,ha₁⟩ := root_between hf.continuous hab ha hb
  obtain ⟨b₁,hbL,hbR,hb₁⟩ := root_between hf.continuous hbt hb ht
  obtain ⟨c₁,hcL,hcR,hc₁⟩ := root_between hf.continuous htc ht hc
  obtain ⟨d₁,hdL,hdR,hd₁⟩ := root_between hf.continuous hcd hc hd
  rw [← iteratedDeriv_one] at ha₁ hb₁ hc₁ hd₁
  obtain ⟨a₂,ha₂L,ha₂R,ha₂⟩ := root_between h1 (haR.trans hbL) ha₁ hb₁
  obtain ⟨b₂,hb₂L,hb₂R,hb₂⟩ := root_between h1 (hbR.trans hcL) hb₁ hc₁
  obtain ⟨c₂,hc₂L,hc₂R,hc₂⟩ := root_between h1 (hcR.trans hdL) hc₁ hd₁
  rw [← iteratedDeriv_succ] at ha₂ hb₂ hc₂
  obtain ⟨a₃,ha₃L,ha₃R,ha₃⟩ := root_between h2 (ha₂R.trans hb₂L) ha₂ hb₂
  obtain ⟨b₃,hb₃L,hb₃R,hb₃⟩ := root_between h2 (hb₂R.trans hc₂L) hb₂ hc₂
  rw [← iteratedDeriv_succ] at ha₃ hb₃
  obtain ⟨z,hzL,hzR,hz⟩ := root_between h3 (ha₃R.trans hb₃L) ha₃ hb₃
  refine ⟨z, haL.trans (ha₂L.trans (ha₃L.trans hzL)),
    hzR.trans (hb₃R.trans (hc₂R.trans hdR)), ?_⟩
  rw [show (4 : ℕ) = 3 + 1 by rfl, iteratedDeriv_succ]
  exact hz

theorem interpolant_error {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {t K : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hK : ∀ z ∈ Set.Icc (-1 : ℝ) 2, |iteratedDeriv 4 f z| ≤ K) :
    |f t - interp4 (f (-1)) (f 0) (f 1) (f 2) t| ≤ (3 / 128 : ℝ) * K := by
  have hKn : 0 ≤ K := (abs_nonneg _).trans (hK 0 (by norm_num))
  rcases ht₀.eq_or_lt with h | h₀
  · subst t
    rw [show f 0 - interp4 (f (-1)) (f 0) (f 1) (f 2) 0 = 0 by
      norm_num [interp4], abs_zero]
    positivity
  rcases ht₁.eq_or_lt with h | h₁
  · subst t
    rw [show f 1 - interp4 (f (-1)) (f 0) (f 1) (f 2) 1 = 0 by
      norm_num [interp4], abs_zero]
    positivity
  let P : ℝ → ℝ := interp4 (f (-1)) (f 0) (f 1) (f 2)
  let W := fun z : ℝ => (z + 1) * z * (z - 1) * (z - 2)
  have hW : W t ≠ 0 := by
    dsimp [W]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt h₀))
        (ne_of_lt (by linarith))) (ne_of_lt (by linarith))
  let R := (f t - P t) / W t
  let Q := fun z => P z + R * W z
  let g := fun z => f z - Q z
  have hQ : ContDiff ℝ 4 Q := by
    unfold Q P W interp4
    fun_prop
  have hg : ContDiff ℝ 4 g := hf.sub hQ
  have hRt : R * W t = f t - P t := div_mul_cancel₀ _ hW
  have hG0 : g (-1) = 0 := by norm_num [g, Q, P, W, interp4]
  have hG1 : g 0 = 0 := by norm_num [g, Q, P, W, interp4]
  have hGt : g t = 0 := by simp [g, Q, hRt]
  have hG2 : g 1 = 0 := by norm_num [g, Q, P, W, interp4]
  have hG3 : g 2 = 0 := by norm_num [g, Q, P, W, interp4]
  obtain ⟨z,hzL,hzR,hz⟩ := fourth_root hg (by norm_num) h₀ h₁ (by norm_num)
    hG0 hG1 hGt hG2 hG3
  have hp4 : iteratedDeriv 4 Q z = 24 * R := by
    let a := f (-1)
    let b := f 0
    let c := f 1
    let d := f 2
    have hQeq : Q = fun v : ℝ => b + (-a / 3 - b / 2 + c - d / 6 + 2 * R) * v +
      (a / 2 - b + c / 2 - R) * v ^ 2 + (-a / 6 + b / 2 - c / 2 + d / 6 - 2 * R) * v ^ 3 +
      R * v ^ 4 := by
      funext v
      unfold Q P W interp4 a b c d
      ring
    rw [hQeq]
    exact fourth_polynomial _ _ _ _ _ _
  unfold g at hz
  rw [iteratedDeriv_fun_sub hf.contDiffAt hQ.contDiffAt, hp4] at hz
  have hm := hK z ⟨hzL.le,hzR.le⟩
  rw [show iteratedDeriv 4 f z = 24 * R by linarith only [hz], abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (24 : ℝ))] at hm
  have hRn : |R| ≤ K / 24 := by linarith
  have hWax : |W t| = (t * (1-t)) * (2 + t * (1-t)) := by
    unfold W
    have hn : (t + 1) * t * (t - 1) * (t - 2) ≥ 0 :=
      mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by linarith)
    rw [abs_of_nonneg hn]
    ring
  have htprod : t * (1-t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have htprod0 : 0 ≤ t * (1-t) := by positivity
  have hWn : |W t| ≤ 9 / 16 := by
    rw [hWax]
    exact (mul_le_mul htprod (show 2 + t * (1-t) ≤ 9 / 4 by linarith)
      (by positivity) (by norm_num)).trans_eq (by norm_num)
  change |f t - P t| ≤ _
  rw [← hRt, abs_mul]
  calc
    |R| * |W t| ≤ (K / 24) * (9 / 16) :=
      mul_le_mul hRn hWn (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Upper enclosure on the entire cell from approximate samples and Bernstein controls.
Use `f (t₀ + h * z)` for a cell of width `h`, with the fourth derivative bound scaled by `h^4`. -/
theorem upper_on_cell {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {a b c d ε K M t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (ha : |f (-1) - a| ≤ ε) (hb : |f 0 - b| ≤ ε)
    (hc : |f 1 - c| ≤ ε) (hd : |f 2 - d| ≤ ε)
    (hbM : b ≤ M) (hcM : c ≤ M)
    (hlM : controlLeft a b c d ≤ M) (hrM : controlRight a b c d ≤ M)
    (hK : ∀ z ∈ Set.Icc (-1 : ℝ) 2, |iteratedDeriv 4 f z| ≤ K) :
    f t ≤ M + (4 / 3 : ℝ) * ε + (3 / 128 : ℝ) * K := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans ha
  obtain ⟨haL, haU⟩ := abs_le.mp ha
  obtain ⟨hbL, hbU⟩ := abs_le.mp hb
  obtain ⟨hcL, hcU⟩ := abs_le.mp hc
  obtain ⟨hdL, hdU⟩ := abs_le.mp hd
  have hl : controlLeft (f (-1)) (f 0) (f 1) (f 2) ≤ M + 4/3*ε := by
    unfold controlLeft at hlM ⊢
    linarith only [hlM, haL, hbU, hcU, hdL]
  have hr : controlRight (f (-1)) (f 0) (f 1) (f 2) ≤ M + 4/3*ε := by
    unfold controlRight at hrM ⊢
    linarith only [hrM, haL, hbU, hcU, hdL]
  have h := interpolant_bound ht₀ ht₁
    (by linarith only [hbM, hbU, hε]) (by linarith only [hcM, hcU, hε]) hl hr
  linarith only [h, (abs_le.mp (interpolant_error hf ht₀ ht₁ hK)).2]

end

end ChebyshevCertificates.Grid

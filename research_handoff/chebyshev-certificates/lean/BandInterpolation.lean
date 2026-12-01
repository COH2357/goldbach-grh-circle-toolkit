import PhaseAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Lagrange

open Finset Polynomial Set
open scoped BigOperators

namespace ChebyshevCertificates.Interpolation

noncomputable section

private theorem iteratedRolle (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (xs : Fin (n + 1) → ℝ) (hs : StrictMono xs) (hz : ∀ i, f (xs i) = 0) :
    ∃ y, iteratedDeriv n f y = 0 := by
  induction n generalizing f with
  | zero => exact ⟨xs 0, by simpa using hz 0⟩
  | succ n ih =>
    have hmid (i : Fin (n + 1)) : ∃ y ∈ Ioo (xs i.castSucc) (xs i.succ), deriv f y = 0 := by
      exact exists_deriv_eq_zero (hs (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
        hf.continuous.continuousOn
        ((hz _).trans (hz _).symm)
    choose ys hys h0 using hmid
    have hmono : StrictMono ys := by
      intro i j hij
      have h : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        exact hij
      exact (hys i).2.trans ((hs.monotone h).trans_lt (hys j).1)
    rw [iteratedDeriv_succ']
    exact ih hf.deriv' ys hmono h0

private theorem contDiff_eval (p : ℝ[X]) (n : ℕ) : ContDiff ℝ n (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa only [eval_add] using hf.add hg
  | monomial m a =>
    simpa only [eval_monomial, id_eq] using
      (contDiff_const.mul (contDiff_id.pow m) : ContDiff ℝ n (fun x : ℝ => a * x^m))

private theorem iteratedDeriv_eval (p : ℝ[X]) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => p.eval y) x = (derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', show deriv (fun y => p.eval y) = fun y => p.derivative.eval y from
      _root_.funext (fun _ => p.deriv), ih, Function.iterate_succ_apply]

/-- Lagrange's remainder bound at a real point, expressed as a nodal product. -/
theorem real_interpolation_error (s : Finset ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ s.card f)
    {B : ℝ} (hB : ∀ y, |iteratedDeriv s.card f y| ≤ B) (x : ℝ) :
    |f x - (Lagrange.interpolate s id f).eval x| ≤
      B / (s.card.factorial : ℝ) * ∏ y ∈ s, |x - y| := by
  classical
  let p := Lagrange.interpolate s id f
  let q := Lagrange.nodal s (id : ℝ → ℝ)
  have hfit (y : ℝ) (hy : y ∈ s) : p.eval y = f y :=
    Lagrange.eval_interpolate_at_node f (fun _ _ _ _ h => h) hy
  have hq (y : ℝ) : q.eval y = ∏ z ∈ s, (y - z) := Lagrange.eval_nodal
  by_cases hx : x ∈ s
  · have hprod : ∏ y ∈ s, |x-y| = 0 :=
      Finset.prod_eq_zero hx (by simp)
    rw [← show p = Lagrange.interpolate s id f from rfl, hfit _ hx, sub_self, abs_zero,
      hprod, mul_zero]
  have hq0 : q.eval x ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro y hy h
    exact hx (h ▸ hy)
  let c := (f x - p.eval x) / q.eval x
  let g (y : ℝ) := f y - p.eval y - c * q.eval y
  have hg : ContDiff ℝ s.card g :=
    (hf.sub (contDiff_eval p _)).sub (contDiff_const.mul (contDiff_eval q _))
  have hzeros (y : ℝ) (hy : y ∈ insert x s) : g y = 0 := by
    rcases mem_insert.mp hy with hy | hy
    · subst y
      dsimp [g, c]
      rw [div_mul_cancel₀ _ hq0, sub_self]
    · have hqy : q.eval y = 0 := Lagrange.eval_nodal_at_node hy
      simp [g, hfit y hy, hqy]
  have hcard : (insert x s).card = s.card + 1 := card_insert_of_notMem hx
  let order := (insert x s).orderEmbOfFin hcard
  obtain ⟨z, hz⟩ := iteratedRolle _ hg order order.strictMono
    (fun i => hzeros _ (Finset.orderEmbOfFin_mem (insert x s) hcard i))
  have hd : p.degree < s.card := Lagrange.degree_interpolate_lt _ (fun _ _ _ _ h => h)
  have hnd : derivative^[s.card] q = (s.card.factorial : ℝ[X]) := by
    unfold q
    rw [Lagrange.nodal_eq]
    simp only [id_eq]
    rw [iterate_derivative_prod_X_sub_C le_rfl]
    simp
  have hpEval := contDiff_eval p s.card
  have hqEval := contDiff_eval q s.card
  change iteratedDeriv s.card (fun y => (f y - p.eval y) - c * q.eval y) z = 0 at hz
  rw [iteratedDeriv_fun_sub (hf.sub hpEval).contDiffAt
    (contDiff_const.mul hqEval).contDiffAt,
    iteratedDeriv_fun_sub hf.contDiffAt hpEval.contDiffAt,
    iteratedDeriv_const_mul c hqEval.contDiffAt,
    iteratedDeriv_eval, iteratedDeriv_eval, iterate_derivative_eq_zero_of_degree_lt hd,
    eval_zero, hnd, eval_natCast, sub_zero, sub_eq_zero] at hz
  have hfac : (0 : ℝ) < s.card.factorial := by exact_mod_cast Nat.factorial_pos s.card
  have hc : |c| ≤ B / (s.card.factorial : ℝ) := by
    apply (le_div_iff₀ hfac).2
    have h := hB z
    rwa [hz, abs_mul, abs_of_pos hfac] at h
  have hxval : f x - p.eval x = c * q.eval x := (div_mul_cancel₀ _ hq0).symm
  change |f x-p.eval x| ≤ _
  rw [hxval, abs_mul, hq, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- Real Lagrange weights used for both coordinates of the complex samples. -/
def weight (s : Finset ℝ) (y x : ℝ) : ℝ := (Lagrange.basis s id y).eval x

theorem weight_eq_product (s : Finset ℝ) (y x : ℝ) :
    weight s y x = ∏ z ∈ s.erase y, (x-z)/(y-z) := by
  classical
  simp [weight, Lagrange.basis, Lagrange.basisDivisor, eval_prod, div_eq_mul_inv, mul_comm]

def interpolatePhase (s : Finset ℝ) (a x : ℝ) : ℂ :=
  ∑ y ∈ s, (weight s y x : ℂ) * ChebyshevCertificates.Phase.phase (a*y)

private theorem cos_deriv_bound (n : ℕ) (a y : ℝ) :
    |iteratedDeriv n (fun u : ℝ => Real.cos (a*u)) y| ≤ |a|^n := by
  rw [iteratedDeriv_comp_const_mul Real.contDiff_cos a, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_iteratedDeriv_cos_le_one n _)

private theorem sin_deriv_bound (n : ℕ) (a y : ℝ) :
    |iteratedDeriv n (fun u : ℝ => Real.sin (a*u)) y| ≤ |a|^n := by
  rw [iteratedDeriv_comp_const_mul Real.contDiff_sin a, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_iteratedDeriv_sin_le_one n _)

theorem phase_interpolation_error (s : Finset ℝ) (a x : ℝ) :
    ‖ChebyshevCertificates.Phase.phase (a*x) - interpolatePhase s a x‖ ≤
      2 * (|a|^s.card / (s.card.factorial : ℝ)) * ∏ y ∈ s, |x-y| := by
  have hre (y : ℝ) : (ChebyshevCertificates.Phase.phase y).re = Real.cos y := by
    simpa [ChebyshevCertificates.Phase.phase, mul_comm] using Complex.exp_ofReal_mul_I_re y
  have him (y : ℝ) : (ChebyshevCertificates.Phase.phase y).im = Real.sin y := by
    simpa [ChebyshevCertificates.Phase.phase, mul_comm] using Complex.exp_ofReal_mul_I_im y
  have hRe : (interpolatePhase s a x).re =
      (Lagrange.interpolate s id (fun y => Real.cos (a*y))).eval x := by
    simp [interpolatePhase, Complex.re_sum, Complex.mul_re, hre, Lagrange.interpolate_apply,
      eval_finsetSum, weight, mul_comm]
  have hIm : (interpolatePhase s a x).im =
      (Lagrange.interpolate s id (fun y => Real.sin (a*y))).eval x := by
    simp [interpolatePhase, Complex.im_sum, Complex.mul_im, him, Lagrange.interpolate_apply,
      eval_finsetSum, weight, mul_comm]
  have h1 := real_interpolation_error s (by fun_prop :
    ContDiff ℝ s.card (fun y : ℝ => Real.cos (a*y))) (cos_deriv_bound _ a) x
  have h2 := real_interpolation_error s (by fun_prop :
    ContDiff ℝ s.card (fun y : ℝ => Real.sin (a*y))) (sin_deriv_bound _ a) x
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, hre, him, hRe, hIm]
  linarith only [h1, h2]

variable (m : ℕ)

def centeredNodes : Finset ℝ :=
  ((range m).image (fun j : ℕ => -(j : ℝ))) ∪ ((range m).image (fun j : ℕ => (j : ℝ)+1))

private theorem negCast_injective : Function.Injective (fun j : ℕ => -(j : ℝ)) := by
  intro i j h
  exact_mod_cast neg_injective h

private theorem succCast_injective : Function.Injective (fun j : ℕ => (j : ℝ)+1) := by
  intro i j h
  exact_mod_cast add_right_cancel h

private theorem halves_disjoint :
    Disjoint ((range m).image (fun j : ℕ => -(j : ℝ)))
      ((range m).image (fun j : ℕ => (j : ℝ)+1)) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro z h1 h2
  obtain ⟨i, _, rfl⟩ := mem_image.mp h1
  obtain ⟨j, _, h⟩ := mem_image.mp h2
  linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]

@[simp] theorem centeredNodes_card : (centeredNodes m).card = 2*m := by
  classical
  rw [centeredNodes, card_union_of_disjoint (halves_disjoint m),
    card_image_of_injective _ negCast_injective, card_image_of_injective _ succCast_injective,
    card_range, two_mul]

private theorem prod_succ_cast (n : ℕ) : ∏ j ∈ range n, ((j : ℝ)+1) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

theorem centeredNodes_product_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (∏ z ∈ centeredNodes m, |r - z|) ≤ (m.factorial : ℝ)^2 := by
  classical
  have hn (j : ℕ) : |r - -(j : ℝ)| ≤ (j : ℝ)+1 := by
    rw [abs_of_nonneg (by linarith [hr.1, Nat.cast_nonneg (α := ℝ) j])]
    linarith [hr.2]
  have hp (j : ℕ) : |r - ((j : ℝ)+1)| ≤ (j : ℝ)+1 := by
    rw [abs_of_nonpos (by linarith [hr.2, Nat.cast_nonneg (α := ℝ) j])]
    linarith [hr.1]
  rw [centeredNodes, prod_union (halves_disjoint m), prod_image negCast_injective.injOn,
    prod_image succCast_injective.injOn, pow_two, ← prod_succ_cast]
  exact mul_le_mul (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hn _))
    (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hp _)) (by positivity) (by positivity)

theorem centered_phase_error (a : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖ChebyshevCertificates.Phase.phase (a*r) - interpolatePhase (centeredNodes m) a r‖ ≤
      2 * (|a|^(2*m) / ((2*m).factorial : ℝ)) * (m.factorial : ℝ)^2 := by
  have he := phase_interpolation_error (centeredNodes m) a r
  rw [centeredNodes_card] at he
  exact he.trans (mul_le_mul_of_nonneg_left (centeredNodes_product_le m hr) (by positivity))

/-- Frequency spreading for the centered quarter-period of a rectangular DFT. -/
theorem frequency_phase_error {a r : ℝ} (ha : |a| ≤ 0.786) (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖ChebyshevCertificates.Phase.phase (a*r) - interpolatePhase (centeredNodes 16) a r‖ ≤ 1.5e-12 := by
  refine (centered_phase_error 16 a hr).trans ?_
  calc
    _ ≤ 2 * ((0.786 : ℝ)^(2*16) / ((2*16 : ℕ).factorial : ℝ)) * ((16 : ℕ).factorial : ℝ)^2 := by
      gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

/-- Sampling step 1/16 for logarithmic frequencies of absolute value at most 7. -/
theorem time_phase_error {a r : ℝ} (ha : |a| ≤ 7/16) (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖ChebyshevCertificates.Phase.phase (a*r) - interpolatePhase (centeredNodes 9) a r‖ ≤ 1.42e-11 := by
  refine (centered_phase_error 9 a hr).trans ?_
  calc
    _ ≤ 2 * ((7/16 : ℝ)^(2*9) / ((2*9 : ℕ).factorial : ℝ)) * ((9 : ℕ).factorial : ℝ)^2 := by
      gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

end
end ChebyshevCertificates.Interpolation

#print axioms ChebyshevCertificates.Interpolation.phase_interpolation_error
#print axioms ChebyshevCertificates.Interpolation.frequency_phase_error
#print axioms ChebyshevCertificates.Interpolation.time_phase_error

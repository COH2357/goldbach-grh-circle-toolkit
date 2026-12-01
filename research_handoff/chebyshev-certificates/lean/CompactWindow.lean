import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Complex MeasureTheory
open scoped Interval

namespace ChebyshevCertificates.CompactWindow

noncomputable def window (s p : ℝ) (z : ℂ) : ℂ :=
  ((p / (1 - s^p) : ℝ) : ℂ) * ((1 - (s : ℂ)^(z+p)) / (z+p))

/-- The normalized compact window is a contraction to the right of the imaginary axis. -/
theorem norm_window_le_one {s p : ℝ} {z : ℂ}
    (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (hz : 0 ≤ z.re) :
    ‖window s p z‖ ≤ 1 := by
  let c : ℂ := z+p
  have hc0 : 0 < c.re := by
    change 0 < z.re + p
    linarith
  have hc : c ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hc0
    exact (lt_irrefl _) hc0
  have hlog : Real.log s ≤ 0 := Real.log_nonpos hs.le hs1.le
  have hcExp : Complex.exp (c * (Real.log s : ℂ)) = (s : ℂ)^c := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'),
      ← Complex.ofReal_log hs.le]
    congr 1
    ring
  have hpair : (∫ t in Real.log s..(0 : ℝ), Complex.exp (c * (t : ℂ))) =
      (1-(s : ℂ)^c)/c := by
    rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, hcExp]
  have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
  have hexp : Continuous (fun t : ℝ => Real.exp (p*t)) := by fun_prop
  have hmono :
      (∫ t in Real.log s..(0 : ℝ), ‖Complex.exp (c * (t : ℂ))‖) ≤
      ∫ t in Real.log s..(0 : ℝ), Real.exp (p*t) := by
    apply intervalIntegral.integral_mono_on hlog
      (hcont.norm.intervalIntegrable _ _) (hexp.intervalIntegrable _ _)
    intro t ht
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have ht0 : t ≤ 0 := ht.2
    simp only [c, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    nlinarith only [mul_nonneg hz (neg_nonneg.mpr ht0)]
  have hDeriv (t : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (p*y)/p) (Real.exp (p*t)) t := by
    have hmul : HasDerivAt (fun y : ℝ => p*y) p t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul p
    have h := ((Real.hasDerivAt_exp (p*t)).comp t hmul).div_const p
    change HasDerivAt _ (Real.exp (p*t) * p / p) t at h
    rwa [mul_div_cancel_right₀ _ hp.ne'] at h
  have hIntegral : (∫ t in Real.log s..(0 : ℝ), Real.exp (p*t)) = (1-s^p)/p := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)
      (hexp.intervalIntegrable _ _), mul_zero, Real.exp_zero,
      Real.rpow_def_of_pos hs, mul_comm p (Real.log s)]
    ring
  have habs : ‖(1-(s : ℂ)^c)/c‖ ≤ (1-s^p)/p := by
    rw [← hpair]
    exact (intervalIntegral.norm_integral_le_integral_norm hlog).trans (hmono.trans_eq hIntegral)
  have hsP : 0 < 1-s^p := sub_pos.mpr (Real.rpow_lt_one hs.le hs1 hp)
  have hfactor : 0 ≤ p/(1-s^p) := div_nonneg hp.le hsP.le
  unfold window
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfactor]
  change (p/(1-s^p))* ‖(1-(s : ℂ)^c)/c‖ ≤ 1
  calc
    _ ≤ (p/(1-s^p))*((1-s^p)/p) := mul_le_mul_of_nonneg_left habs hfactor
    _ = _ := by field_simp [hp.ne',hsP.ne']

end ChebyshevCertificates.CompactWindow

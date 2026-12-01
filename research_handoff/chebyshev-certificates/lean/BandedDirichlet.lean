import BandInterpolation
import Mathlib.Analysis.Real.Pi.Bounds

namespace ChebyshevCertificates.Dirichlet

open Finset ChebyshevCertificates.Phase ChebyshevCertificates.Interpolation
open scoped BigOperators

noncomputable section

/-- The Dirichlet sum whose real part is the fixed-width Riemann–Siegel main term. -/
def coeff (t : ℝ) (j : ℕ) : ℂ :=
  phase (-(t*Real.log j)) / (Real.sqrt j : ℂ)

def dirichletSum (ν : ℕ) (t : ℝ) : ℂ := ∑ j ∈ Icc 1 ν, coeff t j

theorem coeff_norm_le (t : ℝ) {j : ℕ} (hj : 1 ≤ j) : ‖coeff t j‖ ≤ 1 := by
  have h : 1 ≤ Real.sqrt j := Real.one_le_sqrt.mpr (by exact_mod_cast hj)
  unfold coeff
  rw [norm_div, norm_phase, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_one (by linarith)).mpr h

theorem log_bound {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ 425) :
    0 ≤ Real.log j ∧ Real.log j ≤ 7 := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h2 : (j : ℝ) ≤ (2 : ℝ)^9 :=
    (by exact_mod_cast hJ : (j:ℝ) ≤ 425).trans (by norm_num)
  have h := Real.log_le_log (zero_lt_one.trans_le h1) h2
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  exact ⟨Real.log_nonneg h1, by linarith only [h, Real.log_two_lt_d9]⟩

private theorem shift_form (ν : ℕ) (t d : ℝ) :
    dirichletSum ν (t + d) = ∑ j ∈ Icc 1 ν, coeff t j * phase (-(d*Real.log j)) := by
  unfold dirichletSum
  apply sum_congr rfl
  intro j _
  unfold coeff
  rw [show -((t+d)*Real.log j) = -(t*Real.log j) + -(d*Real.log j) by ring, phase_add]
  ring

private theorem sum_term_bound {ν : ℕ} (hν : ν ≤ 425) (t : ℝ) {F G : ℕ → ℂ}
    {E : ℝ} (hE : 0 ≤ E) (h : ∀ j ∈ Icc 1 ν, ‖F j - G j‖ ≤ E) :
    ‖(∑ j ∈ Icc 1 ν, coeff t j * F j) - (∑ j ∈ Icc 1 ν, coeff t j * G j)‖ ≤ 425*E := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Icc 1 ν, E := by
      apply sum_le_sum
      intro j hj
      rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_norm_le t (mem_Icc.mp hj).1)).trans
        (h j hj)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hn : (Icc 1 ν).card ≤ 425 := by rw [Nat.card_Icc]; omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hE

def timeInterpolant (t r : ℝ) (mesh : ℝ → ℂ) : ℂ :=
  ∑ z ∈ centeredNodes 9, (weight (centeredNodes 9) z r : ℂ) * mesh (t + z/16)

theorem time_interpolant_error {ν : ℕ} (hν : ν ≤ 425) (t : ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ‖dirichletSum ν (t + r/16) - timeInterpolant t r (dirichletSum ν)‖ ≤ 6.1e-9 := by
  unfold timeInterpolant
  simp_rw [shift_form, mul_sum]
  rw [sum_comm]
  have aux : (∑ j ∈ Icc 1 ν, ∑ z ∈ centeredNodes 9,
      (weight (centeredNodes 9) z r : ℂ) * (coeff t j * phase (-(z/16*Real.log j)))) =
      ∑ j ∈ Icc 1 ν, coeff t j * interpolatePhase (centeredNodes 9) (-(Real.log j/16)) r := by
    apply sum_congr rfl
    intro j _
    rw [interpolatePhase, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [show -(z/16*Real.log j) = -(Real.log j/16)*z by ring]
    ring
  rw [aux]
  have hb := sum_term_bound hν t (F := fun j => phase (-(r/16*Real.log j)))
    (G := fun j => interpolatePhase (centeredNodes 9) (-(Real.log j/16)) r)
    (E := 1.42e-11) (by norm_num) ?_
  · exact hb.trans (by norm_num)
  · intro j hj
    obtain ⟨h0,h1⟩ := mem_Icc.mp hj
    obtain ⟨hlo,hhi⟩ := log_bound h0 (h1.trans hν)
    have ha : |-(Real.log j/16)| ≤ 7/16 := by
      rw [abs_neg, abs_div, abs_of_nonneg hlo, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 16)]
      exact div_le_div_of_nonneg_right hhi (by norm_num)
    rw [show -(r/16*Real.log j) = -(Real.log j/16)*r by ring]
    exact time_phase_error ha hr

theorem time_interpolation_from_mesh {ν : ℕ} (hν : ν ≤ 425) (t : ℝ) {r E : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {mesh : ℝ → ℂ}
    (hmesh : ∀ z ∈ centeredNodes 9, ‖dirichletSum ν (t+z/16) - mesh (t+z/16)‖ ≤ E) :
    ‖dirichletSum ν (t+r/16) - timeInterpolant t r mesh‖ ≤
      6.1e-9 + (∑ z ∈ centeredNodes 9, |weight (centeredNodes 9) z r|)*E := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (timeInterpolant t r (dirichletSum ν)) _).trans ?_
  apply add_le_add (time_interpolant_error hν t hr)
  unfold timeInterpolant
  rw [← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro z hz
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hmesh z hz) (abs_nonneg _)

def frequencyCoordinate (N : ℕ) (j : ℕ) : ℝ := N * Real.log j / (32*Real.pi)

def frequencyAngle (N : ℕ) (h : ℝ) : ℝ := -(2*Real.pi*h/N)

def frequencyInterpolant (ν N : ℕ) (t h : ℝ) (bin : ℕ → ℤ) : ℂ :=
  ∑ j ∈ Icc 1 ν, coeff t j *
    (∑ z ∈ centeredNodes 16,
      (weight (centeredNodes 16) z (frequencyCoordinate N j - bin j) : ℂ) *
      phase (frequencyAngle N h * ((bin j : ℝ)+z)))

theorem frequency_interpolant_error {ν N : ℕ} (hν : ν ≤ 425) (hN : 0 < N)
    (t : ℝ) {h : ℝ} (hh : |h| ≤ (N:ℝ)/8) (bin : ℕ → ℤ)
    (hbin : ∀ j ∈ Icc 1 ν, frequencyCoordinate N j - bin j ∈ Set.Icc (0 : ℝ) 1) :
    ‖dirichletSum ν (t+h/16) - frequencyInterpolant ν N t h bin‖ ≤ 6.4e-10 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : |frequencyAngle N h| ≤ 0.786 := by
    unfold frequencyAngle
    rw [abs_neg, abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*Real.pi),
      abs_of_pos hN']
    calc
      _ ≤ 2*Real.pi*((N:ℝ)/8)/N := by gcongr
      _ = Real.pi/4 := by field_simp; ring
      _ ≤ _ := by linarith [Real.pi_lt_d4]
  rw [shift_form, frequencyInterpolant]
  have hb := sum_term_bound hν t (F := fun j => phase (-(h/16*Real.log j)))
    (G := fun j => ∑ z ∈ centeredNodes 16,
      (weight (centeredNodes 16) z (frequencyCoordinate N j - bin j) : ℂ) *
      phase (frequencyAngle N h * ((bin j : ℝ)+z))) (E := 1.5e-12)
    (by norm_num) ?_
  · exact hb.trans (by norm_num)
  · intro j hj
    let a := frequencyAngle N h
    let k : ℝ := bin j
    let r := frequencyCoordinate N j - k
    have he : -(h/16*Real.log j) = a*(k+r) := by
      dsimp [a,k,r,frequencyAngle,frequencyCoordinate]
      field_simp [hN'.ne', Real.pi_ne_zero]
      ring
    have hp (z : ℝ) : phase (a*(k+z)) = phase (a*k) * phase (a*z) := by
      rw [mul_add, phase_add]
    have hw : (∑ z ∈ centeredNodes 16, (weight (centeredNodes 16) z r : ℂ) *
        phase (a*(k+z))) = phase (a*k) * interpolatePhase (centeredNodes 16) a r := by
      rw [interpolatePhase, mul_sum]
      apply sum_congr rfl
      intro z _
      rw [hp]
      ring
    change ‖phase (-(h/16*Real.log j)) - (∑ z ∈ centeredNodes 16,
      (weight (centeredNodes 16) z r : ℂ) * phase (a*(k+z)))‖ ≤ 1.5e-12
    rw [he, hp, hw, ← mul_sub, norm_mul, norm_phase, one_mul]
    exact frequency_phase_error ha (hbin j hj)

/-- A rectangular band transform can be read from one linear convolution. The frequency grid
starts at `kmin`, and the output index `p` corresponds to offset `p - half`. -/
theorem truncated_chirp_identity (N half kmin p : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) :
    phase (-(Real.pi*p^2/N) - 2*Real.pi*(p-half)*kmin/N) *
      (∑ i ∈ s, (A i * phase (2*Real.pi*half*i/N - Real.pi*(i:ℝ)^2/N)) *
        phase (Real.pi*(p-i)^2/N)) =
      ∑ i ∈ s, A i * phase (-(2*Real.pi*(p-half)*(kmin+i)/N)) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have h : phase (-(Real.pi*p^2/N) - 2*Real.pi*(p-half)*kmin/N) *
      (phase (2*Real.pi*half*i/N - Real.pi*(i:ℝ)^2/N) * phase (Real.pi*(p-i)^2/N)) =
      phase (-(2*Real.pi*(p-half)*(kmin+i)/N)) := by
    rw [← phase_add, ← phase_add]
    congr 1
    ring
  rw [← h]
  ring

end
end ChebyshevCertificates.Dirichlet

#print axioms ChebyshevCertificates.Dirichlet.time_interpolation_from_mesh
#print axioms ChebyshevCertificates.Dirichlet.frequency_interpolant_error
#print axioms ChebyshevCertificates.Dirichlet.truncated_chirp_identity

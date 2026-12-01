import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace ChebyshevCertificates.ChirpBounds

theorem alternating_horner_error
    (n : ℕ) (exact approximate coeff coeff' : ℕ → ℝ)
    (z z' ec er ez bound : ℝ) (hz' : |z'| ≤ 1) (hzerr : |z'-z| ≤ ez)
    (hE : exact n = 0) (hA : approximate n = 0)
    (hStep : ∀ j<n, exact j = coeff j-z*exact (j+1))
    (hApprox : ∀ j<n, |approximate j-(coeff' j-z'*approximate (j+1))| ≤ er)
    (hCoef : ∀ j<n, |coeff' j-coeff j| ≤ ec)
    (hValue : ∀ j≤n, |exact j| ≤ bound) :
    |approximate 0-exact 0| ≤ (n : ℝ)*(er+ec+bound*ez) := by
  let cost := er+ec+bound*ez
  have h : ∀ k≤n, |approximate (n-k)-exact (n-k)| ≤ (k : ℝ)*cost := by
    intro k
    induction k with
    | zero => intro hk; simp [hA,hE]
    | succ k ih =>
      intro hk
      let j := n-(k+1)
      have hj : j<n := by dsimp [j]; omega
      have htail : j+1=n-k := by dsimp [j]; omega
      have ht := ih (by omega)
      rw [← htail] at ht
      have h₁ : |z'*(approximate (j+1)-exact (j+1))| ≤ (k : ℝ)*cost := by
        rw [abs_mul]
        exact (mul_le_mul hz' ht (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)
      have h₂ : |(z'-z)*exact (j+1)| ≤ ez*bound := by
        rw [abs_mul]
        exact mul_le_mul hzerr (hValue _ (by omega)) (abs_nonneg _) ((abs_nonneg _).trans hzerr)
      have he : approximate j-exact j =
          ((approximate j-(coeff' j-z'*approximate (j+1)))+(coeff' j-coeff j)) -
            z'*(approximate (j+1)-exact (j+1)) - (z'-z)*exact (j+1) := by
        rw [hStep j hj]
        ring
      change |approximate j-exact j| ≤ ((k+1 : ℕ) : ℝ)*cost
      rw [he]
      calc
        _ ≤ (|approximate j-(coeff' j-z'*approximate (j+1))|+|coeff' j-coeff j|) +
            |z'*(approximate (j+1)-exact (j+1))| + |(z'-z)*exact (j+1)| := by
          exact (abs_sub _ _).trans (add_le_add
            ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        _ ≤ (er+ec)+(k : ℝ)*cost+ez*bound := by
          exact add_le_add (add_le_add (add_le_add (hApprox j hj) (hCoef j hj)) h₁) h₂
        _ = ((k+1 : ℕ) : ℝ)*cost := by
          dsimp [cost]
          push_cast
          ring
  have hmain := h n le_rfl
  simpa [cost] using hmain

theorem q40_horner_rounding_budget :
    (13 : ℝ) * (1/2^41+1/2^41+6/2^41) < 5e-11 := by norm_num

end ChebyshevCertificates.ChirpBounds

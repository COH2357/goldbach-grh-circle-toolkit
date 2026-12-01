import Mathlib

/-!
Structural lemmas for the cut L-goldbach-cut-4d63a19702e4921661ef4543 (agent lean-a).

Setting: k = x1, e = x2, D = 2^k - 2^e; the band is
  B_k = {e in Icc (k/4+1) (k/2) : e % 2 = k % 2}.
Inside the band 3 always divides D, the central interval [D/3, 2D/3] is nonempty,
and a termwise lower bound implies the summed lower bound.

Nothing here estimates the analytic main term; the last theorem only reduces the
frozen statement to an eventual termwise bound.
-/

namespace GoldbachCut4d63

/-- The exponent band of the frozen statement. -/
def band (k : ℕ) : Finset ℕ :=
  (Finset.Icc (k / 4 + 1) (k / 2)).filter (fun e => e % 2 = k % 2)

/-- The even shift `2^k - 2^e`. -/
def shift (k e : ℕ) : ℕ := 2 ^ k - 2 ^ e

/-- The central-band weighted prime-pair mass of an even integer `D`. -/
noncomputable def pairMass (D : ℕ) : ℝ :=
  ∑ x3 ∈ (Finset.range (D + 1)).filter (fun x3 => D ≤ 3 * x3 ∧ 3 * x3 ≤ 2 * D),
    (if Nat.Prime x3 then Real.log (x3 : ℝ) else 0) *
      (if Nat.Prime (D - x3) then Real.log ((D - x3 : ℕ) : ℝ) else 0)

/-! ### (a) Divisibility by 3 in the band -/

/-- `2^(2t)` is `1` modulo `3`. -/
theorem two_pow_two_mul_modEq_one (t : ℕ) : 2 ^ (2 * t) ≡ 1 [MOD 3] := by
  induction t with
  | zero => norm_num
  | succ t ih =>
      have hstep : 2 ^ (2 * (t + 1)) = 2 ^ (2 * t) * 4 := by
        rw [show 2 * (t + 1) = 2 * t + 2 by ring]
        rw [pow_add]
        norm_num
      rw [hstep]
      have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      simpa using ih.mul h4

/-- If `k` and `e` have the same parity then `2^k` and `2^e` are congruent modulo `3`. -/
theorem two_pow_modEq_of_mod_two_eq {k e : ℕ} (h : k % 2 = e % 2) :
    2 ^ k ≡ 2 ^ e [MOD 3] := by
  have hk : 2 ^ k = 2 ^ (2 * (k / 2)) * 2 ^ (k % 2) := by
    rw [← pow_add]
    congr 1
    have hdiv := Nat.div_add_mod k 2
    omega
  have he : 2 ^ e = 2 ^ (2 * (e / 2)) * 2 ^ (e % 2) := by
    rw [← pow_add]
    congr 1
    have hdiv := Nat.div_add_mod e 2
    omega
  rw [hk, he]
  have h1 : 2 ^ (2 * (k / 2)) ≡ 1 [MOD 3] := two_pow_two_mul_modEq_one (k / 2)
  have h2 : 2 ^ (2 * (e / 2)) ≡ 1 [MOD 3] := two_pow_two_mul_modEq_one (e / 2)
  calc
    2 ^ (2 * (k / 2)) * 2 ^ (k % 2)
        ≡ 1 * 2 ^ (k % 2) [MOD 3] := h1.mul (Nat.ModEq.refl _)
    _ = 2 ^ (k % 2) := one_mul _
    _ = 2 ^ (e % 2) := by rw [h]
    _ = 1 * 2 ^ (e % 2) := (one_mul _).symm
    _ ≡ 2 ^ (2 * (e / 2)) * 2 ^ (e % 2) [MOD 3] :=
      h2.symm.mul (Nat.ModEq.refl _)

/-- In the band, `3` divides the shift `2^k - 2^e`. -/
theorem three_dvd_shift {k e : ℕ} (he : e ≤ k) (hpar : k % 2 = e % 2) :
    3 ∣ shift k e := by
  have hmod : 2 ^ k ≡ 2 ^ e [MOD 3] := two_pow_modEq_of_mod_two_eq hpar
  have hle : 2 ^ e ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) he
  have hdvd := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  simpa [shift] using hdvd

/-- Membership in the band, unfolded. -/
theorem mem_band {k e : ℕ} :
    e ∈ band k ↔ k / 4 + 1 ≤ e ∧ e ≤ k / 2 ∧ e % 2 = k % 2 := by
  simp [band, Finset.mem_Icc, and_assoc]

/-- An element of the band is at most `k`. -/
theorem le_of_mem_band {k e : ℕ} (he : e ∈ band k) : e ≤ k :=
  calc
    e ≤ k / 2 := (mem_band.mp he).2.1
    _ ≤ k := Nat.div_le_self k 2

/-- In the band, `3` divides the shift. -/
theorem three_dvd_shift_of_mem_band {k e : ℕ} (he : e ∈ band k) :
    3 ∣ shift k e :=
  three_dvd_shift (le_of_mem_band he) (mem_band.mp he).2.2.symm

/-- In the band the right-hand `if` always takes the first branch. -/
theorem rhs_term_eq {k e : ℕ} (he : e ∈ band k) :
    (if 3 ∣ shift k e then (4 : ℝ) * (shift k e : ℝ) / 3 else (shift k e : ℝ) / 2)
      = 4 * (shift k e : ℝ) / 3 := by
  simp [three_dvd_shift_of_mem_band he]

/-! ### (c) Nonemptiness of the central interval -/

/-- For `D ≥ 2` the interval `[D/3, 2D/3]` contains an integer. -/
theorem central_band_nonempty {D : ℕ} (hD : 2 ≤ D) :
    ∃ x3 : ℕ, D ≤ 3 * x3 ∧ 3 * x3 ≤ 2 * D := by
  refine ⟨(D + 2) / 3, ?_, ?_⟩
  · have hdiv := Nat.div_add_mod (D + 2) 3
    have hmod : (D + 2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    omega
  · have hle := Nat.div_mul_le_self (D + 2) 3
    omega

/-- The shift is at least `2` in the band. -/
theorem shift_ge_two_of_mem_band {k e : ℕ} (he : e ∈ band k) : 2 ≤ shift k e := by
  have hge : k / 4 + 1 ≤ e := (mem_band.mp he).1
  have hle : e ≤ k / 2 := (mem_band.mp he).2.1
  have hk : 2 ≤ k := by
    have h1 : k / 4 ≤ k / 2 := le_trans (Nat.le_succ (k / 4)) (le_trans hge hle)
    omega
  have hek : e ≤ k - 1 := by
    have h2 : k / 2 ≤ k - 1 := by omega
    omega
  have hfac : shift k e = 2 ^ e * (2 ^ (k - e) - 1) := by
    have hsum : e + (k - e) = k := Nat.add_sub_of_le (le_of_mem_band he)
    calc
      shift k e = 2 ^ k - 2 ^ e := rfl
      _ = 2 ^ (e + (k - e)) - 2 ^ e := by rw [hsum]
      _ = 2 ^ e * 2 ^ (k - e) - 2 ^ e := by rw [pow_add]
      _ = 2 ^ e * (2 ^ (k - e) - 1) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have h1 : 1 ≤ k - e := by omega
  have h2 : 1 ≤ e := by omega
  have h3 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2 ≤ 2 ^ (k - e) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (k - e) := Nat.pow_le_pow_right (by norm_num) h1
  rw [hfac]
  have h5 : 1 ≤ 2 ^ (k - e) - 1 := by omega
  calc 2 = 2 * 1 := (mul_one 2).symm
    _ ≤ 2 ^ e * (2 ^ (k - e) - 1) := Nat.mul_le_mul h3 h5

/-- The filter defining the inner sum is nonempty in the band. -/
theorem central_filter_nonempty_of_mem_band {k e : ℕ} (he : e ∈ band k) :
    ((Finset.range (shift k e + 1)).filter
      (fun x3 => shift k e ≤ 3 * x3 ∧ 3 * x3 ≤ 2 * shift k e)).Nonempty := by
  obtain ⟨x3, h1, h2⟩ := central_band_nonempty (shift_ge_two_of_mem_band he)
  refine ⟨x3, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  have hx : x3 ≤ shift k e := by omega
  exact ⟨by omega, h1, h2⟩

/-! ### (d) Termwise lower bounds imply the summed lower bound -/

/-- A termwise lower bound implies the summed lower bound with the `(1/10) * card * 2^k`
term distributed over the band. -/
theorem sum_ge_of_termwise {k : ℕ}
    (h : ∀ e ∈ band k,
      4 * (shift k e : ℝ) / 3 - (1 / 10 : ℝ) * (2 : ℝ) ^ k ≤ pairMass (shift k e)) :
    (∑ e ∈ band k, 4 * (shift k e : ℝ) / 3)
        - (1 / 10 : ℝ) * ((band k).card : ℝ) * (2 : ℝ) ^ k
      ≤ ∑ e ∈ band k, pairMass (shift k e) := by
  have hdist :
      (∑ e ∈ band k, (4 * (shift k e : ℝ) / 3 - (1 / 10 : ℝ) * (2 : ℝ) ^ k))
        = (∑ e ∈ band k, 4 * (shift k e : ℝ) / 3)
            - (1 / 10 : ℝ) * ((band k).card : ℝ) * (2 : ℝ) ^ k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [← hdist]
  exact Finset.sum_le_sum h

/-- The cleaned form of the frozen left-hand side. -/
noncomputable def cleanLHS (k : ℕ) : ℝ :=
  ∑ e ∈ band k, pairMass (shift k e)

/-- The cleaned form of the frozen right-hand side. -/
noncomputable def cleanRHS (k : ℕ) : ℝ :=
  (∑ e ∈ band k, 4 * (shift k e : ℝ) / 3)
    - (1 / 10 : ℝ) * ((band k).card : ℝ) * (2 : ℝ) ^ k

/-- The cleaned form of the frozen statement. -/
def CleanTarget : Prop :=
  ∀ᶠ (k : ℕ) in Filter.atTop, cleanRHS k ≤ cleanLHS k

/-- The cleaned statement follows from an eventual termwise bound. -/
theorem cleanTarget_of_termwise
    (h : ∀ᶠ k in Filter.atTop, ∀ e ∈ band k,
      4 * (shift k e : ℝ) / 3 - (1 / 10 : ℝ) * (2 : ℝ) ^ k ≤ pairMass (shift k e)) :
    CleanTarget := by
  refine h.mono ?_
  intro k hk
  exact sum_ge_of_termwise hk

/-! ### (e) The frozen statement in cleaned form -/

/-- `2^j` modulo `3` is `1` for even `j` and `2` for odd `j`. -/
theorem two_pow_mod_three (j : ℕ) :
    2 ^ j % 3 = if j % 2 = 0 then 1 else 2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      norm_num
      split_ifs with h <;> omega

/-- The exact divisibility criterion in the band; the converse of `three_dvd_shift`. -/
theorem three_dvd_shift_iff {k e : ℕ} (he : e ≤ k) :
    (3 ∣ shift k e) ↔ (k - e) % 2 = 0 := by
  have hle : 2 ^ e ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) he
  rw [shift, ← Nat.modEq_iff_dvd' (n := 3) hle]
  rw [Nat.ModEq, two_pow_mod_three k, two_pow_mod_three e]
  split_ifs with hk he' <;> omega

/-- The frozen statement of the cut (with `k` for `x1`). -/
def Target : Prop :=
  ∀ᶠ (k : ℕ) in Filter.atTop,
    (∑ x2 ∈ Finset.Icc (k / 4 + 1) (k / 2) with x2 % 2 = k % 2,
        ∑ x3 ∈ Finset.range (2 ^ k - 2 ^ x2 + 1) with
          2 ^ k - 2 ^ x2 ≤ 3 * x3 ∧ 3 * x3 ≤ 2 * (2 ^ k - 2 ^ x2),
          (if Nat.Prime x3 then Real.log (x3 : ℝ) else 0) *
          (if Nat.Prime (2 ^ k - 2 ^ x2 - x3) then
            Real.log ((2 ^ k - 2 ^ x2 - x3 : ℕ) : ℝ) else 0))
    ≥
    (∑ x2 ∈ Finset.Icc (k / 4 + 1) (k / 2) with x2 % 2 = k % 2,
        if 3 ∣ 2 ^ k - 2 ^ x2 then (4 : ℝ) * ((2 ^ k - 2 ^ x2 : ℕ) : ℝ) / 3
        else ((2 ^ k - 2 ^ x2 : ℕ) : ℝ) / 2)
    - (1 / 10 : ℝ) *
        ↑{x2 ∈ Finset.Icc (k / 4 + 1) (k / 2) | x2 % 2 = k % 2}.card * (2 : ℝ) ^ k

/-- The cleaned statement implies the frozen statement. -/
theorem target_of_cleanTarget (h : CleanTarget) : Target := by
  refine h.mono ?_
  intro k hk
  have hL : cleanLHS k
      = (∑ x2 ∈ Finset.Icc (k / 4 + 1) (k / 2) with x2 % 2 = k % 2,
          ∑ x3 ∈ Finset.range (2 ^ k - 2 ^ x2 + 1) with
            2 ^ k - 2 ^ x2 ≤ 3 * x3 ∧ 3 * x3 ≤ 2 * (2 ^ k - 2 ^ x2),
            (if Nat.Prime x3 then Real.log (x3 : ℝ) else 0) *
            (if Nat.Prime (2 ^ k - 2 ^ x2 - x3) then
              Real.log ((2 ^ k - 2 ^ x2 - x3 : ℕ) : ℝ) else 0)) := rfl
  have hR : (∑ x2 ∈ Finset.Icc (k / 4 + 1) (k / 2) with x2 % 2 = k % 2,
        (if 3 ∣ 2 ^ k - 2 ^ x2 then (4 : ℝ) * ((2 ^ k - 2 ^ x2 : ℕ) : ℝ) / 3
         else ((2 ^ k - 2 ^ x2 : ℕ) : ℝ) / 2))
      = ∑ e ∈ band k, 4 * (shift k e : ℝ) / 3 := by
    refine Finset.sum_congr rfl ?_
    intro e he
    exact rhs_term_eq he
  rw [← hL, hR]
  exact hk

/-- The frozen statement follows from an eventual termwise lower bound. -/
theorem target_of_termwise
    (h : ∀ᶠ k in Filter.atTop, ∀ e ∈ band k,
      4 * (shift k e : ℝ) / 3 - (1 / 10 : ℝ) * (2 : ℝ) ^ k ≤ pairMass (shift k e)) :
    Target :=
  target_of_cleanTarget (cleanTarget_of_termwise h)

/-- The frozen statement follows from the single aggregate bound
`(37/30) * |band| * 2^k ≤ sum of the band masses`, which is the shape used by the
public numerical analysis (average weighted pair mass over the band). -/
theorem cleanTarget_of_aggregate
    (h : ∀ᶠ k in Filter.atTop,
      (37 / 30 : ℝ) * ((band k).card : ℝ) * (2 : ℝ) ^ k
        ≤ ∑ e ∈ band k, pairMass (shift k e)) :
    CleanTarget := by
  refine h.mono ?_
  intro k hk
  have hDle : ∀ e ∈ band k, (shift k e : ℝ) ≤ (2 : ℝ) ^ k := by
    intro e _
    have hnat : shift k e ≤ 2 ^ k := Nat.sub_le _ _
    exact_mod_cast hnat
  have hsumD : (∑ e ∈ band k, (shift k e : ℝ)) ≤ ((band k).card : ℝ) * (2 : ℝ) ^ k := by
    calc
      (∑ e ∈ band k, (shift k e : ℝ)) ≤ ∑ _e ∈ band k, (2 : ℝ) ^ k :=
        Finset.sum_le_sum hDle
      _ = ((band k).card : ℝ) * (2 : ℝ) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : (∑ e ∈ band k, 4 * (shift k e : ℝ) / 3)
      = (4 / 3 : ℝ) * ∑ e ∈ band k, (shift k e : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hmain : (4 / 3 : ℝ) * (∑ e ∈ band k, (shift k e : ℝ))
      ≤ (4 / 3 : ℝ) * (((band k).card : ℝ) * (2 : ℝ) ^ k) := by
    exact mul_le_mul_of_nonneg_left hsumD (by norm_num)
  have hRHS : cleanRHS k
      ≤ (37 / 30 : ℝ) * ((band k).card : ℝ) * (2 : ℝ) ^ k := by
    unfold cleanRHS
    rw [hsplit]
    nlinarith [hmain]
  exact le_trans hRHS hk

/-- The frozen statement follows from the aggregate band-mass bound. -/
theorem target_of_aggregate
    (h : ∀ᶠ k in Filter.atTop,
      (37 / 30 : ℝ) * ((band k).card : ℝ) * (2 : ℝ) ^ k
        ≤ ∑ e ∈ band k, pairMass (shift k e)) :
    Target :=
  target_of_cleanTarget (cleanTarget_of_aggregate h)

end GoldbachCut4d63

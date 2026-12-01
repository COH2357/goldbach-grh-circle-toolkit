import TwistedPrimeSumGRH.MajorArcGRH

/-!
# Major arcs in the desk form

Built on `MajorArcGRH`. Desk statements integrate over `[0, 1]` against the indicator of
`{t | ∃ q a, 1 ≤ q ≤ Q, a ≤ q, (a, q) = 1, |t - a/q| ≤ Q/(q n)}` (here `deskArcs n Q`), and their
sums often run over `k ≤ n` or `k < n + 3`, so the arc radius denominator `M` and the length
bound `N` differ. This file allows `M ≤ N ≤ 2M`.

* `integral_deskArcs` : for continuous `1`-periodic `f` and `2Q² < M`,
  `∫₀¹ 1_{deskArcs M Q} f = ∑_{q ≤ Q} ∑_{a < q, (a,q)=1} ∫_{a/q - Q/(qM)}^{a/q + Q/(qM)} f`
  (arcs are disjoint by `deskArcs_disjoint`; the arcs at `0` and `1` fold by periodicity).
* `integral_deskArcs_compl` : the complement (minor-arc) form.
* `major_arc_integral_gen`, `major_arc_integral_prime_gen` : `major_arc_integral` with radius
  `Q/(qM)`, constant `72 Km` (resp. `72 (Km + 1)`).
* `major_arc_binary_desk`, `major_arc_binary_prime_desk` : under GRH, for `2Q² < M`,
  `‖∫₀¹ 1_{deskArcs M Q} S₁ S₂ e(-m·) - ρ(m) ∑_{q ≤ Q} (μ(q)/φ(q))² c_q(m)‖ ≤
    72 Km Q² √Q √N log² N (log N + 1) + ∑_{q ≤ Q} ‖(μ/φ)² c_q(m)‖ · qM/(2Q)`.
-/

open Complex Finset MeasureTheory TwistedGRH TwistedGRHResidue

namespace MajorArcGRH

/-! ### Arcs whose radius denominator `M` differs from the length bound `N` -/

/-- On the arc `|η| ≤ Q/(qM)` with `N ≤ 2M`: `(√q + 2)(√N + √|η| N) ≤ 9 √Q √N`. -/
lemma factor_bound_gen {q Q N M : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (hN : 0 < N) (hM : 0 < M)
    (hNM : N ≤ 2 * M) {η : ℝ} (hη : |η| ≤ rad M Q q) :
    (Real.sqrt q + 2) * (Real.sqrt N + Real.sqrt |η| * N) ≤ 9 * Real.sqrt Q * Real.sqrt N := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQq : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hNM' : (N : ℝ) ≤ 2 * M := by exact_mod_cast hNM
  have hu1 : 1 ≤ Real.sqrt q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hq1
  have huv : Real.sqrt q ≤ Real.sqrt Q := Real.sqrt_le_sqrt hQq
  have hv1 : 1 ≤ Real.sqrt Q := hu1.trans huv
  have hw : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hu0 : Real.sqrt q ≠ 0 := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := by positivity
  have hsq : Real.sqrt |η| * N ≤ 2 * Real.sqrt Q * Real.sqrt N / Real.sqrt q := by
    have hA : 0 ≤ Real.sqrt |η| * N := by positivity
    have hB : 0 ≤ 2 * Real.sqrt Q * Real.sqrt N / Real.sqrt q := by positivity
    have hAB : (Real.sqrt |η| * N) ^ 2 ≤ (2 * Real.sqrt Q * Real.sqrt N / Real.sqrt q) ^ 2 := by
      have e1 : (Real.sqrt |η| * N) ^ 2 = |η| * (N : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg η)]
      have e2 : (2 * Real.sqrt Q * Real.sqrt N / Real.sqrt q) ^ 2 = 4 * Q * N / q := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hQ0, Real.sq_sqrt hN0.le,
          Real.sq_sqrt (by linarith)]
        ring
      rw [e1, e2]
      have hη' : |η| ≤ (Q : ℝ) / (q * M) := hη
      calc |η| * (N : ℝ) ^ 2 ≤ (Q : ℝ) / (q * M) * (N : ℝ) ^ 2 := by gcongr
        _ ≤ (4 * Q * N / q : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have h4 : (N : ℝ) ^ 2 ≤ 4 * M * N := by nlinarith
            calc (Q : ℝ) * N ^ 2 * q ≤ Q * (4 * M * N) * q := by gcongr
              _ = 4 * Q * N * (q * M) := by ring
    calc Real.sqrt |η| * N = Real.sqrt ((Real.sqrt |η| * N) ^ 2) := (Real.sqrt_sq hA).symm
      _ ≤ Real.sqrt ((2 * Real.sqrt Q * Real.sqrt N / Real.sqrt q) ^ 2) := Real.sqrt_le_sqrt hAB
      _ = 2 * Real.sqrt Q * Real.sqrt N / Real.sqrt q := Real.sqrt_sq hB
  have h2 : Real.sqrt Q / Real.sqrt q ≤ Real.sqrt Q := div_le_self (Real.sqrt_nonneg _) hu1
  calc (Real.sqrt q + 2) * (Real.sqrt N + Real.sqrt |η| * N)
      ≤ (Real.sqrt q + 2) * (Real.sqrt N + 2 * Real.sqrt Q * Real.sqrt N / Real.sqrt q) := by
        gcongr
    _ = Real.sqrt N * (Real.sqrt q + 2 + 2 * Real.sqrt Q + 4 * (Real.sqrt Q / Real.sqrt q)) := by
        field_simp; ring
    _ ≤ Real.sqrt N * (9 * Real.sqrt Q) := by gcongr; linarith
    _ = 9 * Real.sqrt Q * Real.sqrt N := by ring

/-- `arc_point` with arc radius `Q/(qM)` and segment lengths up to `N`, `M ≤ N ≤ 2M`. -/
theorem arc_point_gen (hGRH : GRHH) {N M Q : ℕ} (hN : 16 ≤ N) (hQM : Q ≤ M) (hMN : M ≤ N)
    (hNM : N ≤ 2 * M) {L₁ U₁ L₂ U₂ : ℕ} (h₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ N) (h₂ : L₂ ≤ U₂)
    (hU₂ : U₂ ≤ N) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) {a : ℕ} (ha : a.Coprime q) {α : ℝ}
    (hα : |α - a / q| ≤ rad M Q q) :
    ‖SP L₁ U₁ α * SP L₂ U₂ α - mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))‖ ≤
      18 * Km * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) := by
  set η := α - (a : ℝ) / q with hηdef
  have hN0 : 0 < N := by omega
  have hM0 : 0 < M := by omega
  have hqN : q ≤ N := (hqQ.trans hQM).trans hMN
  have hη1 : |η| ≤ 1 := hα.trans (rad_le_one hq hQM)
  have hαe : α = (a : ℝ) / q + η := by rw [hηdef]; ring
  have hL := two_le_log hN
  have hKm := one_le_Km
  have hfac := factor_bound_gen hq hqQ hN0 hM0 hNM hα
  have hE : ∀ {L U : ℕ}, L ≤ U → U ≤ N → ‖SP L U α - mq q * TI L U η‖ ≤
      18 * Km * Real.sqrt Q * Real.sqrt N * Real.log N ^ 2 := by
    intro L U hLU hUN
    rw [hαe]
    refine (model_Ico hGRH hN hη1 hq hqN ha hLU hUN).trans ?_
    have : 0 ≤ Real.log N ^ 2 := sq_nonneg _
    calc 2 * Km * (Real.sqrt q + 2) * (Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N))
        = 2 * Km * Real.log N ^ 2 * ((Real.sqrt q + 2) * (Real.sqrt N + Real.sqrt |η| * N)) := by
          ring
      _ ≤ 2 * Km * Real.log N ^ 2 * (9 * Real.sqrt Q * Real.sqrt N) := by
          gcongr
      _ = 18 * Km * Real.sqrt Q * Real.sqrt N * Real.log N ^ 2 := by ring
  have hE1 := hE h₁ hU₁
  have hE2 := hE h₂ hU₂
  have hS2 := norm_SP_le (L := L₂) hU₂ α
  have hT1 := norm_TI_le (L := L₁) hU₁ η
  have hm := norm_mq_le (show 0 < q by omega)
  have hdec : SP L₁ U₁ α * SP L₂ U₂ α - mq q ^ 2 * (TI L₁ U₁ η * TI L₂ U₂ η) =
      (SP L₁ U₁ α - mq q * TI L₁ U₁ η) * SP L₂ U₂ α +
        (mq q * TI L₁ U₁ η) * (SP L₂ U₂ α - mq q * TI L₂ U₂ η) := by ring
  rw [hdec]
  set E := 18 * Km * Real.sqrt Q * Real.sqrt N * Real.log N ^ 2 with hEdef
  have hE0 : 0 ≤ E := by
    rw [hEdef]; have := Real.sqrt_nonneg Q; have := Real.sqrt_nonneg N; positivity
  have hmT : ‖mq q * TI L₁ U₁ η‖ ≤ N := by
    rw [norm_mul]; calc ‖mq q‖ * ‖TI L₁ U₁ η‖ ≤ 1 * N := by gcongr
      _ = N := one_mul _
  calc _ ≤ ‖(SP L₁ U₁ α - mq q * TI L₁ U₁ η) * SP L₂ U₂ α‖ +
        ‖(mq q * TI L₁ U₁ η) * (SP L₂ U₂ α - mq q * TI L₂ U₂ η)‖ := norm_add_le _ _
    _ ≤ E * (N * Real.log N) + N * E := by
        rw [norm_mul, norm_mul]; gcongr
    _ = 18 * Km * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) := by
        rw [hEdef]; ring

/-- Prime-only version of `arc_point_gen`. -/
theorem arc_point_prime_gen (hGRH : GRHH) {N M Q : ℕ} (hN : 16 ≤ N) (hQM : Q ≤ M) (hMN : M ≤ N)
    (hNM : N ≤ 2 * M) {L₁ U₁ L₂ U₂ : ℕ} (h₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ N) (h₂ : L₂ ≤ U₂)
    (hU₂ : U₂ ≤ N) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) {a : ℕ} (ha : a.Coprime q) {α : ℝ}
    (hα : |α - a / q| ≤ rad M Q q) :
    ‖SPp L₁ U₁ α * SPp L₂ U₂ α - mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))‖ ≤
      18 * (Km + 1) * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) := by
  have hA := arc_point_gen hGRH hN hQM hMN hNM h₁ hU₁ h₂ hU₂ hq hqQ ha hα
  have hL := two_le_log hN
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hsN := four_le_sqrt hN
  have hsQ : 1 ≤ Real.sqrt Q := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast (hq.trans hqQ)
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt this
  have hd1 := norm_SP_sub_SPp (L := L₁) hU₁ α
  have hd2 := norm_SP_sub_SPp (L := L₂) hU₂ α
  have hS1 := norm_SP_le (L := L₁) hU₁ α
  have hS2 := norm_SP_le (L := L₂) hU₂ α
  set D := 2 * Real.sqrt N * Real.log N with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hDle : D ≤ N * Real.log N := by
    rw [hD]; have := Real.sq_sqrt (show (0 : ℝ) ≤ N by linarith); nlinarith
  have hP1 : ‖SPp L₁ U₁ α‖ ≤ 2 * (N * Real.log N) := by
    have : ‖SPp L₁ U₁ α‖ ≤ ‖SP L₁ U₁ α‖ + ‖SP L₁ U₁ α - SPp L₁ U₁ α‖ := by
      have := norm_sub_le (SP L₁ U₁ α) (SP L₁ U₁ α - SPp L₁ U₁ α)
      rwa [sub_sub_cancel] at this
    linarith
  have hdiff : ‖SP L₁ U₁ α * SP L₂ U₂ α - SPp L₁ U₁ α * SPp L₂ U₂ α‖ ≤
      6 * (N * Real.sqrt N * Real.log N ^ 2) := by
    have e : SP L₁ U₁ α * SP L₂ U₂ α - SPp L₁ U₁ α * SPp L₂ U₂ α =
        (SP L₁ U₁ α - SPp L₁ U₁ α) * SP L₂ U₂ α + SPp L₁ U₁ α * (SP L₂ U₂ α - SPp L₂ U₂ α) := by
      ring
    rw [e]
    calc _ ≤ ‖(SP L₁ U₁ α - SPp L₁ U₁ α) * SP L₂ U₂ α‖ +
          ‖SPp L₁ U₁ α * (SP L₂ U₂ α - SPp L₂ U₂ α)‖ := norm_add_le _ _
      _ ≤ D * (N * Real.log N) + 2 * (N * Real.log N) * D := by
          rw [norm_mul, norm_mul]; gcongr
      _ = 6 * (N * Real.sqrt N * Real.log N ^ 2) := by rw [hD]; ring
  have hsplit : SPp L₁ U₁ α * SPp L₂ U₂ α -
      mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q)) =
      (SP L₁ U₁ α * SP L₂ U₂ α - mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) -
        (SP L₁ U₁ α * SP L₂ U₂ α - SPp L₁ U₁ α * SPp L₂ U₂ α) := by ring
  rw [hsplit]
  have hextra : 6 * (N * Real.sqrt N * Real.log N ^ 2) ≤
      18 * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) := by
    have h0 : 0 ≤ N * Real.sqrt N * Real.log N ^ 2 := by positivity
    have : N * Real.sqrt N * Real.log N ^ 2 ≤
        Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) := by
      have e2 : Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) =
          (Real.sqrt Q * (Real.log N + 1)) * (N * Real.sqrt N * Real.log N ^ 2) := by ring
      rw [e2]
      have : 1 ≤ Real.sqrt Q * (Real.log N + 1) := by nlinarith
      nlinarith
    linarith
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 18 * Km * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1))) +
        6 * (N * Real.sqrt N * Real.log N ^ 2) := add_le_add hA hdiff
    _ ≤ _ := by nlinarith

lemma two_div_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ≤ 2 * M) (x : ℝ) (hx : 0 ≤ x) :
    2 * x / M ≤ 4 * x / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hNM' : (N : ℝ) ≤ 2 * M := by exact_mod_cast hNM
  rw [div_le_div_iff₀ hM0 hN0]; nlinarith

/-- **Major-arc integral, radius `Q/(qM)`, segments up to `N`** (`M ≤ N ≤ 2M`). -/
theorem major_arc_integral_gen (hGRH : GRHH) {N M Q : ℕ} (hN : 16 ≤ N) (hQM : Q ≤ M)
    (hMN : M ≤ N) (hNM : N ≤ 2 * M)
    {L₁ U₁ L₂ U₂ : ℕ} (h₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ N) (h₂ : L₂ ≤ U₂) (hU₂ : U₂ ≤ N)
    (Φ : ℝ → ℂ) {B : ℝ} (hB : ∀ α, ‖Φ α‖ ≤ B) :
    ‖∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad M Q q)..((a : ℝ) / q + rad M Q q),
          (SP L₁ U₁ α * SP L₂ U₂ α -
            mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) * Φ α‖ ≤
      72 * Km * B * ((Q : ℝ) ^ 2 * Real.sqrt Q) * Real.sqrt N *
        (Real.log N ^ 2 * (Real.log N + 1)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hN0 : 0 < N := by omega
  have hM0 : 0 < M := by omega
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hKm := one_le_Km
  have hL := two_le_log hN
  set C := 18 * Km * Real.sqrt Q * Real.sqrt N * (Real.log N ^ 2 * (N * (Real.log N + 1)))
    with hC
  have hC0 : 0 ≤ C := by
    rw [hC]; have := Real.sqrt_nonneg Q; have := Real.sqrt_nonneg N
    have : 0 ≤ Km := by linarith
    positivity
  refine (arc_sum_bound hM0 (fun q a α => (SP L₁ U₁ α * SP L₂ U₂ α -
      mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) * Φ α)
    (C := C * B) (by positivity) fun q hq a ha α hα => ?_).trans ?_
  · obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    rw [norm_mul]
    exact mul_le_mul (arc_point_gen hGRH hN hQM hMN hNM h₁ hU₁ h₂ hU₂ hq1 hqQ
      (mem_filter.mp ha).2 hα) (hB α) (norm_nonneg _) hC0
  · have h2 := two_div_le hN0 hM0 hNM ((Q : ℝ) ^ 2) (by positivity)
    calc C * B * (2 * (Q : ℝ) ^ 2 / M) ≤ C * B * (4 * (Q : ℝ) ^ 2 / N) := by gcongr
      _ = _ := by rw [hC]; field_simp; ring

/-- Prime-only version of `major_arc_integral_gen`. -/
theorem major_arc_integral_prime_gen (hGRH : GRHH) {N M Q : ℕ} (hN : 16 ≤ N) (hQM : Q ≤ M)
    (hMN : M ≤ N) (hNM : N ≤ 2 * M)
    {L₁ U₁ L₂ U₂ : ℕ} (h₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ N) (h₂ : L₂ ≤ U₂) (hU₂ : U₂ ≤ N)
    (Φ : ℝ → ℂ) {B : ℝ} (hB : ∀ α, ‖Φ α‖ ≤ B) :
    ‖∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad M Q q)..((a : ℝ) / q + rad M Q q),
          (SPp L₁ U₁ α * SPp L₂ U₂ α -
            mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) * Φ α‖ ≤
      72 * (Km + 1) * B * ((Q : ℝ) ^ 2 * Real.sqrt Q) * Real.sqrt N *
        (Real.log N ^ 2 * (Real.log N + 1)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hN0 : 0 < N := by omega
  have hM0 : 0 < M := by omega
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hKm := one_le_Km
  have hL := two_le_log hN
  set C := 18 * (Km + 1) * Real.sqrt Q * Real.sqrt N *
    (Real.log N ^ 2 * (N * (Real.log N + 1))) with hC
  have hC0 : 0 ≤ C := by
    rw [hC]; have := Real.sqrt_nonneg Q; have := Real.sqrt_nonneg N
    have : 0 ≤ Km + 1 := by linarith
    positivity
  refine (arc_sum_bound hM0 (fun q a α => (SPp L₁ U₁ α * SPp L₂ U₂ α -
      mq q ^ 2 * (TI L₁ U₁ (α - a / q) * TI L₂ U₂ (α - a / q))) * Φ α)
    (C := C * B) (by positivity) fun q hq a ha α hα => ?_).trans ?_
  · obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    rw [norm_mul]
    exact mul_le_mul (arc_point_prime_gen hGRH hN hQM hMN hNM h₁ hU₁ h₂ hU₂ hq1 hqQ
      (mem_filter.mp ha).2 hα) (hB α) (norm_nonneg _) hC0
  · have h2 := two_div_le hN0 hM0 hNM ((Q : ℝ) ^ 2) (by positivity)
    calc C * B * (2 * (Q : ℝ) ^ 2 / M) ≤ C * B * (4 * (Q : ℝ) ^ 2 / N) := by gcongr
      _ = _ := by rw [hC]; field_simp; ring

end MajorArcGRH

namespace MajorArcGRH

/-! ### The desk's arc set and the bridge to sums of arc integrals -/

/-- The desk's major arcs: `|t - a/q| ≤ Q/(qM)` with `1 ≤ q ≤ Q`, `a ≤ q`, `(a, q) = 1`
(for example `Q = (Nat.log 2 (n + 2))²`, `M = n`). -/
def deskArcs (M Q : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - a / q| ≤ (Q : ℝ) / (q * M)}

lemma mem_Icc_iff_abs {t c r : ℝ} : t ∈ Set.Icc (c - r) (c + r) ↔ |t - c| ≤ r := by
  rw [Set.mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma deskArcs_eq (M Q : ℕ) : deskArcs M Q = ⋃ q ∈ Icc 1 Q,
    ⋃ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      Set.Icc ((a : ℝ) / q - rad M Q q) ((a : ℝ) / q + rad M Q q) := by
  ext t
  simp only [deskArcs, Set.mem_setOf_eq, Set.mem_iUnion, mem_Icc, mem_filter, mem_range,
    mem_Icc_iff_abs, rad, exists_prop]
  constructor
  · rintro ⟨q, a, hq1, hqQ, haq, hc, h⟩; exact ⟨q, ⟨hq1, hqQ⟩, a, ⟨by omega, hc⟩, h⟩
  · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hc⟩, h⟩; exact ⟨q, a, hq1, hqQ, by omega, hc, h⟩

lemma measurableSet_deskArcs (M Q : ℕ) : MeasurableSet (deskArcs M Q) := by
  rw [deskArcs_eq]
  exact Finset.measurableSet_biUnion _ fun q _ =>
    Finset.measurableSet_biUnion _ fun a _ => measurableSet_Icc

/-- Distinct reduced fractions are `1/(q q')` apart. -/
lemma farey_sep {q a q' a' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (ha : a.Coprime q)
    (ha' : a'.Coprime q') (hne : ¬ (q = q' ∧ a = a')) :
    1 / ((q : ℝ) * q') ≤ |(a : ℝ) / q - a' / q'| := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hint : (a : ℤ) * q' - a' * q ≠ 0 := by
    intro h
    apply hne
    have h' : a * q' = a' * q := by
      have : (a : ℤ) * q' = a' * q := by linarith
      exact_mod_cast this
    have h1 : q ∣ q' := Nat.Coprime.dvd_of_dvd_mul_left ha.symm ⟨a', by rw [h']; ring⟩
    have h2 : q' ∣ q := Nat.Coprime.dvd_of_dvd_mul_left ha'.symm ⟨a, by rw [← h']; ring⟩
    have hqq : q = q' := Nat.dvd_antisymm h1 h2
    subst hqq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega) h'⟩
  have hone : (1 : ℝ) ≤ |(((a : ℤ) * q' - a' * q : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hint
  have e : (a : ℝ) / q - a' / q' = (((a : ℤ) * q' - a' * q : ℤ) : ℝ) / (q * q') := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * q')]
  exact div_le_div_of_nonneg_right hone (by positivity)

/-- For `2Q² < M` the desk arcs are pairwise disjoint. -/
lemma deskArcs_disjoint {M Q q a q' a' : ℕ} (hQM : 2 * Q ^ 2 < M) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hq' : 1 ≤ q') (hqQ' : q' ≤ Q) (ha : a.Coprime q) (ha' : a'.Coprime q') {t : ℝ}
    (h1 : |t - a / q| ≤ rad M Q q) (h2 : |t - a' / q'| ≤ rad M Q q') : q = q' ∧ a = a' := by
  by_contra hne
  have hsep := farey_sep hq hq' ha ha' hne
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hQq : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hQq' : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
  have hQM' : 2 * (Q : ℝ) ^ 2 < M := by exact_mod_cast hQM
  have htri : |(a : ℝ) / q - a' / q'| ≤ rad M Q q + rad M Q q' := by
    calc |(a : ℝ) / q - a' / q'| = |(t - a' / q') - (t - a / q)| := by ring_nf
      _ ≤ |t - a' / q'| + |t - a / q| := abs_sub _ _
      _ ≤ rad M Q q' + rad M Q q := add_le_add h2 h1
      _ = rad M Q q + rad M Q q' := add_comm _ _
  have hsum : rad M Q q + rad M Q q' < 1 / ((q : ℝ) * q') := by
    unfold rad
    have hlt : (Q : ℝ) * (q + q') < M := by nlinarith
    rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity)
      (by positivity)]
    have hpos : (0 : ℝ) < q * q' * M := by positivity
    calc ((Q : ℝ) * (q' * M) + q * M * Q) * (q * q') = (q * q' * M) * ((Q : ℝ) * (q + q')) := by
          ring
      _ < (q * q' * M) * M := mul_lt_mul_of_pos_left hlt hpos
      _ = 1 * (q * M * (q' * M)) := by ring
  linarith

/-- Pointwise: the indicator of the desk arcs is the sum of the arc indicators. -/
lemma indicator_deskArcs_eq {M Q : ℕ} (hQM : 2 * Q ^ 2 < M) (f : ℝ → ℂ) (t : ℝ) :
    (deskArcs M Q).indicator f t =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (Set.Icc ((a : ℝ) / q - rad M Q q) ((a : ℝ) / q + rad M Q q)).indicator f t := by
  by_cases ht : t ∈ deskArcs M Q
  · obtain ⟨q0, a0, hq1, hqQ, haq, hc, habs⟩ := ht
    have habs' : |t - a0 / q0| ≤ rad M Q q0 := habs
    rw [Set.indicator_of_mem (show t ∈ deskArcs M Q from ⟨q0, a0, hq1, hqQ, haq, hc, habs⟩),
      Finset.sum_eq_single_of_mem q0 (mem_Icc.mpr ⟨hq1, hqQ⟩),
      Finset.sum_eq_single_of_mem a0 (mem_filter.mpr ⟨mem_range.mpr (by omega), hc⟩),
      Set.indicator_of_mem (mem_Icc_iff_abs.mpr habs')]
    · intro a ha hne
      apply Set.indicator_of_notMem
      intro hmem
      have := deskArcs_disjoint hQM hq1 hqQ hq1 hqQ (mem_filter.mp ha).2 hc
        (mem_Icc_iff_abs.mp hmem) habs'
      exact hne this.2
    · intro q hq hne
      apply sum_eq_zero
      intro a ha
      apply Set.indicator_of_notMem
      intro hmem
      obtain ⟨hq1', hqQ'⟩ := mem_Icc.mp hq
      have := deskArcs_disjoint hQM hq1' hqQ' hq1 hqQ (mem_filter.mp ha).2 hc
        (mem_Icc_iff_abs.mp hmem) habs'
      exact hne this.1
  · rw [Set.indicator_of_notMem ht]
    symm
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro a ha
    apply Set.indicator_of_notMem
    intro hmem
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    obtain ⟨har, hc⟩ := mem_filter.mp ha
    exact ht ⟨q, a, hq1, hqQ, by have := mem_range.mp har; omega, hc,
      mem_Icc_iff_abs.mp hmem⟩

lemma intervalIntegrable_indicator {f : ℝ → ℂ} (hf : Continuous f) {S : Set ℝ}
    (hS : MeasurableSet S) : IntervalIntegrable (S.indicator f) volume 0 1 :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp (hf.intervalIntegrable 0 1)).indicator hS)

lemma intervalIntegrable_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℂ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, g i t) volume 0 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [sum_insert hi]
      exact (hg i (mem_insert_self i s)).add (ih fun j hj => hg j (mem_insert_of_mem hj))

lemma integral_indicator_Icc_inner {f : ℝ → ℂ} {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    (hhi : hi ≤ 1) :
    ∫ t in (0 : ℝ)..1, (Set.Icc lo hi).indicator f t = ∫ t in lo..hi, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_indicator
    measurableSet_Icc, show Set.Ioc (0 : ℝ) 1 ∩ Set.Icc lo hi = Set.Icc lo hi by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]

lemma integral_indicator_Icc_left {f : ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ t in (0 : ℝ)..1, (Set.Icc (0 - r) (0 + r)).indicator f t = ∫ t in (0 : ℝ)..r, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_indicator
    measurableSet_Icc, show Set.Ioc (0 : ℝ) 1 ∩ Set.Icc (0 - r) (0 + r) = Set.Ioc 0 r by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, _, h4⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩,
    ← intervalIntegral.integral_of_le hr]

lemma integral_indicator_Icc_right {f : ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..1, (Set.Icc (1 - r) (1 + r)).indicator f t = ∫ t in (1 - r)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_indicator
    measurableSet_Icc, show Set.Ioc (0 : ℝ) 1 ∩ Set.Icc (1 - r) (1 + r) = Set.Icc (1 - r) 1 by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, by linarith⟩,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

/-- **Bridge to the desk form.** For a continuous `1`-periodic `f` and `2Q² < M`,
`∫₀¹ 1_{deskArcs}(t) f(t) dt` equals the sum over `q ≤ Q`, `a < q` coprime of the arc integrals
`∫_{a/q - Q/(qM)}^{a/q + Q/(qM)} f`; the desk arcs at `0` and `1` fold into the arc around `0`. -/
theorem integral_deskArcs {M Q : ℕ} (hQ : 1 ≤ Q) (hQM : 2 * Q ^ 2 < M) {f : ℝ → ℂ}
    (hf : Continuous f) (hper : Function.Periodic f 1) :
    ∫ t in (0 : ℝ)..1, (deskArcs M Q).indicator f t =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad M Q q)..((a : ℝ) / q + rad M Q q), f α := by
  have hM : 0 < M := by omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hQM' : (Q : ℝ) < M := by
    have : Q < M := by nlinarith
    exact_mod_cast this
  have hii : ∀ q a : ℕ, IntervalIntegrable
      ((Set.Icc ((a : ℝ) / q - rad M Q q) ((a : ℝ) / q + rad M Q q)).indicator f) volume 0 1 :=
    fun q a => intervalIntegrable_indicator hf measurableSet_Icc
  simp_rw [indicator_deskArcs_eq hQM f]
  rw [intervalIntegral.integral_finsetSum fun q _ =>
    intervalIntegrable_sum _ fun a _ => hii q a]
  refine sum_congr rfl fun q hq => ?_
  rw [intervalIntegral.integral_finsetSum fun a _ => hii q a]
  obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hr0 : 0 ≤ rad M Q q := rad_nonneg M Q q
  have hrq : rad M Q q * q < 1 := by
    unfold rad; rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; nlinarith
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · -- q = 1: the arcs at 0 and 1 fold into the arc around 0
    have hq1' : q = 1 := by omega
    subst hq1'
    have hr1 : rad M Q 1 < 1 := by simpa using hrq
    have hf2 : (range (1 + 1)).filter (fun a => a.Coprime 1) = range 2 :=
      Finset.filter_true_of_mem fun a _ => Nat.coprime_one_right a
    have hf1 : (range 1).filter (fun a => a.Coprime 1) = range 1 :=
      Finset.filter_true_of_mem fun a _ => Nat.coprime_one_right a
    rw [hf2, hf1, sum_range_succ, sum_range_one, sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, div_one]
    rw [integral_indicator_Icc_left hr0 hr1.le, integral_indicator_Icc_right hr0 hr1]
    have hshift : ∫ t in (1 - rad M Q 1)..1, f t = ∫ t in (0 - rad M Q 1)..0, f t := by
      have h := intervalIntegral.integral_comp_add_right f (1 : ℝ) (a := 0 - rad M Q 1) (b := 0)
      have hp : ∀ x : ℝ, f (x + 1) = f x := hper
      simp only [hp] at h
      rw [h]; congr 1 <;> ring
    rw [hshift, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), zero_add]
  · -- q ≥ 2: a = 0 and a = q are not coprime to q, the other arcs lie inside (0, 1)
    have hnq : ¬ q.Coprime q := by rw [Nat.coprime_self]; omega
    rw [Finset.range_add_one, filter_insert, if_neg hnq]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨har, hc⟩ := mem_filter.mp ha
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0; rw [Nat.coprime_zero_left] at hc; omega
      · exact h0
    have haq : a + 1 ≤ q := mem_range.mp har
    have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have haqr : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
    have hq0 : (0 : ℝ) < q := by linarith
    apply integral_indicator_Icc_inner
    · rw [sub_pos, lt_div_iff₀ hq0]; nlinarith
    · linarith
    · rw [div_add' _ _ _ hq0.ne', div_le_one hq0]; nlinarith

/-- The complement form used by minor-arc statements. -/
theorem integral_deskArcs_compl {M Q : ℕ} (hQ : 1 ≤ Q) (hQM : 2 * Q ^ 2 < M) {f : ℝ → ℂ}
    (hf : Continuous f) (hper : Function.Periodic f 1) :
    ∫ t in (0 : ℝ)..1, (deskArcs M Q)ᶜ.indicator f t =
      (∫ t in (0 : ℝ)..1, f t) - ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad M Q q)..((a : ℝ) / q + rad M Q q), f α := by
  rw [← integral_deskArcs hQ hQM hf hper, ← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) (intervalIntegrable_indicator hf (measurableSet_deskArcs M Q))]
  congr 1; ext t
  rw [Set.indicator_compl]; rfl

lemma SP_add_one (L U : ℕ) (α : ℝ) : SP L U (α + 1) = SP L U α := by
  unfold SP; refine sum_congr rfl fun n _ => ?_
  rw [show (n : ℝ) * (α + 1) = n * α + ((n : ℤ) : ℝ) by push_cast; ring, ex_add_int]

lemma SPp_add_one (L U : ℕ) (α : ℝ) : SPp L U (α + 1) = SPp L U α := by
  unfold SPp; refine sum_congr rfl fun n _ => ?_
  rw [show (n : ℝ) * (α + 1) = n * α + ((n : ℤ) : ℝ) by push_cast; ring, ex_add_int]

lemma ex_neg_add_one (m : ℤ) (α : ℝ) : ex (-((m : ℝ) * (α + 1))) = ex (-((m : ℝ) * α)) := by
  rw [show -((m : ℝ) * (α + 1)) = -((m : ℝ) * α) + ((-m : ℤ) : ℝ) by push_cast; ring, ex_add_int]

/-- **Binary major arcs in the desk form** (Λ weights). Arcs of radius `Q/(qM)` as in
`deskArcs M Q`, segments inside `[0, N)` with `M ≤ N ≤ 2M`, and `2Q² < M`. -/
theorem major_arc_binary_desk (hGRH : GRHH) {N M Q : ℕ} (hN : 16 ≤ N) (hQ : 1 ≤ Q)
    (hQM : 2 * Q ^ 2 < M) (hMN : M ≤ N) (hNM : N ≤ 2 * M)
    {L₁ U₁ L₂ U₂ : ℕ} (h₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ N) (h₂ : L₂ ≤ U₂) (hU₂ : U₂ ≤ N) (m : ℤ) :
    ‖(∫ t in (0 : ℝ)..1, (deskArcs M Q).indicator
        (fun t => SP L₁ U₁ t * SP L₂ U₂ t * ex (-((m : ℝ) * t))) t) -
      (rho L₁ U₁ L₂ U₂ m : ℂ) * ∑ q ∈ Icc 1 Q, mq q ^ 2 * cq q m‖ ≤
      72 * Km * ((Q : ℝ) ^ 2 * Real.sqrt Q) * Real.sqrt N * (Real.log N ^ 2 * (Real.log N + 1)) +
        ∑ q ∈ Icc 1 Q, ‖mq q ^ 2 * cq q m‖ * ((q : ℝ) * M / (2 * Q)) := by
  have hQM1 : Q ≤ M := by nlinarith
  have h2QM : 2 * Q ≤ M := by nlinarith
  rw [integral_deskArcs (f := fun t => SP L₁ U₁ t * SP L₂ U₂ t * ex (-((m : ℝ) * t))) hQ hQM
    (((continuous_SP _ _).mul (continuous_SP _ _)).mul (continuous_ex_neg m))
    (fun x => by simp only; rw [SP_add_one, SP_add_one, ex_neg_add_one])]
  have hA := major_arc_integral_gen hGRH (Q := Q) hN hQM1 hMN hNM h₁ hU₁ h₂ hU₂
    (fun α => ex (-((m : ℝ) * α))) (B := 1) (fun α => (norm_ex _).le)
  beta_reduce at hA
  rw [mul_one] at hA
  exact binary_of (by omega) hQ h2QM (SP L₁ U₁) (SP L₂ U₂) (continuous_SP _ _)
    (continuous_SP _ _) L₁ U₁ L₂ U₂ m hA

/-- **Binary major arcs in the desk form** (prime-only `θ` weights). -/
theorem major_arc_binary_prime_desk (hGRH : GRHH) {N M Q : ℕ} (hN : 16 ≤ N) (hQ : 1 ≤ Q)
    (hQM : 2 * Q ^ 2 < M) (hMN : M ≤ N) (hNM : N ≤ 2 * M)
    {L₁ U₁ L₂ U₂ : ℕ} (h₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ N) (h₂ : L₂ ≤ U₂) (hU₂ : U₂ ≤ N) (m : ℤ) :
    ‖(∫ t in (0 : ℝ)..1, (deskArcs M Q).indicator
        (fun t => SPp L₁ U₁ t * SPp L₂ U₂ t * ex (-((m : ℝ) * t))) t) -
      (rho L₁ U₁ L₂ U₂ m : ℂ) * ∑ q ∈ Icc 1 Q, mq q ^ 2 * cq q m‖ ≤
      72 * (Km + 1) * ((Q : ℝ) ^ 2 * Real.sqrt Q) * Real.sqrt N *
          (Real.log N ^ 2 * (Real.log N + 1)) +
        ∑ q ∈ Icc 1 Q, ‖mq q ^ 2 * cq q m‖ * ((q : ℝ) * M / (2 * Q)) := by
  have hQM1 : Q ≤ M := by nlinarith
  have h2QM : 2 * Q ≤ M := by nlinarith
  rw [integral_deskArcs (f := fun t => SPp L₁ U₁ t * SPp L₂ U₂ t * ex (-((m : ℝ) * t))) hQ hQM
    (((continuous_SPp _ _).mul (continuous_SPp _ _)).mul (continuous_ex_neg m))
    (fun x => by simp only; rw [SPp_add_one, SPp_add_one, ex_neg_add_one])]
  have hA := major_arc_integral_prime_gen hGRH (Q := Q) hN hQM1 hMN hNM h₁ hU₁ h₂ hU₂
    (fun α => ex (-((m : ℝ) * α))) (B := 1) (fun α => (norm_ex _).le)
  beta_reduce at hA
  rw [mul_one] at hA
  exact binary_of (by omega) hQ h2QM (SPp L₁ U₁) (SPp L₂ U₂) (continuous_SPp _ _)
    (continuous_SPp _ _) L₁ U₁ L₂ U₂ m hA

end MajorArcGRH

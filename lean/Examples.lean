/-
Copyright (c) 2026 Crescent12138. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Worked examples for all pure-Mathlib modules in `GoldbachCircleToolkit`:
- `FareySobolevKit`
- `GreedyHittingSet`
- `AnalyticTricksKit`
- `VinogradovReciprocalKit`
- `FejerSamplingKit`
- `PlancherelMellinPrimeKit`
- `ArithProgCircleKit`
- `PolynomialMomentBarrierKit`
- `FiberGaussCircleKit`
- `PrescribedResiduePacketsAC`
- `LinnikZeroDiagMajorantKit`
- `QuadraticStructuralDecompKit`
- `CongruenceVarianceCircleKit`
- `PolynomialEnergyKit`
- `WeylDifferencingHuaKit`
- `KloostermanDispersionKit`
- `SelbergSieveWheelKit`
- `ExplicitChebyshevMertensKit`
- `OscillatoryIntegralSmoothingKit`
- `WeilDispersionKit`
- `WindowCorrectionKit`
Pure Mathlib (zero GRH or external axioms).
-/
import GoldbachCircleToolkit.FareySobolevKit
import GoldbachCircleToolkit.GreedyHittingSet
import GoldbachCircleToolkit.AnalyticTricksKit
import GoldbachCircleToolkit.VinogradovReciprocalKit
import GoldbachCircleToolkit.FejerSamplingKit
import GoldbachCircleToolkit.PlancherelMellinPrimeKit
import GoldbachCircleToolkit.ArithProgCircleKit
import GoldbachCircleToolkit.PolynomialMomentBarrierKit
import GoldbachCircleToolkit.FiberGaussCircleKit
import GoldbachCircleToolkit.PrescribedResiduePacketsAC
import GoldbachCircleToolkit.LinnikZeroDiagMajorantKit
import GoldbachCircleToolkit.QuadraticStructuralDecompKit
import GoldbachCircleToolkit.CongruenceVarianceCircleKit
import GoldbachCircleToolkit.PolynomialEnergyKit
import GoldbachCircleToolkit.WeylDifferencingHuaKit
import GoldbachCircleToolkit.KloostermanDispersionKit
import GoldbachCircleToolkit.SelbergSieveWheelKit
import GoldbachCircleToolkit.ExplicitChebyshevMertensKit
import GoldbachCircleToolkit.OscillatoryIntegralSmoothingKit
import GoldbachCircleToolkit.WeilDispersionKit
import GoldbachCircleToolkit.WindowCorrectionKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit ArithmeticFunction
open scoped BigOperators Classical

/-- Example 1: On the Farey dissection of order `Q = 3`, summing the integral of `1`
across all Farey arcs recovers `1`. -/
theorem fareyUnitIntegralOrderThree :
    (∑ k ∈ Finset.range (fareyList 3).length,
      ∫ _t in (fareyPt 3 k)..(fareyPt 3 (k + 1)), (1 : ℝ)) = 1 := by
  have h := farey_integral_split (Q := 3) (by decide : 2 ≤ 3) (F := fun _ : ℝ => (1 : ℝ)) continuous_const
  simpa using h.symm

/-- Example 2: Concrete Gallagher-Sobolev short-window envelope on Farey arcs of order `Q = 2`
for the short-window set `E = {100, 102, 104} ⊆ [96, 104]` (`X = 104`, `H = 8`, `Q^2 ≤ H`). -/
theorem shortWindowSobolevDemo :
    let E : Finset ℕ := {100, 102, 104}
    let K : ℝ → ℂ := fun t => ∑ n ∈ E, phase (-(n : ℝ) * t)
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧
      (∀ k < (fareyList 2).length, ∀ t ∈ Set.Icc (fareyPt 2 k) (fareyPt 2 (k + 1)),
        ‖K t‖ ≤ M k) ∧
      (∑ k ∈ Finset.range (fareyList 2).length, M k ^ 2) ≤ 408 := by
  intro E K
  have hE : E ⊆ Finset.Icc (104 - 8) 104 := by decide
  obtain ⟨M, hM0, hMpt, hMsum⟩ :=
    short_window_sobolev_envelope (X := 104) (H := 8) (Q := 2) (by decide) (by decide) (by decide) hE
  have hcard : (E.card : ℝ) = 3 := by
    have : E.card = 3 := by decide
    exact_mod_cast this
  refine ⟨M, hM0, hMpt, ?_⟩
  have h408 : (17 : ℝ) * (8 : ℝ) * (E.card : ℝ) = 408 := by rw [hcard]; norm_num
  simpa [h408] using hMsum

/-- Example 3: Deterministic greedy hitting set (`greedy_hitting_set`) on `U = {0, 1, 2, 3}`
and a 3-set family of size-2 subsets: `t = 2` greedy steps guarantee a hitting set of size `≤ 2`
that intersects EVERY set in the family (`3 * (1 - 2/4)^2 = 3/4 < 1`). -/
theorem greedyHittingSetDemo :
    let U : Finset ℕ := {0, 1, 2, 3}
    let F : Finset ℕ := {0, 1, 2}
    let S : ℕ → Finset ℕ := fun n =>
      if n = 0 then {0, 1} else if n = 1 then {1, 2} else {2, 3}
    ∃ B : Finset ℕ, B ⊆ U ∧ B.card ≤ 2 ∧ ∀ n ∈ F, ¬ Disjoint B (S n) := by
  intro U F S
  have hsub : ∀ n ∈ F, S n ⊆ U := by
    intro n hn
    simp only [F, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  have hsize : ∀ n ∈ F, 2 ≤ (S n).card := by
    intro n hn
    simp only [F, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  obtain ⟨B, hBU, hBcard, hbound⟩ :=
    greedy_hitting_set (U := U) (F := F) S hsub (d := 2) (by decide) (by decide) hsize (by decide) 2
  have hUcard : (U.card : ℝ) = 4 := by
    have : U.card = 4 := by decide
    exact_mod_cast this
  have hFcard : (F.card : ℝ) = 3 := by
    have : F.card = 3 := by decide
    exact_mod_cast this
  have hlt1 : ((F.filter (fun n => Disjoint B (S n))).card : ℝ) < 1 := by
    rw [hUcard, hFcard] at hbound
    linarith [hbound]
  have hzero : (F.filter (fun n => Disjoint B (S n))).card = 0 := by
    have : (F.filter (fun n => Disjoint B (S n))).card < 1 := by exact_mod_cast hlt1
    omega
  refine ⟨B, hBU, hBcard, fun n hn hdisj => ?_⟩
  have hpos : 0 < (F.filter (fun m => Disjoint B (S m))).card :=
    Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, hdisj⟩⟩
  omega

/-- Example 4: Concrete Vinogradov reciprocal-sum bound at `x = 1 / 2` (`a = 1, q = 2`)
combining `vinogradov_reciprocal_sum` with `circleKernelMass_le`. -/
theorem vinogradovHalfDemo (R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ m ∈ Icc 1 R, 1 / ((m : ℝ) * δ + ‖m • ((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖) ≤
      4 + (1 / δ) * ∑ s ∈ Icc 1 R, 1 / (s : ℝ) + (2 * (R : ℝ) + 2) * 28 * Real.log 5 := by
  have hv := vinogradov_reciprocal_sum (x := (1 / 2 : ℝ)) (a := (1 : ℤ)) (q := 2)
    (by decide) (by decide) (by norm_num) R hδ
  have hL := circleKernelMass_le (δ := (1 / 4 : ℝ)) (by norm_num)
  have h5 : (1 : ℝ) + 1 / (1 / 4 : ℝ) = 5 := by norm_num
  rw [h5] at hL
  have hq4 : (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 := by norm_num
  rw [hq4] at hv
  have h2R : (0 : ℝ) ≤ 2 * (R : ℝ) + 2 := by positivity
  have hcoef : (2 : ℝ) / (2 * δ) = 1 / δ := by field_simp
  push_cast at hv
  rw [hcoef] at hv
  nlinarith

/-- Example 5: Fejér kernel quadratic decay at `α = 1 / 4` (`distInt (1 / 4) = 1 / 4`):
`fejerKernel L (1 / 4) ≤ 4 / L²` for every `L ≥ 1`. -/
theorem fejerQuarterDecayDemo {L : ℕ} (hL : 1 ≤ L) :
    fejerKernel L (1 / 4 : ℝ) ≤ 4 / (L : ℝ) ^ 2 := by
  have hr : round (1 / 4 : ℝ) = 0 := by
    rw [round_eq]
    exact Int.floor_eq_zero_iff.mpr (by norm_num)
  have hd : distInt (1 / 4 : ℝ) = 1 / 4 := by
    unfold distInt
    rw [hr]
    norm_num
  have h := fejerKernel_le_inv_sq hL (α := (1 / 4 : ℝ)) (by rw [hd]; norm_num)
  rw [hd] at h
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  calc fejerKernel L (1 / 4 : ℝ)
      ≤ 1 / (4 * (L : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) := h
    _ = 4 / (L : ℝ) ^ 2 := by field_simp

/-- Example 6: Prime-power trimming Goldbach bridge:
any `n ≥ 1` whose von Mangoldt convolution exceeds `4 √n (log n)²` is a sum of two primes. -/
theorem primePairBridgeDemo {n : ℕ} (hn : 1 ≤ n)
    (hgt : 4 * Real.sqrt n * (Real.log n) ^ 2 <
      ∑ k ∈ range (n + 1), vonMangoldt k * vonMangoldt (n - k)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n :=
  exists_prime_pair_of_mangoldtConv_gt hn hgt

/-- Example 7: Prescribed-residue Goldbach bridge (`ArithProgCircleKit`):
whenever the residue-filtered von Mangoldt convolution exceeds `4 √n (log n)²`,
`n` admits primes `p + r = n` with `p ≡ a (mod q)` and `r ≡ b (mod q)`. -/
theorem apPrescribedResidueBridgeDemo {q a b n : ℕ} (hn : 1 ≤ n)
    (hgt : 4 * Real.sqrt n * (Real.log n) ^ 2 < apMangoldtConv q a b n) :
    ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p + r = n ∧ Nat.mod p q = a ∧ Nat.mod r q = b :=
  ap_exists_prime_pair_of_mangoldtConv_gt hn hgt

/-- Example 8a: Sharp 8th-moment barrier reproducing `#5624` Post 3 (`r = 4`, `α = 3 / 7`,
`η = 1 / 14`, `β = 17 / 3`, where `η + α β = 35 / 14 < 36 / 14 = 6 α`). -/
theorem quadraticThreeSeventhsBarrierDemo (C : ℝ) (hC : 0 < C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      C * (N : ℝ) ^ (1 / 14 : ℝ) * (A.card : ℝ) ^ (17 / 3 : ℝ) < (quadEnergy 4 A : ℝ) :=
  quadratic_moment_barrier_sharp (r := 4) (by decide) (α := 3 / 7)
    (by norm_num) (by norm_num) hC (by norm_num) N₀

/-- Example 8b: Universal 6th-moment (`r = 3`) barrier at `α = 3 / 7` (`η = 0`, `β = 11 / 3`),
showing even L⁶ black-box moment methods fail to break the quadratic `1 / 2` barrier. -/
theorem universalSixthMomentBarrierDemo (C : ℝ) (hC : 0 < C) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      C * (N : ℝ) ^ (0 : ℝ) * (A.card : ℝ) ^ (11 / 3 : ℝ) < (quadEnergy 3 A : ℝ) :=
  universal_quadratic_moment_barrier (r := 3) (by decide) (α := 3 / 7)
    (by norm_num) (by norm_num) hC (by norm_num) N₀

/-- Example 9a: Principal-character fiber Gauss sum vanishes at `q = 4`, `r₁ = 2`, `u = 1`
(`gcd(2, 4) = 2 > 1`). -/
theorem fiberGaussPrincipalVanishDemo (a : (ZMod 4)ˣ) :
    fiberGaussSum 4 2 1 a (1 : DirichletCharacter ℂ (2 * 4)) = 0 :=
  fiberGaussSum_principal_eq_zero_of_not_coprime 4 2 (by decide) (by decide) a

/-- Example 9b: Cube-root modulus margin (`q ≤ N^{1/3} / L^{4/3}`):
the `q`-scaled GRH pointwise error `N^{3/4} / q^{1/4}` beats `N / q` by `L`. -/
theorem qScaledCubeRootDemo {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N)
    {L : ℝ} (hL : 0 < L) (hcond : (q : ℝ) ^ 3 * L ^ 4 ≤ (N : ℝ)) :
    (N : ℝ) ^ (3 / 4 : ℝ) / (q : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) / ((q : ℝ) * L) :=
  qScaled_grh_cubeRoot_margin hq hN hL hcond

/-- Example 9c: Single-modulus Type-II barrier (`M < q`): unimodular weights matching the exact
trivial pair count at any frequency `α : ℝ`. -/
theorem singleModulusTypeIIBarrierDemo {q a M L : ℕ} (hq : 1 ≤ q) (hMq : M < q)
    (ha : Nat.Coprime a q) (α : ℝ) :
    ∃ (α_coeff β_coeff : ℕ → ℂ),
      (∀ m, ‖α_coeff m‖ = 1) ∧
      (∀ n, ‖β_coeff n‖ = 1) ∧
      (∑ p ∈ ((Icc 1 M) ×ˢ (Icc 1 L)).filter (fun p => Nat.mod (p.1 * p.2) q = Nat.mod a q),
        α_coeff p.1 * β_coeff p.2 *
          (fourier (((p.1 * p.2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ)) : ℂ)) =
        ((((Icc 1 M) ×ˢ (Icc 1 L)).filter
          (fun p => Nat.mod (p.1 * p.2) q = Nat.mod a q)).card : ℂ) :=
  typeII_single_modulus_barrier hq hMq ha α

/-- Example 10: Prescribed-residue singular series uniform lower bound (`PrescribedResiduePacketsAC`):
for every modulus `q ≥ 1`, truncation `P`, and even target `n`, the prescribed-residue main term
is uniformly at least `n / (2 * q)`. -/
theorem prescribedSingularSeriesDemo {q P n : ℕ} (hq : 1 ≤ q) (heven : Even n) :
    (n : ℝ) / (2 * (q : ℝ)) ≤
      ((q : ℝ) / ((Nat.totient q : ℝ) ^ 2)) * prescribedSingularSeries q P n * (n : ℝ) :=
  prescribedMainTerm_ge hq heven

/-- Example 11: Zero-diagonal Parseval identity for `Re(G₀²)` (`LinnikZeroDiagMajorantKit`):
integrating `‖expPoly N f α‖^2 * Re(dyadicG0 1 L α ^ 2)` over `[0, 1]` hits only strictly positive
even shifts `2^(1 + 2 u₀) + 2^(1 + 2 u₁)` with zero diagonal penalty. -/
theorem linnikZeroDiagDemo (N L : ℕ) (f : ℕ → ℝ) (C₁ : ℝ) (sing : ℕ → ℝ)
    (hsieve : ∀ h : ℕ, 1 ≤ h → Even h → diffCount N f h ≤ (C₁ / 2) * sing h * (N : ℝ)) :
    (∫ α in (0 : ℝ)..1,
      ‖expPoly N f α‖ ^ 2 * ((dyadicG0 1 L α) ^ 2 * (dyadicG1 1 L α) ^ 0).re) ≤
    (C₁ / 2) *
      (∑ w ∈ Fintype.piFinset (fun _ : Fin 2 => range L) ×ˢ
            Fintype.piFinset (fun _ : Fin 0 => range L),
        sing (dyadicTupleShift 1 2 0 w.1 w.2)) * (N : ℝ) :=
  integral_re_dyadicMonomial_upper_sieve (by decide) (by decide) f C₁ sing hsieve

/-- Example 12a: Repaired greedy heavy-divisor fiber peeling (`QuadraticStructuralDecompKit`):
any positive finite set decomposes into disjoint heavy congruence fibers (`|F_j| ≥ τ`, `d_j > D`)
plus a genuine fiber-bounded pseudorandom residue. -/
theorem heavyFiberPeelingDemo (A : Finset ℕ) (hpos : ∀ n ∈ A, 1 ≤ n) (D τ : ℕ) (hτ : 1 ≤ τ) :
    ∃ (fibers : List (ℕ × Finset ℕ)) (Apseudo : Finset ℕ),
      fibers.length * τ ≤ A.card ∧
      (∀ d : ℕ, D < d → (Apseudo.filter (fun n => d ∣ n)).card < τ) ∧
      A.card = (fibers.map (fun p => p.2.card)).sum + Apseudo.card := by
  obtain ⟨fibers, Apseudo, -, hlen, -, hpseudo, -, hsum⟩ :=
    heavy_divisor_fiber_peeling A hpos D τ hτ
  exact ⟨fibers, Apseudo, hlen, hpseudo, hsum⟩

/-- Example 12b: Shifted-AP non-resonance theorem (`QuadraticStructuralDecompKit`):
for an odd prime modulus `p ≥ 3 * L` and any nonzero residue `1 ≤ r₀ < p`, cubic (`r = 3`)
quadratic-sum collisions on `{r₀ + p * i | 0 ≤ i < L}` collapse to the 2D Vinogradov system. -/
theorem shiftedAPNoResonanceDemo {p r₀ L : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hr₀1 : 1 ≤ r₀) (hr₀lt : r₀ < p) (hL : 3 * L ≤ p)
    (u v : Fin 3 → ℕ) (hu : ∀ j, u j < L) (hv : ∀ j, v j < L)
    (heq : ∑ j : Fin 3, (r₀ + p * u j) ^ 2 = ∑ j : Fin 3, (r₀ + p * v j) ^ 2) :
    (∑ j : Fin 3, u j = ∑ j : Fin 3, v j) ∧
      (∑ j : Fin 3, (u j) ^ 2 = ∑ j : Fin 3, (v j) ^ 2) := by
  have h2not : ¬ p ∣ 2 * r₀ := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | hr
    · have : p ≤ 2 := Nat.le_of_dvd (by decide) h2
      omega
    · have : p ≤ r₀ := Nat.le_of_dvd (by omega) hr
      omega
  have hcop : Nat.Coprime (2 * r₀) p := (hp.coprime_iff_not_dvd.mpr h2not).symm
  have hres : 3 * L * Nat.gcd (2 * r₀) p ≤ p := by
    rw [hcop.gcd_eq_one, mul_one]
    exact hL
  exact shiftedAP_quadSum_inj_of_res_denom (by omega) hres u v hu hv heq

/-- Example 13a: Exact principal-fiber DFT = Ramanujan sum and Hölder-Ramanujan norm bound
(`CongruenceVarianceCircleKit`): at `q = 5`, `r₁ = 3`, `u = 1`, `j = 2` (`u + r₁ j = 7`,
coprime to `15`), the DFT over `(ZMod 5)ˣ` equals `ramanujanSum 15 7`, whose normalized norm
is bounded by `1 / φ(15) = 1 / 8`. -/
theorem principalFiberDftRamanujanDemo :
    ‖∑ a : (ZMod 5)ˣ,
        fiberGaussSum 5 3 1 a (1 : DirichletCharacter ℂ (3 * 5)) *
          modPhase 5 2 (a : ZMod 5)‖ / ((3 * 5 : ℕ).totient : ℝ) ≤ 1 / 8 := by
  have h1 := principalFiberGaussSum_dft_eq_ramanujanSum 5 3 1 2
  have h2 := ramanujanSum_norm_div_totient_le (D := 3 * 5) (1 + ((3 : ℕ) : ℤ) * 2)
  have h8 : (((3 * 5 / Nat.gcd (1 + ((3 : ℕ) : ℤ) * 2).natAbs (3 * 5)).totient : ℕ) : ℝ) = 8 := by
    have : (3 * 5 / Nat.gcd (1 + ((3 : ℕ) : ℤ) * 2).natAbs (3 * 5)).totient = 8 := by decide
    exact_mod_cast this
  rw [h1]
  simpa only [h8] using h2

/-- Example 13b: CORE-1 congruence-fiber compression (`CongruenceVarianceCircleKit`):
at `q = d²` (`d > 0`), high-regime `q`-congruence balance compresses `F ≤ N^(1/2) / d^(1/2)`
(knocking `d = N^(4/7)` down to `N^(3/14)`). -/
theorem core1CongruenceCompressionDemo {F N d : ℝ} (hF : 0 ≤ F) (hN : 0 < N) (hd : 0 < d)
    (hholder : F * N ^ 2 ≤
      (1 * N ^ 2) ^ (1 / 2 : ℝ) * (1 * N ^ (5 / 2 : ℝ) / (d ^ 2) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) *
        (1 * F ^ 2) ^ (1 / 4 : ℝ)) :
    F ≤ N ^ (1 / 2 : ℝ) / d ^ (1 / 2 : ℝ) := by
  have h := core1_congruence_fiber_card_bound hF hN (sq_pos_of_pos hd)
    zero_lt_one zero_lt_one zero_lt_one hholder
  have hd2 : (d ^ 2) ^ (1 / 4 : ℝ) = d ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le]
    norm_num
  simpa only [one_mul, Real.one_rpow, hd2] using h

/-- Example 14a: Pure-Mathlib Eisenstein norm-divisor bound (`PolynomialEnergyKit`):
on ANY finite set `S ⊆ ℤ × ℤ`, at most `12` pairs satisfy `x² + x y + y² = 7`
(`6 * τ(7) = 6 * 2 = 12`). -/
theorem eisensteinNormSevenDemo (S : Finset (ℤ × ℤ)) :
    (S.filter (fun xy => xy.1 ^ 2 + xy.1 * xy.2 + xy.2 ^ 2 = 7)).card ≤ 12 := by
  have h := EisensteinInt.eisenstein_norm_pairs_card_le (M := 7) (by decide) S
  have h7 : 6 * (7 : ℕ).divisors.card = 12 := by decide
  simpa [h7] using h

/-- Example 14b: Universal polynomial `E₃` bound for `P(X) = X³` (`PolynomialEnergyKit`),
resolving the `#7153` `D = 0` branch with sharp `3 |A| E₂ + 4 T |A|⁴`. -/
theorem cubicEnergyBoundDemo (A : Finset ℤ) (T : ℕ)
    (hT : ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ y₁ ∈ A, ∀ y₂ ∈ A,
      x₁ ^ 3 + x₂ ^ 3 ≠ y₁ ^ 3 + y₂ ^ 3 →
      (x₁ ^ 3 + x₂ ^ 3 - y₁ ^ 3 - y₂ ^ 3).natAbs.divisors.card ≤ T) :
    polyEnergy 3 (Polynomial.X ^ 3) A ≤
      3 * A.card * polyEnergy 2 (Polynomial.X ^ 3) A + 4 * T * A.card ^ 4 := by
  have hdeg : (Polynomial.X ^ 3 : Polynomial ℤ).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have h := polyEnergy_three_le (Polynomial.X ^ 3 : Polynomial ℤ) (by omega) A T (by
    intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hne
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hne ⊢
    exact hT x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hne)
  rw [hdeg] at h
  exact h.trans_eq (by ring)

/-- Example 14c: Dual-regime `q_res`-cancellation (`PolynomialEnergyKit`):
combining mid-regime Engine A with Engine B cancels the resonant denominator `q_res`
IDENTICALLY, giving `F ≤ max (2 N^(1/3)) (2 N^(7/11) / d^(6/11))` uniformly for all residues `r₀`. -/
theorem dualRegimeShiftedAPDemo {F N d qres : ℝ}
    (hF : 0 ≤ F) (hN : 0 < N) (hd : 0 < d) (hq : 0 < qres)
    (hA : F ≤ N ^ (3 / 5 : ℝ) * qres ^ (2 / 5 : ℝ) / d ^ (4 / 5 : ℝ))
    (hB : F ≤ N ^ (1 / 3 : ℝ) + N ^ (2 / 3 : ℝ) / (d ^ (1 / 3 : ℝ) * qres ^ (1 / 3 : ℝ))) :
    F ≤ max (2 * N ^ (1 / 3 : ℝ)) (2 * N ^ (7 / 11 : ℝ) / d ^ (6 / 11 : ℝ)) := by
  have h := dualRegime_shiftedAP_fiber_bound_mid hF hN hd hq zero_lt_one zero_lt_one
    (by simpa using hA) (by simpa using hB)
  simpa [Real.one_rpow] using h

/-- Example 15a: Quadratic Weyl minor-arc bound for `P(X) = X²` on `[1, L]`
(`WeylDifferencingHuaKit`, zero divisor loss). -/
theorem weylQuadraticMinorArcDemo {L : ℕ} (hL : 1 ≤ L)
    {α : ℝ} {r : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime r.natAbs q)
    (happrox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ‖weylSum (Polynomial.X ^ 2) 1 (L : ℤ) α‖ ^ 2 ≤
      (L : ℝ) + 4 * (2 * (q : ℝ) +
        (4 * (L : ℝ) ^ 2 / (q : ℝ)) * (1 + Real.log ((2 * L : ℕ) : ℝ)) +
        28 * (2 * ((2 * L : ℕ) : ℝ) + (q : ℝ)) * Real.log (1 + 2 * (q : ℝ))) := by
  have hdeg : (Polynomial.X ^ 2 : Polynomial ℤ).natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hlc : (Polynomial.X ^ 2 : Polynomial ℤ).leadingCoeff = 1 :=
    (Polynomial.monic_X_pow 2).leadingCoeff
  have hcard : (Icc (1 : ℤ) (L : ℤ)).card ≤ L := by
    rw [Int.card_Icc]; omega
  have h := weyl_quadratic_minor_arc_bound (Polynomial.X ^ 2) hdeg hL hcard hq hcop happrox
  simp only [hlc, Int.natAbs_one, one_mul] at h
  have h4 : (2 : ℝ) * ((2 : ℕ) : ℝ) * (L : ℝ) ^ 2 / (q : ℝ) = 4 * (L : ℝ) ^ 2 / (q : ℝ) := by
    norm_num
  simpa only [h4] using h

/-- Example 15b: Cubic Hua 8th-moment bound for `P(X) = X³` on `[1, L]`
(`WeylDifferencingHuaKit`): `∫_0^1 ‖∑_{n=1}^L e(n³ α)‖^8 dα ≤ (432 + 144 T + 24 T²) * L^5`. -/
theorem huaCubicEighthMomentDemo {L T : ℕ} (hL : 1 ≤ L)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 4 * L ^ 3 → m.divisors.card ≤ T) :
    (∫ α in (0 : ℝ)..1, ‖weylSum (Polynomial.X ^ 3) 1 (L : ℤ) α‖ ^ 8) ≤
      (432 + 144 * (T : ℝ) + 24 * (T : ℝ) ^ 2) * (L : ℝ) ^ 5 := by
  have hdeg : (Polynomial.X ^ 3 : Polynomial ℤ).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have hcard : (Icc (1 : ℤ) (L : ℤ)).card ≤ L := by
    rw [Int.card_Icc]; omega
  have hM : ∀ n ∈ Icc (1 : ℤ) (L : ℤ), ((Polynomial.X ^ 3 : Polynomial ℤ).eval n).natAbs ≤ L ^ 3 := by
    intro n hn
    simp only [mem_Icc, Polynomial.eval_pow, Polynomial.eval_X, Int.natAbs_pow] at hn ⊢
    exact Nat.pow_le_pow_left (by omega) 3
  exact hua_cubic_eighth_moment (Polynomial.X ^ 3) hdeg hL hcard hM hT

/-- Example 15c: Quartic (`deg P = 4`) Hua 16th-moment / 8-fold collision energy bound
(`WeylDifferencingHuaKit`): `(polyEnergy 8 (X^4) [1, L] : ℝ) ≤ huaConst 4 T 4 * L^12`. -/
theorem huaQuarticSixteenthEnergyDemo {L T : ℕ} (hL : 1 ≤ L)
    (hT : ∀ m : ℕ, 1 ≤ m → m ≤ 8 * L ^ 4 → m.divisors.card ≤ T) :
    (polyEnergy 8 (Polynomial.X ^ 4) (Icc (1 : ℤ) (L : ℤ)) : ℝ) ≤
      huaConst 4 T 4 * (L : ℝ) ^ 12 := by
  have hdeg : (Polynomial.X ^ 4 : Polynomial ℤ).natDegree = 4 := Polynomial.natDegree_X_pow 4
  have hcard : (Icc (1 : ℤ) (L : ℤ)).card ≤ L := by
    rw [Int.card_Icc]; omega
  have hM : ∀ n ∈ Icc (1 : ℤ) (L : ℤ), ((Polynomial.X ^ 4 : Polynomial ℤ).eval n).natAbs ≤ L ^ 4 := by
    intro n hn
    simp only [mem_Icc, Polynomial.eval_pow, Polynomial.eval_X, Int.natAbs_pow] at hn ⊢
    exact Nat.pow_le_pow_left (by omega) 4
  have h := hua_polyEnergy_all_degrees (Polynomial.X ^ 4) (by omega) hL hcard
    (j := 4) (by decide) (by omega) hM (by simpa using hT)
  rw [hdeg] at h
  simpa using h

/-- Example 16a: Explicit Pólya-Vinogradov character-sum bound for any primitive
Dirichlet character modulo `q ≥ 2` on `[M, M + L)` (`KloostermanDispersionKit`). -/
theorem polyaVinogradovPrimitiveDemo {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (M L : ℕ) :
    ‖∑ n ∈ Ico M (M + L), χ (n : ZMod q)‖ ≤ Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) :=
  polya_vinogradov_primitive hq2 hχ M L

/-- Example 16b: Concrete squarefree composite-modulus Kloosterman bound at `q = 6`
(`KloostermanDispersionKit`): `‖S(1, 5; 6)‖ ≤ 4^(1/4) * 6^(3/4)` via CRT + Kloosterman 1926. -/
theorem kloostermanSquarefreeSixDemo :
    ‖kloostermanSum ((1 : ℤ) : ZMod 6) ((5 : ℤ) : ZMod 6)‖ ≤
      (4 : ℝ) ^ (1 / 4 : ℝ) * (6 : ℝ) ^ (3 / 4 : ℝ) := by
  have hsq6 : Squarefree (6 : ℕ) := by
    intro d hd
    have hle : d * d ≤ 6 := Nat.le_of_dvd (by decide) hd
    have hd_le : d ≤ 2 := by nlinarith
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl | rfl
    · norm_num at hd
    · exact isUnit_one
    · norm_num at hd
  have h := kloostermanSum_norm_le_squarefree (q := 6) hsq6 (m := 1) (n := 5) (by decide) (by decide)
  have hdiv : (6 : ℕ).divisors.card = 4 := by decide
  rw [hdiv] at h
  simpa using h

/-- Example 16c: Beyond-square-root prime-modulus bilinear dispersion margin
(`KloostermanDispersionKit`): at `p ≤ X^(4/7) / L^(8/7)`, both the diagonal error `M`
and the Kloosterman off-diagonal error `M^(1/2) * p^(3/8)` beat the main-term scale
`X / p` by the factor `L` simultaneously. -/
theorem bilinearBeyondSqrtDemo {X p L : ℝ} (hX : 0 < X) (hp : 0 < p) (hL : 1 ≤ L)
    (hp_le : p ≤ X ^ (4 / 7 : ℝ) / L ^ (8 / 7 : ℝ)) :
    let M := X ^ (3 / 7 : ℝ) / L ^ (8 / 7 : ℝ)
    let N := X ^ (4 / 7 : ℝ) * L ^ (8 / 7 : ℝ)
    M * N = X ∧ M ≤ X / (p * L) ∧ M ^ (1 / 2 : ℝ) * p ^ (3 / 8 : ℝ) ≤ X / (p * L) :=
  bilinear_dispersion_beyond_sqrt_margin hX hp hL hp_le

/-- Example 17a: Selberg odd-squarefree sieve weight identity (`SelbergSieveWheelKit`):
the double sum over odd squarefree coprime pairs `d * m < z` equals the single sum
`∑_{k < z} ∏_{p | k} p / (p - 2)`. -/
theorem selbergLambdaAbsSumDemo (z : ℕ) :
    (∑ d ∈ (Finset.range z).filter (fun d => Nat.mod d 2 = 1 ∧ ∏ p ∈ d.primeFactors, p = d),
        (∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          ∑ m ∈ (Finset.range z).filter
              (fun m => Nat.mod m 2 = 1 ∧ ∏ p ∈ m.primeFactors, p = m ∧ Nat.Coprime m d ∧ d * m < z),
            (1 : ℝ) / ∏ p ∈ m.primeFactors, ((p : ℝ) - 2)) =
      ∑ k ∈ (Finset.range z).filter (fun k => Nat.mod k 2 = 1 ∧ ∏ p ∈ k.primeFactors, p = k),
        ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 2) :=
  selberg_lambda_abs_sum_identity z

/-- Example 17b: Squarefree wheel admissible residue bound (`SelbergSieveWheelKit`) at
wheel `W = 30 = 2 * 3 * 5` and target `n = 14` (`gcd(30, 14) = 2`):
`30 * |wheelAdmissible 30 14| ≤ φ(30)^2 * (2 / 1) = 128`. -/
theorem wheelThirtyAdmissibleDemo :
    (30 : ℝ) * ((wheelAdmissible 30 14).card : ℝ) ≤ 128 := by
  have hsq30 : Squarefree (30 : ℕ) := by
    intro d hd
    have hle : d * d ≤ 30 := Nat.le_of_dvd (by decide) hd
    have hd_le : d ≤ 5 := by nlinarith
    interval_cases d
    · norm_num at hd
    · exact isUnit_one
    · norm_num at hd
    · norm_num at hd
    · norm_num at hd
    · norm_num at hd
  have h := squarefree_wheel_residue_bound (W := 30) (by decide) hsq30 14
  have htot : (30 : ℕ).totient = 8 := by decide
  have hgcd : Nat.gcd 30 14 = 2 := by decide
  have hwf : wheelFactor 2 = 2 := by
    unfold wheelFactor
    have hp2 : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
    rw [hp2]
    norm_num
  rw [htot, hgcd, hwf] at h
  norm_num at h
  exact h

/-- Example 17c: Binary 6-power ordered multiplicity cap (`77,760`) paired with exact
6-power-of-two decomposition of `M = 25` (`SelbergSieveWheelKit`). -/
theorem binarySixPowerMultiplicityDemo (s : ℕ) :
    (orderedPowerReps 2 6 s).card ≤ 77760 ∧
      ∃ f : Fin 6 → ℕ, ∑ i : Fin 6, 2 ^ (f i) = 25 :=
  ⟨card_orderedPowerReps_binary_six s, exists_exact_k_pow_two_sum (by decide) (by decide)⟩

/-- Example 18a: Unconditional `ψ(x) - θ(x)` prime-power bridge & Schoenfeld-type RH
`θ(x)` transfer (`ExplicitChebyshevMertensKit`) for every `x ≥ 73.2`. -/
theorem chebyshevPsiSubThetaDemo {x : ℝ} (hx : (73.2 : ℝ) ≤ x)
    (hpsi : |chebPsiSum x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) :
    |chebThetaSum x - x| ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x :=
  schoenfeld_theta_transfer (by linarith) hpsi

/-- Example 18b: Closed-form Mertens constant limit closure from a `c * t / log t`
Chebyshev envelope (`ExplicitChebyshevMertensKit`, zero improper integrals). -/
theorem mertensDivLogLimitClosureDemo {x₀ M₀ c : ℝ} (hx₀ : 2 ≤ x₀)
    (hBound : ∀ t, x₀ ≤ t → |chebThetaSum t - t| ≤ c * t / Real.log t)
    (hM : Filter.Tendsto (fun b : ℝ => primeRecipSum b - Real.log (Real.log b))
      Filter.atTop (nhds M₀)) :
    |primeRecipSum x₀ - Real.log (Real.log x₀) - M₀| ≤
      c * (1 / Real.log x₀ + 3 / (2 * (Real.log x₀) ^ 2)) :=
  mertens_absolute_from_div_log_envelope hx₀ hBound hM

/-- Example 18c: Missing zero residue class forces a rational Fourier peak
(`ExplicitChebyshevMertensKit`): any finite set `P` of primes exceeding `7` achieves
`‖∑_{p ∈ P} e(h p / 7)‖ ≥ |P| / 6` for some nonzero frequency `1 ≤ h < 7`. -/
theorem missingZeroResidueFourierPeakDemo (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 7 < p) :
    ∃ h ∈ Finset.Ico (1 : ℕ) 7,
      (P.card : ℝ) / 6 ≤ ‖∑ p ∈ P, rationalPhase 7 (h : ℤ) (p : ℤ)‖ := by
  have hmiss : ∀ p ∈ P, ¬ (7 ∣ p) := by
    intro p hp hdvd
    obtain ⟨hp_prime, hp7⟩ := hP p hp
    rcases (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp_prime).mp hdvd with rfl
    omega
  have h := missing_zero_class_fourier_peak_nat (d := 7) (by decide) P hmiss
  have h6 : (((7 - 1 : ℕ) : ℝ)) = 6 := by norm_num
  simpa only [h6] using h

/-- Example 19a: Pure-Mathlib van der Corput second-derivative test applied to unit
amplitude and quadratic phase `φ(s) = α s²` (`α > 0`, `OscillatoryIntegralSmoothingKit`):
`‖∫_a^b exp(i α s²) ds‖ ≤ 10 / √(2 α)`. -/
theorem vdcQuadraticPhaseDemo {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    ‖∫ s in a..b, (1 : ℂ) * Complex.exp (((α * s ^ 2 : ℝ) : ℂ) * Complex.I)‖ ≤
      10 / Real.sqrt (2 * α) := by
  have hA : ∀ s : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := fun s => hasDerivAt_const s (1 : ℝ)
  have hφ : ∀ s : ℝ, HasDerivAt (fun t : ℝ => α * t ^ 2) (2 * α * s) s := by
    intro s
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s ^ (2 - 1)) s := hasDerivAt_pow 2 s
    convert hsq.const_mul α using 1
    ring
  have hg : ∀ s : ℝ, HasDerivAt (fun t : ℝ => 2 * α * t) (2 * α) s := by
    intro s
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2 * α)
  have h := vdc_second_deriv_bound (A := fun _ => (1 : ℝ)) (φ := fun t => α * t ^ 2)
    (g := fun t => 2 * α * t) (A' := fun _ => 0) (g' := fun _ => 2 * α)
    (mu := 2 * α) (MA := 1) (VA := 0) hab hA hφ hg continuous_const continuous_const
    (by linarith) (fun _ _ => le_rfl) (fun _ _ => by norm_num) (by simp)
  simpa using h

/-- Example 19b: Triangular smoothing kernel Mellin quadratic decay on the imaginary axis
(`OscillatoryIntegralSmoothingKit`): at `δ = 1, t = 4`, `‖triSmoothMellin 1 (4 i)‖ ≤ 1 / 4`. -/
theorem triSmoothMellinImagDecayDemo :
    ‖triSmoothMellin 1 ((4 : ℂ) * Complex.I)‖ ≤ 1 / 4 := by
  have h := triSmoothMellin_imag_axis_bound (δ := 1) (t := 4) zero_lt_one (by norm_num)
  have hmin : min (1 : ℝ) (4 / ((1 : ℝ) ^ 2 * (4 : ℝ) ^ 2)) = 1 / 4 := by norm_num
  rw [hmin] at h
  exact h

/-- Example 19c: Type-II bilinear near-diagonal divisor mass bound
(`OscillatoryIntegralSmoothingKit`): for positive finite sets `M, N` with products `≤ K_max`
and uniform divisor cap `T` on `[1, K_max + D]`, near-diagonal (`|m₁ n₁ - m₂ n₂| ≤ D`) mass
is bounded by `((2 D + 1) * T) * ‖a‖₂² * ‖b‖₂²`. -/
theorem bilinearClosePairTypeIIDemo (M N : Finset ℕ) (hM : ∀ m ∈ M, 1 ≤ m) (hN : ∀ n ∈ N, 1 ≤ n)
    (D K_max T : ℕ) (hK : ∀ m ∈ M, ∀ n ∈ N, m * n ≤ K_max)
    (hT : ∀ k ∈ Finset.Icc 1 (K_max + D), k.divisors.card ≤ T) (a b : ℕ → ℂ) :
    (∑ uv ∈ nearDiagPairSet M N D, ‖a uv.1.1 * b uv.1.2‖ * ‖a uv.2.1 * b uv.2.2‖) ≤
      ((2 * (D : ℝ) + 1) * (T : ℝ)) * (∑ m ∈ M, ‖a m‖ ^ 2) * (∑ n ∈ N, ‖b n‖ ^ 2) :=
  bilinear_nearDiag_mass_le M N hM hN D K_max T hK hT a b

/-- Example 20a: Global minor-arc shift-lift and small-modulus rescaling (`WeilDispersionKit`):
if `t` avoids major arcs `(Q, M)` with `q * M ≤ N` and `q * Q₁ ≤ Q`, then EVERY shifted point
`(h + t) / q` avoids major arcs `(Q, N)` AND `q * t` avoids major arcs `(Q₁, M / q)`. -/
theorem minorArcShiftLiftDemo {Q Q₁ q : ℕ} {M N t : ℝ}
    (hq : 1 ≤ q) (hM : 0 < M) (hN : 0 < N) (hqM : (q : ℝ) * M ≤ N) (hQ : q * Q₁ ≤ Q)
    (h : ℤ) (ht : ¬ inMajorArc Q M t) :
    ¬ inMajorArc Q N (((h : ℝ) + t) / (q : ℝ)) ∧
      ¬ inMajorArc Q₁ (M / (q : ℝ)) ((q : ℝ) * t) :=
  ⟨minorArc_shift_lift hq hM hN hqM h ht, small_q_minorArc_scale hq hM hQ ht⟩

/-- Example 20b: Unconditional prime-modulus twisted affine incomplete Kloosterman bound
(`WeilDispersionKit`, zero algebraic geometry): for `p = 7`, any nonzero `b, step : ZMod 7`,
any real frequency twist `γ : ℝ`, and any interval `[M₀, M₀ + L)`,
`‖twistedInvSum 7 b r₀ step γ M₀ L‖ ≤ 2^(1/4) * (2 L / 7^(1/4) + 7^(3/4) (1 + log 7))`. -/
theorem twistedKloostermanPrimeDemo {b : ZMod 7} (hb : b ≠ 0) (r₀ : ZMod 7)
    {step : ZMod 7} (hstep : step ≠ 0) (γ : ℝ) (M₀ L : ℕ) :
    ‖twistedInvSum 7 b r₀ step γ M₀ L‖ ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) *
        (2 * (L : ℝ) / (7 : ℝ) ^ (1 / 4 : ℝ) +
          (7 : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (7 : ℝ))) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact twisted_incomplete_inv_sum_bound_prime hb r₀ hstep γ M₀ L

/-- Example 20c: Unconditional cross-modulus dispersion margins surpassing Bauer's `N^(7/30)`
record (`WeilDispersionKit`): elementary Kloosterman-1926 reaches `R₀ ≤ N^(2/7) / L^(4/7)`
and Weil's bound reaches `R₀ ≤ N^(1/3) / L^(2/3)` (and `N^(2/5) / L^(2/5)` for `M₁ < R₀`). -/
theorem weilDispersionOneThirdMarginDemo {N R₀ M₁ L : ℝ}
    (hN : 0 < N) (hR : 0 < R₀) (hL : 0 < L) (hM : M₁ ≤ N ^ (1 / 2 : ℝ)) :
    (R₀ ≤ N ^ (2 / 7 : ℝ) / L ^ (4 / 7 : ℝ) → M₁ * R₀ ^ (7 / 4 : ℝ) / N ≤ 1 / L) ∧
      (R₀ ≤ N ^ (1 / 3 : ℝ) / L ^ (2 / 3 : ℝ) → M₁ * R₀ ^ (3 / 2 : ℝ) / N ≤ 1 / L) :=
  ⟨fun hR27 => kloosterman1926_two_sevenths_margin hN hR hL hR27 hM,
   fun hR13 => (weil_one_third_and_two_fifths_margin hN hR hL).1 hR13 hM⟩

/-- Example 21: Windowed prime-power correction (`WindowCorrectionKit`): for every `n ≥ 4` and
ANY window `W` inside `[0, n]`, the von Mangoldt Goldbach convolution over `W` minus the
prime-log one is at most `4 * sqrt n * (log n)^2`.  Here `W = range (n + 1)` is the full range,
whose difference is the global prime-power contamination. -/
theorem windowCorrectionDemo (n : ℕ) (hn : 4 ≤ n) :
    (∑ m ∈ Finset.range (n + 1), vonMangoldt m * vonMangoldt (n - m)) -
      (∑ m ∈ Finset.range (n + 1),
        (if Nat.Prime m then Real.log (m : ℝ) else 0) *
          (if Nat.Prime (n - m) then Real.log ((n - m : ℕ) : ℝ) else 0)) ≤
      (4 : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ (2 : ℕ) :=
  window_correction_le n hn (Finset.range (n + 1)) le_rfl

end GoldbachCircleToolkitExamples

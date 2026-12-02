import TwistedPrimeSumGRH.MajorArcSingular

/-!
Usage examples. GRH is a hypothesis here so that this file needs no GRH package.
With the pinned GRH package, replace `hGRH` by `LFunction_ne_zero_of_half_lt_re`.
-/

open TwistedGRH

/-- Explicit sharp twisted sum for a nonprincipal character of modulus at most `N`. -/
example (hGRH : GRHH) (N : ℕ) (η : ℝ) (h16 : 16 ≤ N) (hη : |η| ≤ 1) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hqN : q ≤ N) :
    ‖∑ n ∈ Finset.range N, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        exo (n * η)‖ ≤ (825000 + 4) * Real.log N ^ 2 * (Real.sqrt N + Real.sqrt |η| * N) :=
  sharp_twisted_bound_explicit hGRH N η h16 hη q χ hχ hqN

/-- Explicit rational-shift bound near `a/q`. -/
example (hGRH : GRHH) {N q : ℕ} (a : ℤ) (β : ℝ) (h16 : 16 ≤ N) (hq : 0 < q) (hqN : q ^ 2 ≤ N)
    (ha : a.natAbs.Coprime q) (hβ : |β - a / q| ≤ 1 / (q * Real.sqrt N)) :
    ‖∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * TwistedGRHResidue.ex (n * β)‖ ≤
      (4 * 825000 + 10) * Real.log N ^ 2 *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) (q * N * |β - a / q|))) :=
  main_bound_explicit hGRH a β h16 hq hqN ha hβ

/-- Residue classes `n ≡ a (mod q)`, centred at `1/φ(q)` times the coprime sum. -/
example (hGRH : GRHH) := residue_twisted_bound_explicit hGRH

/-- Major arcs: the sum near `a/q` against the main term `μ(q)/φ(q) · Wm N √N η`. -/
example (hGRH : GRHH) := major_arc_explicit hGRH

/-- Every real `β`: Dirichlet approximation picks `q² ≤ N` and the explicit GRH bound follows. -/
example (hGRH : GRHH) := all_beta_bound_explicit hGRH

/-- Exponential weight `e^{-n/X}`, uniform in the truncation `M`. -/
example (hGRH : GRHH) := exp_twisted_bound_explicit hGRH

/-- The `N^ε` bound near a rational `a/q` with `q² ≤ N`, for all `n` and for primes only. -/
example (hGRH : GRHH) (ε : ℝ) (hε : 0 < ε) := eps_bound hGRH ε hε

/-- The desk statements use `Complex.exp (2 π i n β)`; it is `exo (n * β)`. -/
example (n : ℕ) (β : ℝ) :
    Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * β) * Complex.I) = exo (n * β) := by
  rw [exo_eq_ex]; exact TwistedGRHResidue.exp_eq_ex n β

/-- The explicit weight: `|S k| ≤ 50000` for the first three derivatives of the step. -/
example : ∀ k ≤ 3, ∀ x, |S k x| ≤ 50000 := S_bound

/-- `Kexp ≤ 825000`. -/
example : Kexp ≤ 825000 := Kexp_le

#print axioms TwistedGRH.twisted_prim_explicit
#print axioms TwistedGRH.sharp_twisted_bound_explicit
#print axioms TwistedGRH.residue_twisted_bound_explicit
#print axioms TwistedGRH.major_arc_explicit
#print axioms TwistedGRH.main_bound_explicit
#print axioms TwistedGRH.all_beta_bound_explicit
#print axioms TwistedGRH.exp_twisted_bound_explicit
#print axioms TwistedGRH.eps_bound

open MajorArcGRH in
/-- Major arcs: binary integral of two prime-only segment sums against `e(-mα)`. -/
example (hGRH : GRHH) {N Q : ℕ} (hN : 16 ≤ N) (hQ : 1 ≤ Q) (h2QN : 2 * Q ≤ N) (m : ℤ) :
    ‖(∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q),
          SPp 0 N α * SPp 0 N α * TwistedGRHResidue.ex (-((m : ℝ) * α))) -
      (rho 0 N 0 N m : ℂ) * ∑ q ∈ Finset.Icc 1 Q, mq q ^ 2 * cq q m‖ ≤
      24 * (Km + 1) * ((Q : ℝ) ^ 2 * Real.sqrt Q) * Real.sqrt N *
          (Real.log N ^ 2 * (Real.log N + 1)) +
        ∑ q ∈ Finset.Icc 1 Q, ‖mq q ^ 2 * cq q m‖ * ((q : ℝ) * N / (2 * Q)) :=
  major_arc_binary_prime hGRH hN hQ h2QN (Nat.zero_le N) le_rfl (Nat.zero_le N) le_rfl m

/-- The prime-only sum is the desk form `∑ θ(n) exp(2πi n α)`. -/
example (L U : ℕ) (α : ℝ) : MajorArcGRH.SPp L U α = ∑ n ∈ Finset.Ico L U,
    ((if n.Prime then Real.log n else 0 : ℝ) : ℂ) *
      Complex.exp (↑((2 : ℝ) * Real.pi * (n * α)) * Complex.I) := rfl

#print axioms MajorArcGRH.model_Ico
#print axioms MajorArcGRH.major_arc_integral
#print axioms MajorArcGRH.major_arc_integral_prime
#print axioms MajorArcGRH.singular_integral
#print axioms MajorArcGRH.major_arc_binary
#print axioms MajorArcGRH.major_arc_binary_prime

/-- The desk's literal arc set is `deskArcs n Q`. -/
example (n : ℕ) : {t : ℝ | ∃ (q : ℕ) (a : ℕ), 1 ≤ q ∧ q ≤ Nat.log 2 (n + 2) ^ 2 ∧ a ≤ q ∧
    a.Coprime q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ ((Nat.log 2 (n + 2) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))} =
    MajorArcGRH.deskArcs n (Nat.log 2 (n + 2) ^ 2) := rfl

open MajorArcGRH TwistedGRH in
/-- Desk form with sums over `k ≤ n` (`N = n + 1`) and radius `Q/(qn)` (`M = n`). -/
example (hGRH : GRHH) (n : ℕ) (hn : 16 ≤ n) (Q : ℕ) (hQ : 1 ≤ Q) (hQn : 2 * Q ^ 2 < n) (m : ℤ) :
    ‖(∫ t in (0 : ℝ)..1, (deskArcs n Q).indicator
        (fun t => SPp 0 (n + 1) t * SPp 0 (n + 1) t * TwistedGRHResidue.ex (-((m : ℝ) * t))) t) -
      (rho 0 (n + 1) 0 (n + 1) m : ℂ) * ∑ q ∈ Finset.Icc 1 Q, mq q ^ 2 * cq q m‖ ≤
      72 * (Km + 1) * ((Q : ℝ) ^ 2 * Real.sqrt Q) * Real.sqrt (n + 1 : ℕ) *
          (Real.log (n + 1 : ℕ) ^ 2 * (Real.log (n + 1 : ℕ) + 1)) +
        ∑ q ∈ Finset.Icc 1 Q, ‖mq q ^ 2 * cq q m‖ * ((q : ℝ) * n / (2 * Q)) :=
  major_arc_binary_prime_desk hGRH (by omega) hQ hQn (by omega) (by omega) (Nat.zero_le _) le_rfl
    (Nat.zero_le _) le_rfl m

#print axioms MajorArcGRH.integral_deskArcs
#print axioms MajorArcGRH.integral_deskArcs_compl
#print axioms MajorArcGRH.major_arc_binary_desk
#print axioms MajorArcGRH.major_arc_binary_prime_desk
#print axioms MajorArcGRH.major_arc_integral_prime_gen

open MajorArcGRH in
/-- Truncated singular series: positive for even `m` once `√Q > 21 · 3^{ω_Q(m)}`. -/
example (m : ℤ) (hm : Even m) (Q : ℕ) (hQ : 2 ≤ Q) :
    1 - 21 * 3 ^ omegaQ Q m / Real.sqrt Q ≤
      (∑ q ∈ Finset.Icc 1 Q, mq q ^ 2 * cq q m).re :=
  singular_series_lower m hm hQ

open MajorArcGRH TwistedGRH in
/-- Several shifts with nonnegative weights (for example the expansion of `G(α)^k e(-Nα)`). -/
example (hGRH : GRHH) {N Q : ℕ} (hN : 16 ≤ N) (hQ : 2 ≤ Q) (h2QN : 2 * Q ≤ N) (m : ℤ)
    (S : Finset ℤ) (w : ℤ → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s) (hev : ∀ s ∈ S, Even (m - s)) :
    ∑ s ∈ S, w s * (rho 0 N 0 N (m - s) : ℝ) * (1 - 21 * 3 ^ omegaQ Q (m - s) / Real.sqrt Q) -
      ((∑ s ∈ S, w s) * (24 * (Km + 1) * ((Q : ℝ) ^ 2 * Real.sqrt Q) * Real.sqrt N *
          (Real.log N ^ 2 * (Real.log N + 1))) +
        ∑ s ∈ S, w s * ∑ q ∈ Finset.Icc 1 Q, ‖mq q ^ 2 * cq q (m - s)‖ * ((q : ℝ) * N / (2 * Q))) ≤
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad N Q q)..((a : ℝ) / q + rad N Q q),
          SPp 0 N α * SPp 0 N α *
            ∑ s ∈ S, (w s : ℂ) * TwistedGRHResidue.ex (-(((m - s : ℤ) : ℝ) * α))).re :=
  major_arc_shifts_lower_prime hGRH hN hQ h2QN (Nat.zero_le N) le_rfl (Nat.zero_le N) le_rfl
    m S w hw hev

#print axioms MajorArcGRH.cq_eq_rr
#print axioms MajorArcGRH.singular_series_lower
#print axioms MajorArcGRH.major_arc_lower_prime
#print axioms MajorArcGRH.major_arc_shifts_prime
#print axioms MajorArcGRH.major_arc_shifts_prime_desk
#print axioms MajorArcGRH.major_arc_shifts_lower_prime
#print axioms MajorArcGRH.major_arc_shifts_lower_prime_desk

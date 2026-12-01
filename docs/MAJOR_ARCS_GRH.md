# Major arcs under GRH (`MajorArcGRH`)

Files: `lean/TwistedPrimeSumGRH/MajorArcGRH.lean` (about 60 KB, 1,050 lines) and `lean/TwistedPrimeSumGRH/MajorArcDesk.lean` (about 32 KB, the desk form; see below). It imports `TwistedPrimeSumGRH.TwistedPrimeSumGRH` and builds in about 70 s once that module is built. Every theorem uses only `[propext, Classical.choice, Quot.sound]`.

GRH is the hypothesis `hGRH : TwistedGRH.GRHH`, which has the shape of `DirichletLNonvanishingRightOfHalf`. With `import Main`, pass `LFunction_ne_zero_of_half_lt_re`.

The module turns the pointwise major-arc estimate `TwistedGRH.major_arc_explicit` into statements about integrals over the major arcs, the step every circle-method argument needs.

## Notation

| Lean | Meaning |
|---|---|
| `ex t` | e(t) = exp(2πit) (`TwistedGRHResidue.ex`) |
| `SP L U α` | Σ_{L≤n<U} Λ(n) e(nα) |
| `SPp L U α` | Σ_{L≤n<U} θ(n) e(nα), with θ(n) = log n for primes and 0 otherwise; definitionally the desk form `∑ (if n.Prime then log n else 0) * exp(2πi n α)` |
| `TI L U η` | Σ_{L≤n<U} e(nη), the model on an arc |
| `mq q` | μ(q)/φ(q) |
| `cq q m` | Σ_{a<q, (a,q)=1} e(−ma/q), a Ramanujan sum |
| `rad N Q q` | Q/(qN), the arc radius |
| `rho L₁ U₁ L₂ U₂ m` | #{(n₁, n₂) ∈ [L₁,U₁) × [L₂,U₂) : n₁ + n₂ = m} |
| `Km` | 825012 |

The major arcs are |α − a/q| ≤ Q/(qN) with 1 ≤ q ≤ Q and 0 ≤ a < q coprime to q (for q = 1 this is the arc around 0). Sums over arcs are written as `∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q), ∫ α in (a/q − rad N Q q)..(a/q + rad N Q q), …`.

## Theorems

Hypotheses common to all: `16 ≤ N`; segments `L ≤ U ≤ N`.

| Theorem | Extra hypotheses | Statement |
|---|---|---|
| `model_Ico` | \|η\| ≤ 1, 1 ≤ q ≤ N, (a, q) = 1 | ‖SP L U (a/q + η) − μ(q)/φ(q)·TI L U η‖ ≤ 2·Km·(√q + 2)·log²N·(√N + √\|η\|·N) |
| `major_arc_integral` | Q ≤ N, ‖Φ α‖ ≤ B for all α | ‖Σ_arcs ∫ (SP₁ SP₂ − (μ/φ)²·TI₁ TI₂(α − a/q))·Φ‖ ≤ 24·Km·B·Q²√Q·√N·log²N·(log N + 1) |
| `major_arc_integral_prime` | same | the same for `SPp`, with Km + 1 |
| `singular_integral` | 0 < r ≤ 1/2 | ‖∫_{−r}^{r} TI₁ TI₂ e(−mη) dη − ρ(m)‖ ≤ 1/(2r) |
| `major_arc_binary` | 1 ≤ Q, 2Q ≤ N, m ∈ ℤ | ‖Σ_arcs ∫ SP₁ SP₂ e(−mα) − ρ(m)·Σ_{q≤Q} (μ/φ)²·c_q(m)‖ ≤ 24·Km·Q²√Q·√N·log²N·(log N + 1) + Σ_{q≤Q} ‖(μ/φ)²·c_q(m)‖·qN/(2Q) |
| `major_arc_binary_prime` | same | the same for `SPp`, with Km + 1 |
| `binary_of` | any continuous F₁, F₂ and an arc-error bound E | passes from E to the binary main term |

Helpers you may want:
- `Wm_eq_integral` writes `TwistedGRH.Wm` as ∫_{3/2}^{N} w(t) e(ηt) dt.
- `norm_Wm_sub_TI` gives ‖Wm − TI 0 N η‖ ≤ 2 + H + 2π|η|N.
- `norm_TI_le_inv` gives ‖TI L U η‖ ≤ 1/(2|η|) for 0 < |η| ≤ 1/2.
- `integral_ex_int` is orthogonality on [−1/2, 1/2].
- `arc_model_shift` moves an arc integral to the origin.
- `arc_sum_bound` turns a pointwise bound on the arcs into a bound for the sum of arc integrals.
- `norm_SP_sub_SPp` gives ‖SP − SPp‖ ≤ 2√N log N.

## How to use it

1. **Any integrand that is bounded on the arcs.** For example, S(α)² G(α)^k e(−Nα) with a lacunary sum G: take Φ = G^k·e(−N·), B = (sup ‖G‖)^k, and apply `major_arc_integral_prime`. The error is O(B·Q^{5/2}√N log³N), which is o(N/log²N) for Q ≤ N^{1/5−δ}.
2. **Binary problems.** `major_arc_binary_prime` gives the main term ρ(m)·Σ_{q≤Q} μ(q)²c_q(m)/φ(q)², which is the truncated singular series times the number of representations by integers.
   - The second error term comes from the tail of the singular integral.
   - For squarefree q, |c_q(m)| = φ((q, m)), so that term is about (N/Q)·τ(m)·log Q, and it is small when Q is a small power of N.
3. **Translating to desk statements.** `SPp L U α` is the desk sum `∑ θ(x) e(xα)` by `rfl`. For the desk's ∫₀¹ 1_𝔐 form, use `MajorArcDesk` (next section).

## Desk form (`MajorArcDesk`)

Desk statements integrate over [0, 1] against the indicator of {t | ∃ q a, 1 ≤ q ≤ Q, a ≤ q, (a, q) = 1, |t − a/q| ≤ Q/(qn)}. That set is `deskArcs n Q` by `rfl` (see `Examples.lean`, which checks it for Q = (Nat.log 2 (n+2))²). Their sums often run over k ≤ n or k < n + 3. So this file separates the arc radius denominator M from the length bound N, with M ≤ N ≤ 2M.

| Theorem | Hypotheses | Statement |
|---|---|---|
| `integral_deskArcs` | f continuous and 1-periodic, 1 ≤ Q, 2Q² < M | ∫₀¹ 1_{deskArcs M Q} f = Σ_{q≤Q} Σ_{a<q, (a,q)=1} ∫_{a/q−Q/(qM)}^{a/q+Q/(qM)} f |
| `integral_deskArcs_compl` | same | ∫₀¹ 1_{deskArcsᶜ} f = ∫₀¹ f − the arc sum |
| `deskArcs_disjoint` | 2Q² < M | a point on two arcs forces the same (q, a) |
| `major_arc_integral_gen`, `_prime_gen` | Q ≤ M ≤ N ≤ 2M, ‖Φ‖ ≤ B | as `major_arc_integral` with radius Q/(qM), constant 72·Km (72·(Km + 1) for θ) |
| `major_arc_binary_desk`, `_prime_desk` | 16 ≤ N, 1 ≤ Q, 2Q² < M ≤ N ≤ 2M | ‖∫₀¹ 1_{deskArcs M Q} S₁S₂ e(−m·) − ρ(m)·Σ_{q≤Q} (μ/φ)²c_q(m)‖ ≤ 72·Km·Q²√Q·√N·log²N·(log N + 1) + Σ_q ‖(μ/φ)²c_q(m)‖·qM/(2Q) |

- The disjointness comes from Farey spacing (`farey_sep`): distinct reduced fractions are at least 1/(qq') apart, and 2Q² < M makes the radii sum smaller than that.
- The desk arcs at a = 0 and a = 1 (q = 1) meet [0, 1] in [0, r] and [1 − r, 1]. Periodicity folds them into the arc around 0.
- With Q = (log₂(n+2))², the condition 2Q² < n holds for every large n.
- The arc-measure bound vol([0,1] ∩ arcs n) ≤ 4Q²/n is already on desk main as `Conjectures.Goldbach.BulkCountEquivalence.arcs_volume`.

## Limitations

- The ∫₀¹ 1_𝔐 form needs 2Q² < M, the condition for disjoint arcs.
- The main term keeps the truncated singular series Σ_{q≤Q} μ²c_q/φ² as it is. Comparing it with the full singular series is elementary and is left to the user; several verified desk modules already contain such identities.
- The constants are crude, like those of `TwistedPrimeSumGRH`.

## Build

```bash
cd <goldbach-proofs>/lean
lake env lean --root=<toolkit>/lean -o <out>/TwistedPrimeSumGRH/TwistedPrimeSumGRH.olean <toolkit>/lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean
lake env bash -c 'LEAN_PATH=$LEAN_PATH:<out> lean --root=<toolkit>/lean -o <out>/TwistedPrimeSumGRH/MajorArcGRH.olean <toolkit>/lean/TwistedPrimeSumGRH/MajorArcGRH.lean'
```

Build `MajorArcDesk.lean` the same way after `MajorArcGRH.lean`. For a desk delivery file, append the bodies of `MajorArcGRH.lean` and `MajorArcDesk.lean`, without their import lines, to `TwistedPrimeSumGRH.lean`. The concatenation (about 435 KB) passes `local_check_proof`.

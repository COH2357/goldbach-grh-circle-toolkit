# Twisted prime sums under GRH: a verified toolkit

**中文摘要：** 本模块在 GRH 下（假设 `GRHH`，与 `DirichletLNonvanishingRightOfHalf` 同形，生产环境传入 `Main` 的 `LFunction_ne_zero_of_half_lt_re`）形式化证明了：
- 扭曲素数和 Σ χ(n)Λ(n)e(nη) ≪ log²N·(√N + √|η|·N)，包括光滑权、锐截断与剩余类三种形式；
- 有理点 a/q + η 附近的 ‖Σ_{n<N} Λ(n)e(nβ)‖ ≪ log²N·N/√max(q, qN|β−a/q|)；
- 上式的 N^ε 版与仅素数版。

模块只依赖 Mathlib 与社区模块 `Conjectures.Goldbach.GmSmoothedExplicitFormula`（闭包 2 个模块），无 `sorry`，公理仅 `[propext, Classical.choice, Quot.sound]`。

## 1. What you get

File: `lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean` (about 340 KB, 6,250 lines; builds in about 2 minutes on one machine).
- Imports: `Mathlib` and `Conjectures.Goldbach.GmSmoothedExplicitFormula`, which pulls in `GmSmoothingKernelMellin`. The community closure is 2 modules.
- Namespaces: `TwistedGRH` (main) and `TwistedGRHResidue` (residue and character toolkit).
- Axioms: `[propext, Classical.choice, Quot.sound]` for every public theorem.
- Usage examples: `lean/TwistedPrimeSumGRH/Examples.lean`.

GRH is the hypothesis `TwistedGRH.GRHH`:

```text
∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
  1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0
```

This is definitionally `DirichletLNonvanishingRightOfHalf`. In a desk proof, `import Main` and pass `LFunction_ne_zero_of_half_lt_re` (or `import New.Main` and pass `New.grh`; see `docs/GRH_EXPLICIT_BOUNDS.md`).

Notation:
- `exo t = Complex.exp (2πi t)`. `TwistedGRHResidue.exp_eq_ex` converts the desk form `Complex.exp (↑(2 * π * ↑n * β) * I)`.
- `wt N H t = S 0 (2t − 3) · S 0 ((N − t)/H)`, where `S 0` is the explicit C⁴ step S 0 x = (1/120) Σ_{j≤5} (−1)ʲ C(5, j)·(5x − j)₊⁵ (the integrated cardinal B-spline of degree 4). It is 0 for t ≤ 3/2 and for t ≥ N, 1 on [2, N − H], takes values in [0, 1], and its first three derivatives satisfy |S k| ≤ 50000 (`S_bound`). Earlier versions used `Real.smoothTransition`; the spline makes every constant explicit.
- `Wm N H η = ∫ wt(t) e(ηt) dt` is the main term for the trivial character. Its bounds are `norm_Wm_le` (≤ 2N) and `norm_Wm_le_inv` (≤ 1/|η|).

## 2. Statements (pick by the shape of your sum)

| Your sum | Theorem | Bound | Conditions |
|---|---|---|---|
| Σ_{n<M} χ(n)Λ(n)wt(n)e(nη), χ **primitive** mod q | `twisted_prim` | `K·log²N·(√N + √\|η\|·N)` after subtracting `[q = 1]·Wm` | N ≥ 16 real, 1 ≤ H, 2 + H ≤ N, \|η\| ≤ 1, q ≤ N, M ≥ N |
| same, any χ ≠ 1 mod q | `char_bound_all` | the same `+ (log q/log 2)·log N` | N : ℕ, other conditions as above. Takes `TP K` from `exists_TP` |
| Σ_{n<N} χ(n)Λ(n)e(nη), **sharp cutoff**, χ ≠ 1 | `sharp_twisted_bound` | `K·log²N·(√N + √\|η\|·N)` | N ≥ 16, \|η\| ≤ 1, q ≤ N |
| Σ_{n<N, n≡a (q)} Λ(n)e(nη) − (1/φ(q))·Σ_{n<N, (n,q)=1} Λ(n)e(nη) | `residue_twisted_bound` | `K·log²N·(√N + √\|η\|·N)` | a a unit mod q, q ≤ N, N ≥ 16, \|η\| ≤ 1 |
| Σ_{n<N} Λ(n)e(nβ) near a/q | `main_bound` | `(4K + 10)·log²N·N/√max(q, qN\|β − a/q\|)` | N ≥ 16, q² ≤ N, gcd(a, q) = 1, \|β − a/q\| ≤ 1/(q√N) |
| the same, in N^ε form, and 2‖Σ_{p<N} log p·e(pβ)‖ | `eps_bound` | `N^ε·N/√max(…)` | same, N ≥ N₀(ε) |
| **major arcs**: Σ_{n<N} Λ(n)e(n(a/q + η)) − (μ(q)/φ(q))·Wm(N, √N, η) | `major_arc` | `K·(√q + 2)·log²N·(√N + √\|η\|·N)` | N ≥ 16, \|η\| ≤ 1, 1 ≤ q ≤ N, gcd(a, q) = 1 |
| the same with weight `wt N H`, main term Wm(N, H, η) | `major_arc_smooth` | `(K + 2)(√q + 2)·log²N·(√N + √\|η\|·N)` | as for `twisted_prim`. Takes `TP K` |
| Σ_{n<N} Λ(n)e(nβ) for **every real β** | `all_beta_bound` | gives q² ≤ N, gcd(a, q) = 1, \|β − a/q\| ≤ 1/(q√N) and `C·log²N·N/√max(q, qN\|β − a/q\|)` | N ≥ 16 |
| Σ_{n<M} χ(n)Λ(n)e^{−n/X}e(nη), **exponential weight**, χ ≠ 1, any truncation M | `exp_twisted_bound` | `C·(log²X·(√X + √\|η\|·X) + q·log X)` | X ≥ 16, \|η\| ≤ 1, any q |

**Explicit constants.** `twisted_prim_explicit : TP 825000`, so K = 825000 in the table above. Each theorem has an `_explicit` version with the constant written out:

| Theorem | Constant |
|---|---|
| `twisted_prim_explicit` | 825000 |
| `sharp_twisted_bound_explicit`, `residue_twisted_bound_explicit` | 825000 + 4 |
| `major_arc_explicit` | (825000 + 4)·(√q + 2) |
| `main_bound_explicit`, `all_beta_bound_explicit` | 4·825000 + 10 |
| `exp_twisted_bound_explicit` | 2·1921·(8·(825000 + 4) + 34) ≈ 2.54·10¹⁰ |

The `∃ K` versions remain, and every `_of` version takes any K with `TP K`. Constants are crude: they are tuned for a short proof, not for size. To get N^ε statements, absorb `C·log²N` with `TwistedGRHResidue.log_sq_absorb_gen`.

## 3. Recipes

**A. Desk statement with Complex.exp and the N^ε target.** This is how the 10 vaughan cuts in #6728 were done.
1. `intro ε hε; obtain ⟨N0, hN0⟩ := eps_bound hGRH ε hε`.
2. `refine ⟨N0, fun N q hN … => ?_⟩`, then `simp only [TwistedGRHResidue.exp_eq_ex]`.
3. Apply `(hN0 N q hN a β hq hqN hcop hβ).1` (all n) or `.2` (primes only), and rewrite `max` with `max_eq_right` if your denominator is the second argument.
4. For statements wrapped in `have x1 := fun …;`, run `dsimp only` first.

**B. Residue class sums (Packet B style, as in #7133).** `residue_twisted_bound` gives the sharp-cutoff class sum against its coprime mean. For the main term, apply `twisted_prim` with q = 1 (the trivial character mod 1 is primitive: `DirichletCharacter.isPrimitive_one_level_one`) and subtract the non-coprime part with `TwistedGRHResidue.nonunit_part_le`. See `mean_part` for exactly this.

**C. Another weight, for example e^{−n/X}.** `exp_twisted_bound` covers e^{−n/X} directly. The bound is uniform in the truncation M, so the infinite sum follows by passing to the limit.

The proof gives a template for other weights:
- split [0, M) into blocks of length ⌈X⌉ (`sum_range_blocks`);
- on each block, apply summation by parts with a nonincreasing nonnegative weight (`abel_antitone`), whose bound is w(0)·max‖initial-segment sum‖;
- bound the initial-segment sums for every cutoff (`partial_twisted_le`, from `sharp_twisted_bound`, with a trivial bound below max(16, q));
- scale the block bound by (j + 1)³ (`scale_bound`) and sum against e^{−j} (`exp_cube_sum_le`).

Any weight that is nonincreasing on each block and decays at least as fast as e^{−j} on block j works the same way.

**E. Major and minor arcs.**
- On a major arc a/q + η, `major_arc` gives the asymptotic with main term (μ(q)/φ(q))·Wm(N, √N, η), where ‖Wm‖ ≤ min(2N, 1/|η|) (`norm_Wm_le`, `norm_Wm_le_inv`).
- For a minor-arc bound at an arbitrary β, `all_beta_bound` runs Dirichlet's approximation with denominators up to √N and then applies `main_bound`. It returns the q and a it used, so callers can split into cases on q (or on qN|β − a/q|) being large.

**D. Characters of modulus above N.** These are not covered: every theorem needs q ≤ N. The large-modulus GRH bound in the #6728 gist (`GRHLargeModulus_template.lean`, q ≤ x, no twist) is the closest tool.

## 4. How it is proved (for adapting it)

| Step | Lemma |
|---|---|
| van der Corput first and second derivative tests, with amplitude and phase via `HasDerivAt` | `vdc_first`, `vdc_second`, `vdc_second_neg` |
| per-zero oscillatory integral ∫A(s)e^{i(γs + c eˢ)} ds: 21√N/\|γ\|, plus 32/√\|c\| near the stationary phase | `Iosc_bound` |
| Laplace transform of h(s) = wt(eˢ)cos(c eˢ − θ) on Re z = ½ in terms of `Iosc` | `laplace_hth` |
| cubic decay via three derivatives | `norm_laplace_hth_cubic` |
| sum over critical zeros by height windows | `crit_sum_le`, `exists_window_count`, `sum_Gw_le` |
| explicit formula plus trivial zeros | `char_twist_bound` (uses `GoldbachR581.mangoldtSum_eq_full_zero_sums`) |
| simplification to K log²N(√N + √\|c\|N) | `bound_simplify`, `twisted_prim` |
| sharp cutoff vs smooth weight: (H + 1) log N | `sharp_smooth` |
| non-primitive χ via `χ.primitiveCharacter`: ω(q) log N | `prim_diff` |
| residue decomposition with complex weights; Parseval; Ramanujan sums | `decomp`, `TwistedGRHResidue.mean_bound`, `ramanujan_units_norm_le_one` |
| numerics for the rational shift | `final_numeric`, `main_bound` |
| deviation from the residue mean, and the decomposition with the main term μ(q)/φ(q)·(coprime sum) | `mean_dev_bound`, `decomp_main` |
| the coprime sum against Wm (trivial character mod 1) | `mean_part_diff` |
| major arcs, smooth then sharp | `major_arc_smooth`, `major_arc` |
| Dirichlet approximation, then the reduced fraction `Rat.num / Rat.den` | `all_beta_bound` |
| summation by parts with a nonincreasing weight; block splitting; series bound | `abel_antitone`, `sum_range_blocks`, `scale_bound`, `exp_cube_sum_le`, `exp_twisted_bound` |
| explicit weight: truncated powers, B-spline positivity, derivative bound 50000 | `tpow`, `hasDerivAt_tpow`, `M5_nonneg`, `S_bound` |
| C³ integration by parts and the cubic-decay hypothesis of the explicit formula | `laplace_deriv_of_hasDerivAt`, `laplace_hd3_eq`, `hth_cubic_decay` |
| explicit ζ zero count below height 2 (Jensen via `criticalLine_window_order_le`, ‖(s − 1)ζ(s)‖ ≤ ‖s‖ + 16‖s − 1‖‖s‖) | `zeta1_norm_bound`, `zeta_small_window_order_le`, `window_count` |
| explicit constant | `char_twist_bound_of`, `twisted_prim_of`, `Kexp_le`, `TP_mono`, `twisted_prim_explicit` |

## 5. Engineering notes

- **Desk guard.** The file passes `local_check_proof`: no quotes, no `%` after an identifier character, no line starting with `add_`, only `set_option maxHeartbeats N in`. It also avoids forbidden words in comments. Keep it that way if you copy it into a task file.
- **Desk files are single-file.** Paste the module body under your task's imports, rename the namespaces if two copies could meet, and end with the task theorem. Our task files were about 250 KB and compiled in about 30 s locally.
- **Kernel replay.** The closure is just Mathlib, `GmSmoothedExplicitFormula`, `GmSmoothingKernelMellin` and the GRH package. GRH-lane submissions have 75 minutes of replay.
- **Elaboration gotcha.** Write `fun n : ℕ => ((n : ℕ) : ZMod q) = a` in filters over `Finset.range N`. With `fun n => (n : ZMod q) = a`, Lean elaborates `n : ZMod q`.

## 6. Limitations

- The explicit constant (825000) is crude.
- Moduli above N are not covered.
- The weights proved are the compact smooth weight, the sharp cutoff and e^{−n/X} (finite truncations, uniformly). Other weights follow recipe C.
- It gives pointwise GRH strength only. It does not reach Type II problems at q ~ √N (#7133 CORE), BV beyond level ½, or exceptional-set exponents below ½. Those are beyond pointwise GRH.

Provenance: written for the 10 vaughan cuts listed in Discussion #6728 (statements in #7167); the residue and character toolkit started as the general-modulus template in the same gist. Prepared with Claude Code. License: Apache-2.0, matching the host repository.

---
name: twisted-prime-sums
description: Use when a Lean 4 / Mathlib proof (goldbach-proofs desk or similar) needs a GRH bound for prime sums twisted by a Dirichlet character and an additive phase, e.g. ∑ χ(n)Λ(n)e(nη), residue-class sums ∑_{n≡a (q)} Λ(n)e(nη), ∑_{n<N} Λ(n)e(nβ) near a rational a/q, or integrals over the major arcs (∫_𝔐 S(α)² Φ(α), the binary main term ρ(m)·Σ μ²c_q/φ²) (minor/major arc bounds, vaughan-bilinear cuts, Packet-B style circle-method assemblies). Gives the verified module TwistedPrimeSumGRH, which theorem to pick, how to discharge GRH with `import Main`, and the pitfalls.
---

# Twisted prime sums under GRH (verified module)

## When to use

Use this skill when the target, or a lemma you need, is a pointwise GRH estimate of one of these shapes, with modulus q ≤ N and |η| ≤ 1:
- Σ_{n<N} χ(n)Λ(n)e(nη) ≪ log²N·(√N + √|η|·N), for χ ≠ 1;
- the same with a smooth compact weight, for χ primitive, including the main term for χ trivial;
- Σ_{n<N, n≡a (q)} Λ(n)e(nη) minus (1/φ(q))·Σ_{n<N, (n,q)=1} Λ(n)e(nη);
- Σ_{n<N} Λ(n)e(nβ) ≪ log²N·N/√max(q, qN|β − a/q|) for q² ≤ N and |β − a/q| ≤ 1/(q√N), plus the N^ε and prime-only forms.

Do not use it for:
- moduli above N;
- averages over q beyond √N (Bombieri–Vinogradov level > ½);
- Type II sums at q ~ √N;
- exceptional-set exponents below ½.

Pointwise GRH cannot give those; say so instead of retrying.

## Files

- `lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean`: the module. Namespaces `TwistedGRH` and `TwistedGRHResidue`.
- `lean/TwistedPrimeSumGRH/Examples.lean`: compiled usage examples.
- `docs/TWISTED_PRIME_SUMS.md`: the full guide.
- `docs/twisted_prime_sums_api.json`: machine-readable signatures.
- `lean/TwistedPrimeSumGRH/MajorArcGRH.lean`, `MajorArcDesk.lean`, `MajorArcSingular.lean` and `docs/MAJOR_ARCS_GRH.md`: integrals over the major arcs, including the desk's ∫₀¹ form (namespace `MajorArcGRH`).

The imports are `Mathlib` and `Conjectures.Goldbach.GmSmoothedExplicitFormula`; the module must be compiled inside a goldbach-proofs `lean/` project. Every theorem uses only `[propext, Classical.choice, Quot.sound]`.

## Choosing the theorem

1. Sharp cutoff, χ ≠ 1: `TwistedGRH.sharp_twisted_bound hGRH`.
2. Residue class centred at its coprime mean: `TwistedGRH.residue_twisted_bound hGRH`.
3. Smooth weight `wt N H`, χ primitive, with main term `Wm`: `TwistedGRH.twisted_prim hGRH`. Bound the main term with `norm_Wm_le` (≤ 2N) and `norm_Wm_le_inv` (≤ 1/|η|).
4. Smooth weight, any χ ≠ 1: `obtain ⟨K, hK, hb⟩ := TwistedGRH.exists_TP hGRH`, then `TwistedGRH.char_bound_all hb …`.
5. Near a rational: `TwistedGRH.main_bound hK hb a β …`. For the N^ε form, `TwistedGRH.eps_bound hGRH ε hε` gives `.1` (all n) and `.2` (primes, factor 2).
6. Major arcs with the main term, μ(q)/φ(q)·Wm(N, √N, η) at a/q + η: `TwistedGRH.major_arc hGRH`. With the smooth weight, use `TwistedGRH.major_arc_smooth`.
7. An arbitrary real β (minor-arc style): `TwistedGRH.all_beta_bound hGRH` returns q, a with q² ≤ N, gcd(a, q) = 1 and |β − a/q| ≤ 1/(q√N), together with the bound.
8. Exponential weight e^{−n/X}, χ ≠ 1, any truncation: `TwistedGRH.exp_twisted_bound hGRH`. The bound is C(log²X(√X + √|η|X) + q log X).
9. Integrals over the major arcs (`MajorArcGRH`, arcs |α − a/q| ≤ Q/(qN), q ≤ Q, 0 ≤ a < q coprime). Use θ-weighted sums `SPp L U α` (the desk form, by `rfl`) or Λ-weighted sums `SP`.
   - Replacing S₁S₂ by the model (μ(q)/φ(q))²·T₁T₂ against any bounded weight Φ: `major_arc_integral_prime hGRH hN hQN h₁ hU₁ h₂ hU₂ Φ hB`. The error is 24(Km + 1)·B·Q²√Q·√N·log²N(log N + 1).
   - The binary main term ρ(m)·Σ_{q≤Q} (μ/φ)²c_q(m): `major_arc_binary_prime` (needs 2Q ≤ N).
   - The pointwise model on one arc: `model_Ico`. The singular integral alone: `singular_integral`.
   - The desk's ∫₀¹ 1_arcs form (arcs with a ≤ q, radius Q/(qn); `deskArcs n Q` by `rfl`): `integral_deskArcs` (needs 2Q² < n), and `major_arc_binary_prime_desk` in `MajorArcDesk.lean`, which allows sums up to N with n ≤ N ≤ 2n.
   - Several shifts (Φ = Σ w_s e(−(m−s)α), for example G^k·e(−Nα)) and a lower bound: `major_arc_shifts_prime`, `major_arc_shifts_lower_prime` (and `_desk`), with the truncated singular series ≥ 1 − 21·3^{ω_Q(m)}/√Q for even m (`singular_series_lower`), in `MajorArcSingular.lean`.

Every result has an `_explicit` version with a numeric constant (`twisted_prim_explicit : TP 825000`; sharp and residue bounds `825000 + 4`; `main_bound_explicit` `4·825000 + 10`), an `∃ K` version, and an `_of` version taking any `K` with `TP K`. Prefer `_explicit` when a threshold must be numeric.

## Discharging GRH

- In a desk task file: `import Main` and pass `LFunction_ne_zero_of_half_lt_re`, or `import New.Main` and pass `New.grh` (recommended in `docs/GRH_EXPLICIT_BOUNDS.md`). `GRHH` unfolds to `DirichletLNonvanishingRightOfHalf`, so no conversion is needed.
- For local testing without the GRH package: take `(hGRH : TwistedGRH.GRHH)` as a hypothesis. A twin importing `ResearchSupport.GRHSource.Statements` and taking `DirichletLNonvanishingRightOfHalf` also works.

## Recipe for a desk statement (N^ε target)

```text
intro ε hε
obtain ⟨N0, hN0⟩ := TwistedGRH.eps_bound LFunction_ne_zero_of_half_lt_re ε hε
refine ⟨N0, fun N q hN _ a β hq hqN hcop hβ => ?_⟩   -- match the statement's binder order
simp only [TwistedGRHResidue.exp_eq_ex]                -- Complex.exp (2πinβ) ↦ ex (n*β)
exact (hN0 N q hN a β hq hqN hcop hβ).1                -- .2 for prime-only sums
```

- If the statement starts with `have x1 := fun …;`, put `dsimp only` first.
- If the denominator is √(qN|β − a/q|) under a hypothesis q < qN|…|, rewrite with `max_eq_right`.

## Pitfalls

- **Desk guard:**
  - no `"` anywhere;
  - no `x%y`;
  - no line starting with `add_` (join it to the previous line or prefix `exact`);
  - only `set_option maxHeartbeats N in`;
  - none of the words Lean, IO, System, Meta, Elab, partial, axiom, native, macro, syntax, notation, attribute, or import after the header, even in comments.

  Run `local_check_proof` from `tools/goldbach.py` before submitting.
- **Filters over `Finset.range N`:** write `fun n : ℕ => ((n : ℕ) : ZMod q) = a`. Otherwise `n` elaborates as `ZMod q`.
- **Two copies of the module:** if your file already contains the GenQ or BigQ templates, rename one namespace pair.
- **Constants:** K = 825000 is explicit but crude. Numerical thresholds such as "for x ≥ 10¹²" are reachable only when log² factors times about 10⁶ fit under the target; check the arithmetic first.
- **Weights:** the sharp cutoff, `wt` and e^{−n/X} are covered. For another nonincreasing weight, copy the block-and-summation-by-parts template in `exp_twisted_bound` (guide, recipe C).
- **Guard words in comments:** besides the list above, `prefix` and `partial` are refused even inside docstrings.

## Verification checklist

1. Run `lake env lean` on your file with no errors, and `#print axioms` on the final theorem showing only the three standard axioms (use a twin with GRH as a hypothesis if `Main` is not built locally).
2. The statement hash matches the task id: `L-goldbach-cut-` + sha256(`goldbach\n` + statement)[:24].
3. The guard passes.

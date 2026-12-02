import argparse
import math
import numpy as np
import sys
from pathlib import Path; sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_pointwise_k5_k6_boost as base

# --- point set / engine -----------------------------------------------------
# Sampling the K=6 majorant (base.sample_4d_body) plus the Markov witnesses is the
# expensive part of this script, so build_engine() does it instead of import time:
# importing this module has to stay cheap so that tests and other tools can import
# it without paying for a full run.
rho_grh = 0.5001 * math.log(2)

z0 = z1 = G = Gt = None
F0 = F1 = Fall = Ftil = None
holdout: list = []


def build_engine():
    """Sample the K=6 majorant and collect the Fourier spectra of base's engine.

    Sets the module-level z0/z1/G/Gt point vectors, the holdout witness list and the
    F0/F1/Fall/Ftil spectra read by test_c1().
    """
    global z0, z1, G, Gt, F0, F1, Fall, Ftil, holdout
    # Sample the K=6 majorant with quartic squared and zero-diagonal Re bases.
    # The origin obstruction and the six adjacent-digit witnesses are derived in
    # research_handoff/reports/grh_subpolynomial_linnik_six_breakthrough.md.
    z0, z1 = base.sample_4d_body(rho_grh)
    # Uniform adjacent base-4 digits give one zero coordinate and one vertex.
    # The omitted tail of the radius product is bounded by pi^2 * 16^-17 / 60.
    radius = 0.5 * math.prod(math.cos(math.pi / 4**j) for j in range(1, 18))
    vertices = radius * np.exp(1j * np.pi * np.array([1, 3, 5]) / 3)
    zeros = np.zeros(3, dtype=complex)
    z0 = np.concatenate([z0, vertices, zeros])
    z1 = np.concatenate([z1, zeros, vertices])

    holdout = markov_points([[4, 0, 1, 3], [8, 0, 0, 0], [0, 0, 0, 8], [7, 0, 0, 1]],
                            [56, 0, 7, 32])
    holdout += markov_points([[5, 10, 1, 0], [12, 4, 0, 0], [14, 2, 0, 0], [5, 8, 2, 1]],
                             [32, 27, 2, 0])
    check_z0, check_z1 = zip(*holdout)
    z0 = np.concatenate([z0, check_z0])
    z1 = np.concatenate([z1, check_z1])
    G = z0 + z1
    Gt = z0 - z1

    # With the PR #96 base module (build_engine) the spectra are not built at import.
    if hasattr(base, "build_engine"):
        base.build_engine()
    F0, F1, Fall, Ftil = base.F0, base.F1, base.Fall, base.Ftil


# These stationary base-4 digit chains test the fitted candidate on points
# outside the optimization grid. Counts in each row have a common denominator.
def markov_points(counts, stationary):
    denominator = sum(counts[0])
    total = sum(stationary)
    assert all(sum(row) == denominator for row in counts)
    assert all(sum(stationary[i] * counts[i][j] for i in range(4)) ==
               denominator * stationary[j] for j in range(4))
    # The entropy rate exceeds log(2), checked with exact integers.
    assert denominator ** (total * denominator) > 2 ** (total * denominator) * math.prod(
        count ** (weight * count) for weight, row in zip(stationary, counts) for count in row)
    transition = np.array(counts) / denominator
    digits = np.arange(4)

    def coordinate(k):
        tail = np.ones(4, dtype=complex)
        for j in range(20, 1, -1):
            tail = transition @ (np.exp(2j * np.pi * k * digits / 4**j) * tail)
        return np.dot(stationary, np.exp(2j * np.pi * k * digits / 4) * tail) / (2 * total)

    x, y = coordinate(2), coordinate(1)
    return [(x, y), (y, x), (x.conjugate(), y.conjugate()), (y.conjugate(), x.conjugate())]


def test_c1(C1_val, label, *, fit_markov=False):
    def squared_basis(name, values, spectrum, positive_spectrum=None):
        full = base.spec_val(np.abs(spectrum)**2)
        pos = full if positive_spectrum is None else base.spec_val(positive_spectrum)
        return (name, np.abs(values)**2, 0.0, pos, full)

    # Gt² = (G0² + G1²) - 2G0G1. In |Gt²|² the same-sign products
    # enter the upper sieve; the full signed spectrum enters the major-arc subtraction.
    gt_positive = np.abs(F0**2 + F1**2)**2 + np.abs(2*F0*F1)**2
    basis_L2 = [
        squared_basis("|G^2|^2", G**2, Fall**2),
        squared_basis("|G0^2|^2", z0**2, F0**2),
        squared_basis("|G0G1|^2", z0*z1, F0*F1),
        squared_basis("|G1^2|^2", z1**2, F1**2),
        squared_basis("|Gt^2|^2", Gt**2, Ftil**2, gt_positive),
    ]
    # Nonnegative Fourier coefficients and positive shifts give zero diagonal.
    basis_Re = [
        ("Re(G0^4)",   np.real(z0**4),     base.spec_val(F0**4)),
        ("Re(G0^3G1)", np.real(z0**3*z1),  base.spec_val(F0**3*F1)),
        ("Re(G0^2G1^2)",np.real(z0**2*z1**2), base.spec_val(F0**2*F1**2)),
        ("Re(G0G1^3)", np.real(z0*z1**3),  base.spec_val(F0*F1**3)),
        ("Re(G1^4)",   np.real(z1**4),     base.spec_val(F1**4)),
    ]
    base.C1_licht = C1_val
    # A positive signed count must force a six-power representation.
    # Lower-degree representation counts are subtracted in the direct reduction.
    # On a neighborhood of zero the quartic majorant forces P2 = P3 = 0.
    mon_k6 = [(a, deg - a, 1 if deg == 6 else -1)
              for deg in range(4, 7) for a in range(deg + 1)]
    re_terms = [(name, values, 0.0, spec, spec) for name, values, spec in basis_Re]
    holdout_count = 0 if fit_markov else len(holdout)
    sample_label = "Markov points fitted" if fit_markov else "Markov points held out"
    for mode_name, b_list in [("L2-only", basis_L2), ("L2 + ZeroDiag Re(H)", basis_L2 + re_terms)]:
        r0 = base.solve_pointwise(z0, z1, mon_k6, b_list, 0, holdout_count=holdout_count)
        r1 = base.solve_pointwise(z0, z1, mon_k6, b_list, 1, holdout_count=holdout_count)
        print(f"[finite sample, {sample_label} | {label} C1={C1_val:.4f} | {mode_name:20}] N=0 mod 3: {r0[0]:.5f} | N=1,2 mod 3: {r1[0]:.5f}")
        if mode_name != "L2-only":
            # solve_pointwise already returns `active` as [(basis_name, weight), ...] filtered
            # to the used basis functions (weight > 0.005, rounded to 3 decimals); do not index
            # it by k or compare its tuple entries with floats.
            act0 = r0[2]
            act1 = r1[2]
            print(f"    active (0 mod 3): {act0}")
            print(f"    active (1 mod 3): {act1}")

def main(argv=None):
    """Parse the CLI flags and run both C1 variants of the finite-sample test."""
    parser = argparse.ArgumentParser(description="Test finite-sample K=6 pointwise majorants.")
    parser.add_argument("--fit-markov", action="store_true",
                        help="include the Markov witnesses in the LP fitting set")
    args = parser.parse_args(argv)
    build_engine()
    test_c1(8.008, "Classical Selberg", fit_markov=args.fit_markov)
    test_c1(6.7814, "Lichtman", fit_markov=args.fit_markov)


if __name__ == "__main__":
    main()

import math
import numpy as np
from scipy.optimize import linprog
import sys
from pathlib import Path; sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_pointwise_k5_k6_boost as base

# Test adding ZERO-DIAGONAL real-part basis functions:
#   Re(G0^2), Re(G0*G1), Re(G1^2), Re(G^2)   [ALL have ZERO diagonal term 2^a + 2^b != 0!]
#   and degree-4 zero-diagonal: Re(G0^4), Re(G0^3 G1), ..., Re(G^4)
# For GRH arbitrary-eps K=6 (rho = 0.34664 -> c(lambda) = 0.5001),
# compare Classical Selberg C1 = 8.0 vs Lichtman C1 = 6.7814!

rho_grh = 0.5001 * math.log(2)
z0, z1 = base.sample_4d_body(rho_grh)
G = z0 + z1
Gt = z0 - z1

F0, F1, Fall, Ftil = base.F0, base.F1, base.Fall, base.Ftil
M = base.M
mult = base.mult

def full_signed_spec(arr_fft):
    # Full-circle major-arc main term of int |S|^2 Re(H(t)) dt / N:
    # Since H(t) = sum c_h e(h t) with h > 0 (or h != 0),
    # int_0^1 |S(t)|^2 Re(H(t)) dt = sum_{h != 0} c_h * (prime diff at h)
    # Major arc contribution is sum_h c_h * S_raw(h) = spec_val(arr_fft)
    # Wait: for |F|^2 = F * conj(F), spec_val(F * conj(F)) computes sum_{h} prob(h) * mult[h]
    # For Re(H) where H = F_a * F_b (no conj!), prob(h) is conv of v_a and v_b, so irfft(F_a * F_b) * mult!
    return float(np.sum(np.fft.irfft(arr_fft, n=M) * mult))

def pos_sieve_spec(arr_fft):
    # Upper sieve on physical space: for H = sum c_h e(h t) with c_h >= 0 (all positive shifts h > 0),
    # int_0^1 |S(t)|^2 Re(H(t)) dt = sum_{h > 0} c_h * sum_{p1 - p2 = h} Lambda(p1)Lambda(p2)
    # <= (C1 / 2) * sum_{h > 0} c_h * mult[h] * N   (ZERO diagonal because h > 0!)
    # Wait: on minor arcs, int_m |S|^2 Re(H) = int_0^1 |S|^2 Re(H) - int_M |S|^2 Re(H)
    # <= ((C1 / 2) - 1) * full_signed_spec(arr_fft) * N  (since Re(H) coeff c_h >= 0 for all h > 0!)
    return full_signed_spec(arr_fft)

# Build basis:
# Group A: standard |F|^2 (deg 4 in G0, G1 -> zero diagonal as L -> infty since diag = O(L^2 N log N) = o(N L^4)!)
# Group B: ZERO-DIAGONAL Re(H) (deg 2 & deg 4 with ALL nonnegative physical-space coefficients!)
# NOTE: For any Re(G0^a G1^b) with a+b >= 2, EVERY shift h = sum 2^nu > 0 is STRICTLY POSITIVE -> ZERO diagonal even for L = O(1)!
# WAIT: What about Re(G0^a G1^b) being NEGATIVE at some points on the 4D body?
# That's TOTALLY FINE! In the pointwise inequality:
#   |P(z0, z1)| <= sum_k c_k |F_k|^2 + sum_j d_j Re(H_j)   (with c_k >= 0, d_j >= 0)
# Wait: since we integrate |S|^2 * RHS over minor arcs m:
#   int_m |S|^2 |P| <= sum_k c_k int_m |S|^2 |F_k|^2 + sum_j d_j int_m |S|^2 Re(H_j)
# And for EACH j with d_j >= 0, since H_j has NONNEGATIVE Fourier coeffs on h > 0:
#   int_m |S|^2 Re(H_j) = int_0^1 |S|^2 Re(H_j) - int_M |S|^2 Re(H_j)
#   <= ((C1 / 2) - 1) * S_H_j * N  (EXACTLY the same sieve bound as |F_k|^2, AND ZERO DIAGONAL!)
# Wait: check sign! Is int_0^1 |S|^2 Re(H_j) = sum_{h > 0} c_h * r_diff(h) where r_diff(h) = sum_{n1 - n2 = h} Lambda(n1)Lambda(n2) >= 0?
# YES!! Because |S(t)|^2 = sum_{n1, n2} Lambda(n1)Lambda(n2) e((n1-n2)t) is EVEN,
# int_0^1 |S(t)|^2 cos(2 pi h t) dt = (1/2) (r_diff(h) + r_diff(-h)) = r_diff(h) >= 0!
# And by Selberg/Lichtman upper sieve, r_diff(h) <= (C1 / 2) * mult[h] * N (where mult has avg 2.0, so (C1/2)*2 = C1?
# WAIT: check normalization in base.py!
# In base.py line 87: mult = 2.0 * prod... -> avg(mult) = 2.0 (raw singular series S_raw(2k) = 2 C2 prod (p-1)/(p-2) has avg 2.0!).
# And in base.py line 114: M_costs = diag + (C1/2.0)*pos - full -> with pos = full = 2.103,
# (C1/2 - 1)*2.103 = (6.7814/2 - 1)*2.103 = 2.3907 * 2.103 = 5.0274!
# CHECK: Selberg upper sieve says r_diff(h) <= (C1 / 2) * S_raw(h) * N = (8/2) * S_raw(h) * N = 4 * S_raw(h) * N?
# Let's check! For h even, true count is S_raw(h) * N (where S_raw(h) = 2 C2 prod (p-1)/(p-2), avg = 2).
# Classical Selberg upper bound is 4 * S_raw(h) * N = 8 * C2 * prod * N! (i.e. factor C1 / 2 = 4.0 times true main term S_raw(h)*N!)
# YES! Because base.py sets mult = S_raw(h) (avg 2.0), so true main term is 1.0 * S_raw(h) * N,
# Selberg upper bound is (C1 / 2) * S_raw(h) * N, and minor arc is ((C1 / 2) - 1) * S_raw(h) * N!
# And for Re(H_j) with c_h >= 0 supported on h > 0:
#   int_0^1 |S|^2 Re(H_j) = sum_{h > 0} c_h * r_diff(h) <= (C1 / 2) * sum_{h > 0} c_h * S_raw(h) * N!
#   int_M |S|^2 Re(H_j) = sum_{h > 0} c_h * S_raw(h) * N!
#   Therefore int_m |S|^2 Re(H_j) <= ((C1 / 2) - 1) * full_signed_spec(H_j) * N! (EXACTLY!)

def test_c1(C1_val, label):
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
    basis_Re = [
        ("Re(G0^2)",   np.real(z0**2),     full_signed_spec(F0**2)),
        ("Re(G0G1)",   np.real(z0*z1),     full_signed_spec(F0*F1)),
        ("Re(G1^2)",   np.real(z1**2),     full_signed_spec(F1**2)),
        ("Re(G0^3)",   np.real(z0**3),     full_signed_spec(F0**3)),
        ("Re(G0^2G1)", np.real(z0**2*z1),  full_signed_spec(F0**2*F1)),
        ("Re(G0G1^2)", np.real(z0*z1**2),  full_signed_spec(F0*F1**2)),
        ("Re(G1^3)",   np.real(z1**3),     full_signed_spec(F1**3)),
        ("Re(G0^4)",   np.real(z0**4),     full_signed_spec(F0**4)),
        ("Re(G0^3G1)", np.real(z0**3*z1),  full_signed_spec(F0**3*F1)),
        ("Re(G0^2G1^2)",np.real(z0**2*z1**2), full_signed_spec(F0**2*F1**2)),
        ("Re(G0G1^3)", np.real(z0*z1**3),  full_signed_spec(F0*F1**3)),
        ("Re(G1^4)",   np.real(z1**4),     full_signed_spec(F1**4)),
    ]
    # Also include |G|^2 * Re(...) ? No, those have no simple nonneg Fourier coeffs unless split!
    # Wait: what about |G0|^2 * Re(G0^2) etc.? No, keep purely nonneg-coeff Re(G0^a G1^b)!
    # Wait: in base.py, solve_pointwise uses global base.C1_licht; override it cleanly:
    base.C1_licht = C1_val
    # A positive signed count must force a six-power representation.
    # Lower-degree representation counts are subtracted in the direct reduction.
    mon_k6 = [(a, deg - a, 1 if deg == 6 else -1)
              for deg in range(2, 7) for a in range(deg + 1)]
    re_terms = [(name, values, 0.0, spec, spec) for name, values, spec in basis_Re]
    for mode_name, b_list in [("L2-only", basis_L2), ("L2 + ZeroDiag Re(H)", basis_L2 + re_terms)]:
        r0 = base.solve_pointwise(z0, z1, mon_k6, b_list, 0)
        r1 = base.solve_pointwise(z0, z1, mon_k6, b_list, 1)
        print(f"[{label} C1={C1_val:.4f} | {mode_name:20}] N=0 mod 3: {r0[0]:.5f} | N=1,2 mod 3: {r1[0]:.5f}")
        if mode_name != "L2-only":
            # solve_pointwise already returns `active` as [(basis_name, weight), ...] filtered
            # to the used basis functions (weight > 0.005, rounded to 3 decimals); do not index
            # it by k or compare its tuple entries with floats.
            act0 = r0[2]
            act1 = r1[2]
            print(f"    active (0 mod 3): {act0}")
            print(f"    active (1 mod 3): {act1}")

test_c1(8.008, "Classical Selberg")
test_c1(6.7814, "Lichtman")

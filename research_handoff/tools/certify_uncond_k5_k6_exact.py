from pathlib import Path
"""
Standalone, 100% exact-rational (Python 3 standard library ONLY: fractions.Fraction + int)
certificate for TWO unconditional Linnik-Goldbach theorems:

  Theorem A (Unconditional K = 5, beating Li-Liu Oct 2026's unconditional K = 6):
    Every sufficiently large even integer N = p1 + p2 + sum_{i=1}^5 2^{nu_i}.
      - Case 1 (3 nmid N): Direct signed cubic polynomial G^2*(G^3 - (9/20)L*G^2 - (1/25)L^2*G),
                           2D Ruelle transfer operator + exact Bernstein edge certificate.
      - Case 2 (3 | N):    Parity-twisted direct cubic G^2*(G^3 + G*Gtilde^2 - (11/25)L*G^2 - (1/25)L^2*G),
                           4D Ruelle transfer operator (T_4(t) = 4t mod 1) + exact integer Taylor-2 B&B.

  Theorem B (Unconditional K = 6 Subpower New Record eta = 43/50 = 0.86, beating #5705's 0.909):
    Every sufficiently large even integer N = p1 + p2 + sum_{i=1}^6 2^{nu_i} with sum 2^{nu_i} <= N^{43/50}.
      - Direct signed quartic G^2 * G^3 * (G - (16/25)L),
        2D Ruelle transfer operator + exact Bernstein edge certificate.

Zero floating-point arithmetic is trusted in ANY assertion or inequality:
floats are used ONLY as an untrusted oracle to suggest positive test vectors h
before rounding to positive integers and verifying rigorously in Q / Z.
"""

from fractions import Fraction as F
from collections import Counter
from itertools import combinations
from math import comb, factorial, gcd, isqrt, sqrt
import heapq, json, time

if not __debug__:
    raise SystemExit("The certificate requires assertions. Run Python without -O or PYTHONOPTIMIZE.")

# --- certificate run ---------------------------------------------------------
# Everything below the import block used to run at *import* time: the exact
# transcendental bounds, the rational singular series, the 2-branch/4-branch
# Ruelle certificates and the exact-integer 4D branch-and-bound, all in one pass
# that prints a certificate report. That made the module impossible to import
# (about 100 s per import plus the report on stdout). The whole pass now lives in
# main(), which only runs under __main__; there is no reusable engine boundary in
# this one-shot certifier, so a single entry point is the honest split.
def main():
    """Recompute the exact-rational certificate and print the report."""
    t0 = time.time()

    # ==============================================================================
    # SECTION 1: EXACT RATIONAL TRANSCENDENTAL BOUNDS (pi, cos, sin, exp, log, sqrt)
    # ==============================================================================
    def floor_f(x):
        return x.numerator // x.denominator

    def ceil_f(x):
        return -floor_f(-x)

    def sqrt_ceil_int(n):
        assert n >= 0
        a = isqrt(n)
        return a if a * a == n else a + 1

    def sqrt_ceil_frac(x, denom=10**12):
        assert x >= 0
        # Return rational u >= sqrt(x) with denominator `denom`: u = ceil(sqrt(x * denom^2)) / denom
        # Since x = p/q, ceil(sqrt(p * denom^2 / q)) = ceil(sqrt(ceil(p * denom^2 / q)))
        p, q = x.numerator, x.denominator
        n_up = (p * denom * denom + q - 1) // q
        return F(sqrt_ceil_int(n_up), denom)

    def atan_bounds(x, n):
        s = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(n))
        e = (-1)**n * x**(2*n+1) / (2*n+1)
        return (s, s + e) if e >= 0 else (s + e, s)

    a1, b1 = atan_bounds(F(1, 5), 24)
    c1, d1 = atan_bounds(F(1, 239), 8)
    PI_LO = F('3.141592653589793238462643383279')
    PI_HI = F('3.141592653589793238462643383280')
    PI_UP_SIMPLE = F(22, 7)
    assert PI_LO < 16*a1 - 4*d1 < 16*b1 - 4*c1 < PI_HI < PI_UP_SIMPLE

    def log_bounds_small(x, n=18):
        assert F(1) <= x <= F(2)
        z = (x - 1) / (x + 1)
        s = 2 * sum(z**(2*k+1) / (2*k+1) for k in range(n))
        rem = 2 * z**(2*n+1) / ((2*n+1) * (1 - z*z))
        return s, s + rem

    LOG2_LO, LOG2_UP = log_bounds_small(F(2), 20)
    assert F('0.693147180') < LOG2_LO < LOG2_UP < F('0.693147181')

    def log_upper(x):
        assert x >= 1
        k = 0
        while x > 2:
            x /= 2
            k += 1
        _, hi = log_bounds_small(x, 16)
        return hi + k * LOG2_UP

    def log_lower(x):
        assert x >= 1
        k = 0
        while x > 2:
            x /= 2
            k += 1
        lo, _ = log_bounds_small(x, 16)
        return lo + k * LOG2_LO

    def exp_upper(x):
        # Scale by 128 so |y| < 1.5 even for |x| <= 192
        # Round UP to 10^45 denominator after each squaring to keep digits small while preserving 10^-40 dynamic range!
        y = x / 128
        assert abs(y) < 2
        term = s = F(1)
        for k in range(1, 32):
            term *= y / k
            s += term
        # Remainder bound for |y| < 2, k=32: e^2 * 2^32 / 32! < 8 * 2^32 / 32!
        end = s + F(8 * 2**32, factorial(32))
        assert end > 0
        PREC = 10**45
        end = F(ceil_f(end * PREC), PREC)
        for _ in range(7):
            end = F(ceil_f((end * end) * PREC), PREC)
        return end

    def build_angle_table(M_ang, scale=10**18):
        """Exact rational intervals for (cos(2*pi*i/M_ang), sin(2*pi*i/M_ang)) for i=0..M_ang-1."""
        assert M_ang % 4 == 0
        q = M_ang // 4
        err = F(2**32, factorial(32)) + (PI_HI - PI_LO)
        quad = []
        for i in range(q + 1):
            # x = 2*pi*i / M_ang in [0, pi/2]
            x = 2 * PI_LO * i / M_ang
            assert 0 <= x < 2
            x2 = x * x
            term = co = F(1)
            for j in range(1, 16):
                term *= -x2 / (2*j * (2*j - 1))
                co += term
            term = si = x
            for j in range(1, 16):
                term *= -x2 / ((2*j + 1) * (2*j))
                si += term
            quad.append(((co - err, co + err), (si - err, si + err)))
        ans = []
        for i in range(M_ang):
            if i <= q:
                co, si = quad[i]
            elif i <= 2 * q:
                (cl, ch), si = quad[2*q - i]
                co = (-ch, -cl)
            elif i <= 3 * q:
                (cl, ch), (sl, sh) = quad[i - 2*q]
                co, si = (-ch, -cl), (-sh, -sl)
            else:
                co, (sl, sh) = quad[M_ang - i]
                si = (-sh, -sl)
            ans.append((
                (F(floor_f(co[0]*scale), scale), F(ceil_f(co[1]*scale), scale)),
                (F(floor_f(si[0]*scale), scale), F(ceil_f(si[1]*scale), scale)),
            ))
        return ans

    print(f"[{time.time()-t0:.1f}s] Built exact pi, log2, exp helpers.", flush=True)

    # ==============================================================================
    # SECTION 2: EXACT RATIONAL NEAR/FAR MINOR-ARC EXPONENT CERTIFICATE
    # ==============================================================================
    GAMMA = F(5602, 10000)
    S_FAR = F(449, 1000)
    C_SPLIT = F(23, 50)
    DY = F(199, 200)
    MOLL = F(399, 400)
    assert F(4, 9) < S_FAR < C_SPLIT < DY / 2
    assert 1 + DY * (S_FAR - 1) < C_SPLIT
    assert DY * MOLL - (1 - C_SPLIT + S_FAR) == F(281, 80000) > 0
    assert 4 - 6 * S_FAR > 0
    assert max(3 - 2*S_FAR + F(3, 100), F(2), F(290, 119), F(7, 3)) < 3 - S_FAR
    PEAK = max(1 - F(11, 50), F(11, 20) + C_SPLIT / 2)
    NEAR_EXP = 2 * PEAK - GAMMA
    FAR_EXP = (3 - S_FAR - GAMMA) / 2
    assert NEAR_EXP == F(9998, 10000) < 1
    assert FAR_EXP == F(9954, 10000) < 1
    assert MOLL < 1

    RHO_K5 = F(38831, 100000)
    assert RHO_K5 > GAMMA * LOG2_UP

    ETA_K6 = F(43, 50)
    RHO_K6 = F(45155, 100000)
    assert ETA_K6 * RHO_K6 > GAMMA * LOG2_UP

    C1 = F(67814, 10000)
    C0R0_UP = F(1279, 1000)
    MFAC_K5 = (C1 - 2) * C0R0_UP / 2 + F(7, 25) * LOG2_UP
    MFAC_K6 = (C1 - 2) * C0R0_UP / 2 + F(7, 25) * LOG2_UP / ETA_K6
    print(f"[{time.time()-t0:.1f}s] Exact minor-arc exponents verified: near={NEAR_EXP}, far={FAR_EXP}, M_fac(K5)={float(MFAC_K5):.6f}, M_fac(K6)={float(MFAC_K6):.6f}", flush=True)

    # ==============================================================================
    # SECTION 3: EXACT INTEGER MOD-3255 CONVOLUTION & RIGOROUS SINGULAR SERIES TAILS
    # ==============================================================================
    M = 3255
    orb_M = [1]
    while (2 * orb_M[-1]) % M != 1:
        orb_M.append((2 * orb_M[-1]) % M)
    ORD_M = len(orb_M)
    assert ORD_M == 60
    PHI_M = sum(1 for r in range(M) if gcd(r, M) == 1)
    assert PHI_M == 1440

    def conv_mod(a, b):
        # Exact integer circular convolution mod M (fast using nonzeros of sparse b!)
        nz_b = [(j, v) for j, v in enumerate(b) if v != 0]
        out = [0] * M
        for i, ai in enumerate(a):
            if ai == 0: continue
            for j, bj in nz_b:
                out[(i + j) % M] += ai * bj
        return out

    u_int = [1 if gcd(r, M) == 1 else 0 for r in range(M)]
    w_int = [0] * M
    wt_int = [0] * M
    for idx, x in enumerate(orb_M):
        w_int[x] += 1
        wt_int[x] += (-1)**idx  # exact sign (-1)^idx (index 0 -> +1, index 1 -> -1, etc.; shift by -1 preserves wt^2!)

    # Compute u2 = u * u (exact integer vector mod 3255)
    # Wait: u2[r] = #{x mod M : gcd(x,M)=1 and gcd(r-x,M)=1} = prod_{p|M} (p-1 if p|r else p-2)!!
    # Let's compute u2 directly by exact CRT product AND verify its sum == PHI_M^2!
    u2_int = [1] * M
    for p in (3, 5, 7, 31):
        for r in range(M):
            u2_int[r] *= (p - 1) if (r % p == 0) else (p - 2)
    assert sum(u2_int) == PHI_M * PHI_M

    # Convolve sequentially with sparse w_int (60 nonzeros) and wt_int (60 nonzeros)!
    # S_dir_exact[k][N] = M * (u2 * w^{*k})[N] / (PHI_M^2 * ORD_M^k)
    c_w1 = conv_mod(u2_int, w_int)
    c_w2 = conv_mod(c_w1, w_int)
    c_w3 = conv_mod(c_w2, w_int)
    c_w4 = conv_mod(c_w3, w_int)
    c_w5 = conv_mod(c_w4, w_int)
    c_w6 = conv_mod(c_w5, w_int)
    c_tw5 = conv_mod(conv_mod(c_w3, wt_int), wt_int)

    # Sanity check mean of c_w5 and c_tw5
    assert sum(c_w5) == PHI_M**2 * ORD_M**5
    assert sum(c_tw5) == 0

    # Exact rational Gram / diagonal sums for q | 3255 and extra odd sqfree q <= 200 using exact Ramanujan sums!
    def mobius(n):
        res, d = 1, 2
        while d * d <= n:
            if n % d == 0:
                n //= d
                if n % d == 0: return 0
                res = -res
            d += 1
        if n > 1: res = -res
        return res

    def exact_q_stats(q):
        """Return exact rational (A11(q), A22(q), A33(q), At11(q), At22(q)) via integer Ramanujan sums."""
        orb = [1]
        while (2 * orb[-1]) % q != 1:
            orb.append((2 * orb[-1]) % q)
        e = len(orb)
        phi = sum(1 for a in range(1, q) if gcd(a, q) == 1)
        # Ramanujan sums c_q(h) = sum_{d | gcd(q, h)} d * mu(q/d)
        divs = [d for d in range(1, q + 1) if q % d == 0]
        mu_q = {d: mobius(q // d) for d in divs}
        cq = [sum(d * mu_q[d] for d in divs if h % d == 0) for h in range(q)]

        def quad_form(vec, denom_pow):
            # sum_{r,s} vec[r]*vec[s]*c_q(r-s) / (phi^2 * e^{2*denom_pow})
            nz = [(r, v) for r, v in enumerate(vec) if v != 0]
            tot = 0
            for r, vr in nz:
                for s, vs in nz:
                    tot += vr * vs * cq[(r - s) % q]
            return F(tot, (phi * phi) * (e ** (2 * denom_pow)))

        n1 = [0] * q
        for x in orb: n1[x] += 1
        n2 = [0] * q
        for r, vr in enumerate(n1):
            if vr:
                for x in orb: n2[(r + x) % q] += vr
        n3 = [0] * q
        for r, vr in enumerate(n2):
            if vr:
                for x in orb: n3[(r + x) % q] += vr
        a11 = quad_form(n1, 1)
        a22 = quad_form(n2, 2)
        a33 = quad_form(n3, 3)

        if e % 2 != 0:
            return a11, a22, a33, F(0), F(0)
        nt1 = [0] * q
        for idx, x in enumerate(orb): nt1[x] += (-1)**idx
        nt2 = [0] * q
        for r, vr in enumerate(nt1):
            if vr:
                for idx, x in enumerate(orb): nt2[(r + x) % q] += vr * ((-1)**idx)
        at11 = quad_form(nt1, 1)
        at22 = quad_form(nt2, 2)
        return a11, a22, a33, at11, at22

    divs_M = [q for q in range(3, M + 1, 2) if M % q == 0]
    A11_M = A22_M = A33_M = At11_M = At22_M = F(0)
    for q in divs_M:
        a1, a2, a3, at1, at2 = exact_q_stats(q)
        A11_M += a1; A22_M += a2; A33_M += a3; At11_M += at1; At22_M += at2

    # Compute exact rational stats on extra small odd sqfree q <= 180 not | 3255 to tighten the Cauchy-Schwarz tail!
    # For each explicit extra q, by Cauchy-Schwarz on the sum over (a,q)=1:
    #   sum |g|^5/phi^2 <= sqrt(A22(q)*A33(q)),
    #   sum |g|^4/phi^2 = A22(q),
    #   sum |g|^3/phi^2 <= sqrt(A11(q)*A22(q)),
    #   sum |g|^3 |gt|^2/phi^2 <= sqrt(A33(q)*At22(q))  (EXACT! using At22(q) instead of At11(q)!!),
    #   sum |g|^6/phi^2 = A33(q) (for K=6!).
    extra_q = [q for q in range(11, 350, 2) if mobius(q) != 0 and M % q != 0]
    A11_ex = A22_ex = A33_ex = At11_ex = F(0)
    S5_ex_up = S4_ex_up = S3_ex_up = Tw5_ex_up = F(0)
    for q in extra_q:
        a1, a2, a3, at1, at2 = exact_q_stats(q)
        A11_ex += a1; A22_ex += a2; A33_ex += a3; At11_ex += at1
        S5_ex_up += sqrt_ceil_frac(a2 * a3, 10**10)
        S4_ex_up += a2
        S3_ex_up += sqrt_ceil_frac(a1 * a2, 10**10)
        Tw5_ex_up += sqrt_ceil_frac(a3 * at2, 10**10)

    # Global upper bounds from Platt-Trudgian (2015) & Khalfalah-Pintz (2006) (Li-Liu eq. 16, 22):
    A11_UP = F(279, 1000)
    A22_UP = F(555, 10000)
    A33_UP = F(136, 10000)
    # Lower bound on twin prime constant C0 = prod_{p>2} (1 - 1/(p-1)^2):
    # Exact finite product over 2 < p <= 1000 times exact tail bound (1 - sum_{p>1000} 1/(p-1)^2 > 1 - 1/999)
    def is_prime(n):
        if n < 2: return False
        d = 2
        while d * d <= n:
            if n % d == 0: return False
            d += 1
        return True
    C0_lo = F(1)
    for p in range(3, 1000, 2):
        if is_prime(p):
            C0_lo *= F((p - 1)**2 - 1, (p - 1)**2)
    # Tail: sum_{k>=1000} 1/(k-1)^2 < 1/998, and prod (1 - a_k) >= 1 - sum a_k
    C0_lo *= F(997, 998)
    assert C0_lo > F(659, 1000)

    # Btilde_11 <= C0*R0 - C0 * (1 + 1/(3*5) + 1/(5*29) + 1/(9*71) + 1/(7*125) + 1/(15*5*29))
    # (all listed d have odd ord_d(2): 1, 3, 5, 9, 7, 15!)
    for d_odd, e_odd in [(7, 3), (31, 5), (73, 9), (127, 7), (217, 15)]:
        assert pow(2, e_odd, d_odd) == 1 and all(pow(2, k, d_odd) != 1 for k in range(1, e_odd))
    odd_sub = F(1) + F(1, 3*5) + F(1, 5*29) + F(1, 9*71) + F(1, 7*125) + F(1, 15*5*29)
    Btilde11_up = C0R0_UP - C0_lo * odd_sub

    T11_rem = A11_UP - A11_M - A11_ex
    T22_rem = A22_UP - A22_M - A22_ex
    T33_rem = A33_UP - A33_M - A33_ex
    Tt11_rem = Btilde11_up - At11_M - At11_ex
    assert T11_rem > 0 and T22_rem > 0 and T33_rem > 0 and Tt11_rem > 0

    TAIL_S6 = A33_ex + T33_rem  # = A33_UP - A33_M
    TAIL_S5 = S5_ex_up + sqrt_ceil_frac(T22_rem * T33_rem, 10**10)
    TAIL_S4 = S4_ex_up + T22_rem
    TAIL_S3 = S3_ex_up + sqrt_ceil_frac(T11_rem * T22_rem, 10**10)
    TAIL_TW5 = Tw5_ex_up + sqrt_ceil_frac(T33_rem * Tt11_rem, 10**10)

    # Exact rational minimum LHS over all residue classes N mod 3255!
    C4_1, C3_1 = F(9, 20), F(1, 25)     # Case 1: 3 nmid N
    C4_2, C3_2 = F(11, 25), F(1, 25)    # Case 2: 3 | N (with d5 = 1)
    C5_6 = F(16, 25)                    # Theorem B: K = 6, eta = 43/50 = 0.86

    DEN3 = PHI_M**2 * ORD_M**3
    DEN4 = PHI_M**2 * ORD_M**4
    DEN5 = PHI_M**2 * ORD_M**5
    DEN6 = PHI_M**2 * ORD_M**6

    # Compare as exact integers scaled by common denominator DEN5 * 100 (or DEN6 * 100)!
    min1_num = min(
        100 * c_w5[n] - 45 * ORD_M * c_w4[n] - 4 * ORD_M**2 * c_w3[n]
        for n in range(M) if n % 3 != 0
    )
    LHS1_M = F(M * min1_num, 100 * DEN5)
    TAIL1 = TAIL_S5 + C4_1 * TAIL_S4 + C3_1 * TAIL_S3
    LHS1_RIG = LHS1_M - TAIL1

    min2_num = min(
        100 * (c_w5[n] + c_tw5[n]) - 44 * ORD_M * c_w4[n] - 4 * ORD_M**2 * c_w3[n]
        for n in range(M) if n % 3 == 0
    )
    LHS2_M = F(M * min2_num, 100 * DEN5)
    TAIL2 = TAIL_S5 + TAIL_TW5 + C4_2 * TAIL_S4 + C3_2 * TAIL_S3
    LHS2_RIG = LHS2_M - TAIL2

    min6_num = min(
        25 * c_w6[n] - 16 * ORD_M * c_w5[n]
        for n in range(M)
    )
    LHS6_M = F(M * min6_num, 25 * DEN6)
    TAIL6 = TAIL_S6 + C5_6 * TAIL_S5
    LHS6_RIG = LHS6_M - TAIL6

    print(f"[{time.time()-t0:.1f}s] EXACT RATIONAL SINGULAR SERIES VERIFIED:", flush=True)
    print(f"  Case 1 (3 nmid N): min_M={float(LHS1_M):.6f}, tail={float(TAIL1):.6f} => LHS1_RIG={float(LHS1_RIG):.6f} (need H1 < {float(LHS1_RIG/MFAC_K5):.6f})", flush=True)
    print(f"  Case 2 (3 | N):    min_M={float(LHS2_M):.6f}, tail={float(TAIL2):.6f} => LHS2_RIG={float(LHS2_RIG):.6f} (need H2 < {float(LHS2_RIG/MFAC_K5):.6f})", flush=True)
    print(f"  Thm  B (K=6,.86):  min_M={float(LHS6_M):.6f}, tail={float(TAIL6):.6f} => LHS6_RIG={float(LHS6_RIG):.6f} (need H6 < {float(LHS6_RIG/MFAC_K6):.6f})", flush=True)

    # ==============================================================================
    # SECTION 4: EXACT RATIONAL 2-BRANCH RUELLE + BERNSTEIN EDGE CERTIFICATES
    #            (Theorem A Case 1: 3 nmid N, AND Theorem B: K=6 eta=43/50)
    # ==============================================================================
    NODES_2D = 256
    SCALE_2D = 10**18
    ANGLES_2D = build_angle_table(2 * NODES_2D, SCALE_2D)[:NODES_2D]

    def transfer2_upper(a, b):
        """Exact rational upper bound U such that L_{a cos + b sin}^{(2)} h <= e^U h on all of [0,1]."""
        ws = []
        for co, si in ANGLES_2D:
            ax = (a * co[0], a * co[1])
            by = (b * si[0], b * si[1])
            # Branch 0: V(theta), Branch 1: V(theta + 1/2) = -V(theta)
            vp = max(ax) + max(by)
            vm = -min(ax) - min(by)
            wp = ceil_f(SCALE_2D * exp_upper(vp))
            wm = ceil_f(SCALE_2D * exp_upper(vm))
            ws.append((wp, wm))
        n = NODES_2D
        doubled = 2 * SCALE_2D
        # Untrusted float power iteration to propose positive h
        wf = [(x / doubled, y / doubled) for x, y in ws]
        hf = [1.0] * n
        for _ in range(110):
            g = []
            for i, (u, v) in enumerate(wf):
                j, k = i // 2, i // 2 + n // 2
                p, m = (sqrt(hf[j] * hf[(j + 1) % n]), sqrt(hf[k] * hf[(k + 1) % n])) if i % 2 else (hf[j], hf[k])
                g.append(u * p + v * m)
            top = max(g)
            hf = [x / top for x in g]
        h = [max(1, int(x * SCALE_2D)) for x in hf]
        # Exact rational verification of max_i (L_V h)(i/n) / h(i/n)
        max_ratio = F(0)
        for i, (wp, wm) in enumerate(ws):
            j, k = i // 2, i // 2 + n // 2
            if i % 2:
                hp = sqrt_ceil_int(h[j] * h[(j + 1) % n])
                hm = sqrt_ceil_int(h[k] * h[(k + 1) % n])
            else:
                hp, hm = h[j], h[k]
            r = F(wp * hp + wm * hm, doubled * h[i])
            if r > max_ratio:
                max_ratio = r
        loss = PI_UP_SIMPLE**2 * (abs(a) + abs(b)) / (8 * n * n)
        return F(ceil_f((log_upper(max_ratio) + loss) * 10**10), 10**10)

    def poly_mul(p, q):
        out = [F(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] += a * b
        return out

    def poly_add(p, q):
        m = max(len(p), len(q))
        return [(p[i] if i < len(p) else F(0)) + (q[i] if i < len(q) else F(0)) for i in range(m)]

    def poly_sub(p, q):
        m = max(len(p), len(q))
        return [(p[i] if i < len(p) else F(0)) - (q[i] if i < len(q) else F(0)) for i in range(m)]

    def bernstein_coeffs(poly, left, right):
        n = len(poly) - 1
        c = [sum(poly[i] * comb(i, k) * left**(i - k) * (right - left)**k for i in range(k, n + 1))
             for k in range(n + 1)]
        return [sum(c[k] * F(comb(j, k), comb(n, k)) for k in range(j + 1)) for j in range(n + 1)]

    def certify_positive_segment(poly, left=F(0), right=F(1), depth=0):
        mn = min(bernstein_coeffs(poly, left, right))
        if mn > 0:
            return mn
        assert depth < 14, f"Bernstein failed to certify positivity at depth {depth}"
        mid = (left + right) / 2
        return min(certify_positive_segment(poly, left, mid, depth + 1),
                   certify_positive_segment(poly, mid, right, depth + 1))

    def complex_poly_norm_sq_on_edge(v, w, coeffs_real):
        """Exact univariate polynomial in t in [0,1] for |sum_{k=0}^d coeffs[k] * z(t)^k|^2 where z(t) = v + t*(w-v)."""
        x = [v[0], w[0] - v[0]]
        y = [v[1], w[1] - v[1]]
        re_p = [F(0)]
        im_p = [F(0)]
        zr, zi = [F(1)], [F(0)]
        for ck in coeffs_real:
            if ck != 0:
                re_p = poly_add(re_p, [ck * c for c in zr])
                im_p = poly_add(im_p, [ck * c for c in zi])
            # multiply (zr, zi) by (x, y)
            zr, zi = poly_sub(poly_mul(zr, x), poly_mul(zi, y)), poly_add(poly_mul(zr, y), poly_mul(zi, x))
        return poly_add(poly_mul(re_p, re_p), poly_mul(im_p, im_p))

    def certify_2d_polygon_poly(dirs_half, rho, coeffs_real, H_bound, label):
        """Build exact rational 2D polygon from dirs_half (with conjugate symmetry) and certify |P(z)|^2 < H_bound^2 on all edges."""
        ls = []
        for a, b in dirs_half:
            u = transfer2_upper(a, b)
            ls.append((a, b, u + rho))
            if b != 0:
                ls.append((a, -b, u + rho))
        assert all(c > 0 for _, _, c in ls)
        # Enumerate exact rational vertices
        vs = set()
        for (a, b, c), (d, e, f) in combinations(ls, 2):
            det = a * e - b * d
            if det != 0:
                x, y = (c * e - b * f) / det, (a * f - c * d) / det
                if all(p * x + q * y <= t for p, q, t in ls):
                    vs.add((x, y))
        # Verify boundedness: origin strictly inside and each halfplane has an active edge or at least polygon is closed
        assert len(vs) >= 8
        edges = []
        for a, b, c in ls:
            ed = sorted(v for v in vs if a * v[0] + b * v[1] == c)
            if len(ed) >= 2:
                norm_sq = complex_poly_norm_sq_on_edge(ed[0], ed[-1], coeffs_real)
                diff_poly = poly_sub([H_bound * H_bound], norm_sq)
                edges.append(certify_positive_segment(diff_poly))
        # Check every vertex has degree >= 2 (polygon is a closed bounded convex cycle!)
        for v in vs:
            deg = sum(1 for a, b, c in ls if a * v[0] + b * v[1] == c)
            assert deg >= 2
        assert len(edges) == len(vs) and min(edges) > 0
        print(f"[{time.time()-t0:.1f}s] {label}: CERTIFIED |P(z)| < {float(H_bound):.5f} on ALL {len(edges)} edges ({len(vs)} vertices, min Bernstein={float(min(edges)):.2e})!", flush=True)

    # Optimal 2D directions for rho_K5 = 0.38831 (taken from dirs_4d_k5.json pure-2D entries!)
    DIRS_2D_K5 = [
        (F('0.960'), F('0')), (F('0.968'), F('0.130')), (F('0.978'), F('0.262')),
        (F('1.010'), F('0.420')), (F('1.050'), F('0.606')), (F('1.180'), F('0.950')),
        (F('1.331'), F('1.331')), (F('2.788'), F('4.829')), (F('1.481'), F('5.529')),
        (F('0'), F('5.279')), (F('-1.223'), F('4.563')), (F('-2.275'), F('3.940')),
        (F('-3.459'), F('3.459')), (F('-3.616'), F('2.088')), (F('-3.350'), F('1.400')),
        (F('-3.079'), F('0.825')), (F('-2.990'), F('0.400')), (F('-2.940'), F('0')),
    ]
    H1_CERT = F(155, 1000)
    certify_2d_polygon_poly(DIRS_2D_K5, RHO_K5, [F(0), -C3_1, -C4_1, F(1)], H1_CERT, "Theorem A Case 1 (3 nmid N)")
    MARGIN1 = LHS1_RIG - H1_CERT * MFAC_K5
    assert MARGIN1 > 0
    print(f"  >>> THEOREM A CASE 1 (3 nmid N) EXACT RATIONAL MARGIN = +{float(MARGIN1):.6f} > 0 <<<", flush=True)

    # Optimal 2D directions for Theorem B (K=6, eta=43/50=0.86, rho_K6 = 0.45155)
    DIRS_2D_K6 = [
        (F('1.11'), F('0')), (F('1.13'), F('0.15')), (F('1.17'), F('0.31')),
        (F('1.23'), F('0.51')), (F('1.33'), F('0.77')), (F('1.56'), F('1.20')),
        (F('1.95'), F('1.95')), (F('2.80'), F('4.85')), (F('1.60'), F('5.95')),
        (F('0'), F('5.70')), (F('-1.45'), F('5.40')), (F('-2.75'), F('4.75')),
        (F('-4.10'), F('4.10')), (F('-4.35'), F('2.51')), (F('-4.00'), F('1.66')),
        (F('-3.65'), F('0.98')), (F('-3.52'), F('0.46')), (F('-3.48'), F('0')),
    ]
    H6_CERT = F(105, 1000)
    certify_2d_polygon_poly(DIRS_2D_K6, RHO_K6, [F(0), F(0), F(0), -C5_6, F(1)], H6_CERT, "Theorem B (K=6, eta=43/50)")
    MARGIN6 = LHS6_RIG - H6_CERT * MFAC_K6
    assert MARGIN6 > 0
    print(f"  >>> THEOREM B (K=6, eta=43/50=0.86) EXACT RATIONAL MARGIN = +{float(MARGIN6):.6f} > 0 <<<", flush=True)

    # ==============================================================================
    # SECTION 5: EXACT RATIONAL 4-BRANCH RUELLE + EXACT INTEGER 4D BRANCH-AND-BOUND
    #            (Theorem A Case 2: 3 | N, P_3(z, zt) = z^3 + z*zt^2 - (11/25)z^2 - (1/25)z)
    # ==============================================================================
    NODES_4D = 128
    SCALE_4D = 10**40
    H_SCALE_4D = 10**25
    ANGLES_4D = build_angle_table(4 * NODES_4D, 10**18)
    # Precompute exact intervals for cos(2pi*t), sin(2pi*t), cos(4pi*t), sin(4pi*t) at t = (i + k*N)/(4*N)
    # Notice idx = i + k*N in [0, 4*N - 1], and 2*idx mod (4*N) gives cos(4pi*t), sin(4pi*t)!
    Q4 = NODES_4D // 4

    def transfer4_upper(cx, cy, dx, dy):
        """Exact rational upper bound U/2 such that L_V^{(4)} h <= e^U h on all of [0,1]."""
        A1, B1, A2, B2 = cx - dx, cy - dy, cx + dx, cy + dy
        # Exact upper bound on exp(V((i + k*N)/(4*N))) for each branch k=0..3 and node i=0..N-1
        ws = [[0] * NODES_4D for _ in range(4)]
        max_vp = F(-10**9)
        vps = [[F(0)] * NODES_4D for _ in range(4)]
        for k in range(4):
            for i in range(NODES_4D):
                idx1 = i + k * NODES_4D
                idx2 = (2 * idx1) % (4 * NODES_4D)
                c1i, s1i = ANGLES_4D[idx1]
                c2i, s2i = ANGLES_4D[idx2]
                vp = max(A1*c1i[0], A1*c1i[1]) + max(B1*s1i[0], B1*s1i[1]) + max(A2*c2i[0], A2*c2i[1]) + max(B2*s2i[0], B2*s2i[1])
                vps[k][i] = vp
                if vp > max_vp: max_vp = vp
        # Shift potential by exact rational integer m_shift = floor(max_vp) so exp(vp - m_shift) <= e (no huge numbers!)
        m_shift = floor_f(max_vp)
        for k in range(4):
            for i in range(NODES_4D):
                ws[k][i] = ceil_f(SCALE_4D * exp_upper(vps[k][i] - m_shift))
        # Untrusted float power iteration to propose positive test vector h
        quad_scale = 4 * SCALE_4D
        wf = [[ws[k][i] / quad_scale for i in range(NODES_4D)] for k in range(4)]
        hf = [1.0] * NODES_4D
        for _ in range(65):
            h_next = [hf[(j + 1) % NODES_4D] for j in range(NODES_4D)]
            h_half = [sqrt(hf[j] * h_next[j]) for j in range(NODES_4D)]
            h_q1 = [sqrt(hf[j] * h_half[j]) for j in range(NODES_4D)]
            h_q3 = [sqrt(h_half[j] * h_next[j]) for j in range(NODES_4D)]
            g = [0.0] * NODES_4D
            for i in range(NODES_4D):
                m, r = divmod(i, 4)
                s = 0.0
                for k in range(4):
                    b = k * Q4 + m
                    hk = hf[b] if r == 0 else (h_q1[b] if r == 1 else (h_half[b] if r == 2 else h_q3[b]))
                    s += wf[k][i] * hk
                g[i] = s
            top = max(g)
            hf = [x / top for x in g]
        h = [max(1, int(x * H_SCALE_4D)) for x in hf]
        # Exact integer upper bounds for h^{3/4} h_next^{1/4}, h^{1/2} h_next^{1/2}, h^{1/4} h_next^{3/4}
        # Since h_q1 >= (h^3 h_next)^{1/4} <=> h_q1^2 >= h * h_half >= h * sqrt(h * h_next):
        h_next = [h[(j + 1) % NODES_4D] for j in range(NODES_4D)]
        h_half = [sqrt_ceil_int(h[j] * h_next[j]) for j in range(NODES_4D)]
        h_q1 = [sqrt_ceil_int(h[j] * h_half[j]) for j in range(NODES_4D)]
        h_q3 = [sqrt_ceil_int(h_half[j] * h_next[j]) for j in range(NODES_4D)]
        max_ratio = F(0)
        for i in range(NODES_4D):
            m, r = divmod(i, 4)
            num = 0
            for k in range(4):
                b = k * Q4 + m
                hk = h[b] if r == 0 else (h_q1[b] if r == 1 else (h_half[b] if r == 2 else h_q3[b]))
                num += ws[k][i] * hk
            rat = F(num, quad_scale * h[i])
            if rat > max_ratio:
                max_ratio = rat
        # Add exact continuum discretization loss: pi^2 / (32 * N^2) * (|A1| + |B1| + 4(|A2| + |B2|))
        loss = PI_UP_SIMPLE**2 * (abs(A1) + abs(B1) + 4 * (abs(A2) + abs(B2))) / (32 * NODES_4D * NODES_4D)
        # U_total = m_shift + log_upper(max_ratio) + loss; wait: handle max_ratio < 1 safely!
        if max_ratio >= 1:
            log_r = log_upper(max_ratio)
        else:
            log_r = -log_lower(F(1) / max_ratio)
        U_half = (F(m_shift) + log_r + loss) / 2
        return F(ceil_f(U_half * 10**9), 10**9)

    # Compute a separate upper bound for each reflected direction.
    with open(str(Path(__file__).resolve().parent / "dirs_4d_k5.json")) as f:
        raw_dirs4 = json.load(f, parse_float=F)

    print(f"[{time.time()-t0:.1f}s] Certifying 4-branch Ruelle halfplanes for {len(raw_dirs4)} directions and their reflections...", flush=True)
    hps_exact = []
    for vec in raw_dirs4:
        cx, cy, dx, dy = map(F, vec)
        # Certify EVERY symmetric image independently (no unverified symmetry assumption!)
        imgs = {(cx, cy, dx, dy), (cx, -cy, dx, -dy), (cx, cy, -dx, -dy), (cx, -cy, -dx, dy)}
        for (a, b, c, d) in sorted(imgs):
            u_half = transfer4_upper(a, b, c, d)
            hps_exact.append((a, b, c, d, u_half + RHO_K5))

    print(f"[{time.time()-t0:.1f}s] All {len(hps_exact)} exact rational 4D halfplanes certified!", flush=True)

    # Use the entire cube. Reflected directions have independently rounded upper
    # bounds, so the computed halfplane intersection need not be reflection invariant.
    S = 1 << 30
    # Convert halfplanes: a*x + b*y + c*xt + d*yt <= rhs
    # Check exact representability before converting the normals to integers.
    HP_DEN = 10**9
    HP_INT = []
    for (a, b, c, d, rhs) in hps_exact:
        assert all((value * HP_DEN).denominator == 1 for value in (a, b, c, d))
        ai = int(a * HP_DEN)
        bi = int(b * HP_DEN)
        ci = int(c * HP_DEN)
        di = int(d * HP_DEN)
        # Exact upper bound on rhs * HP_DEN * S:
        ri = floor_f(rhs * HP_DEN * S) + 1  # Wait: to be CONSERVATIVE (NEVER falsely prune!), round RHS UP!
        HP_INT.append((ai, bi, ci, di, ri))

    # Exact integer upper bound on |P_3(z, zt)| on a dyadic box with integer endpoints (x0,x1, y0,y1, xt0,xt1, yt0,yt1)
    # representing coordinates divided by S!
    # Using exact integer Taylor-2 bound with c4 = 11/25, c3 = 1/25, d5 = 1:
    #   Multiply P_3 by 25 * S^3 so ALL coefficients are EXACT INTEGERS!
    #   25*P3 = 25*z^3 + 25*z*zt^2 - 11*z^2 - z
    #   25*dP/dz = 75*z^2 + 25*zt^2 - 22*z - 1
    #   25*dP/dzt = 50*z*zt
    #   25*H_zz <= 150*z_max + 22
    #   25*H_zzt <= 50*zt_max
    #   25*H_ztzt <= 50*z_max
    # Target: 25 * |P3| < 25 * (4/25) = 4, i.e., scaled by S^3: < 4 * S^3!
    H2_CERT = F(4, 25)  # 0.160000 < 0.160867
    # Exact scaling: 25 * (4/25) = 4, so check exact_taylor2_upper_25S3(...) < 4 * S^3!
    TARGET_INT_40 = 40 * 4 * (S ** 3)

    def exact_taylor2_upper_25S3(x0, x1, y0, y1, xt0, xt1, yt0, yt1):
        # Round centers down and radii up to cover both endpoints at unit grid width.
        cx, cy = (x0 + x1) // 2, (y0 + y1) // 2
        cxt, cyt = (xt0 + xt1) // 2, (yt0 + yt1) // 2
        rx, ry = x1 - cx, y1 - cy
        rxt, ryt = xt1 - cxt, yt1 - cyt
        # Exact integer complex arithmetic at center (scaled by S):
        # z2 = (cx^2 - cy^2, 2*cx*cy) [scale S^2]
        z2r = cx*cx - cy*cy; z2i = 2*cx*cy
        # z3 = z * z2 [scale S^3]
        z3r = cx*z2r - cy*z2i; z3i = cx*z2i + cy*z2r
        # zt2 = (cxt^2 - cyt^2, 2*cxt*cyt) [scale S^2]
        zt2r = cxt*cxt - cyt*cyt; zt2i = 2*cxt*cyt
        # z*zt2 [scale S^3]
        zzt2r = cx*zt2r - cy*zt2i; zzt2i = cx*zt2i + cy*zt2r
        # 25*P3(center) [scale S^3]
        S2 = S * S
        pr = 25*(z3r + zzt2r) - 11*S*z2r - S2*cx
        pi = 25*(z3i + zzt2i) - 11*S*z2i - S2*cy
        abs_p = sqrt_ceil_int(pr*pr + pi*pi)  # >= 25*S^3 * |P3(c)|
        # 25*dP/dz(center) [scale S^2]
        dzr = 75*z2r + 25*zt2r - 22*S*cx - S2
        dzi = 75*z2i + 25*zt2i - 22*S*cy
        abs_dz = sqrt_ceil_int(dzr*dzr + dzi*dzi)  # >= 25*S^2 * |dP/dz(c)|
        # 25*dP/dzt(center) [scale S^2]
        dztr = 50*(cx*cxt - cy*cyt)
        dzti = 50*(cx*cyt + cy*cxt)
        abs_dzt = sqrt_ceil_int(dztr*dztr + dzti*dzti)  # >= 25*S^2 * |dP/dzt(c)|
        # Radii [scale S]: rz >= sqrt(rx^2 + ry^2), rzt >= sqrt(rxt^2 + ryt^2)
        rz = sqrt_ceil_int(rx*rx + ry*ry)
        rzt = sqrt_ceil_int(rxt*rxt + ryt*ryt)
        # z_max, zt_max [scale S]:
        xm = max(abs(x0), abs(x1)); ym = max(abs(y0), abs(y1))
        xtm = max(abs(xt0), abs(xt1)); ytm = max(abs(yt0), abs(yt1))
        z_max = sqrt_ceil_int(xm*xm + ym*ym)
        zt_max = sqrt_ceil_int(xtm*xtm + ytm*ytm)
        # Taylor-2 upper bound [scale S^3]:
        # 25*S^3 * |P3| <= abs_p + abs_dz*rz + abs_dzt*rzt + (75*z_max + 11*S)*rz^2 + 50*zt_max*rz*rzt + 25*z_max*rzt^2
        # Wait: check exact scale of each quadratic term!
        #   (1/2)*25*H_zz * rz^2 = (75*z_max/S + 11) * (rz/S)^2 * S^3 = (75*z_max + 11*S) * rz^2! EXACT!
        #   25*H_zzt * rz * rzt = (50*zt_max/S) * (rz/S) * (rzt/S) * S^3 = 50*zt_max * rz * rzt! EXACT!
        #   (1/2)*25*H_ztzt * rzt^2 = (25*z_max/S) * (rzt/S)^2 * S^3 = 25*z_max * rzt^2! EXACT!
        return abs_p + abs_dz*rz + abs_dzt*rzt + (75*z_max + 11*S)*rz*rz + 50*zt_max*rz*rzt + 25*z_max*rzt*rzt

    def box_pruned_exact(x0, x1, y0, y1, xt0, xt1, yt0, yt1):
        for (ai, bi, ci, di, ri) in HP_INT:
            mn = (ai*x0 if ai >= 0 else ai*x1) + (bi*y0 if bi >= 0 else bi*y1) + (ci*xt0 if ci >= 0 else ci*xt1) + (di*yt0 if di >= 0 else di*yt1)
            if mn > ri:
                return True
        return False

    print(f"[{time.time()-t0:.1f}s] Running 100% EXACT INTEGER 4D Taylor-2 branch-and-bound over [-1,1]^4...", flush=True)
    root = (-S, S, -S, S, -S, S, -S, S)
    stack = [root]
    pruned = accepted = splits = 0
    while stack:
        box = stack.pop()
        if box_pruned_exact(*box):
            pruned += 1
            continue
        ub = exact_taylor2_upper_25S3(*box)
        if 40 * ub < TARGET_INT_40:
            accepted += 1
            continue
        splits += 1
        assert splits <= 500000, f"Exceeded split cap at splits={splits}, box={[x/S for x in box]}, ub={ub/(25*S**3):.5f}"
        x0, x1, y0, y1, xt0, xt1, yt0, yt1 = box
        widths = (x1 - x0, y1 - y0, xt1 - xt0, yt1 - yt0)
        # Pick widest dimension
        dim = 0
        if widths[1] > widths[dim]: dim = 1
        if widths[2] > widths[dim]: dim = 2
        if widths[3] > widths[dim]: dim = 3
        assert widths[dim] >= 2, f"Reached sub-resolution box! pt={[(box[2*i]+box[2*i+1])/(2*S) for i in range(4)]}, ub={ub/(25*S**3):.6f}, hps_min={min((ri - ((ai*box[0] if ai>=0 else ai*box[1])+(bi*box[2] if bi>=0 else bi*box[3])+(ci*box[4] if ci>=0 else ci*box[5])+(di*box[6] if di>=0 else di*box[7])))/(HP_DEN*S) for ai,bi,ci,di,ri in HP_INT):.6f}"
        if dim == 0:
            m = (x0 + x1) >> 1
            stack.append((x0, m, y0, y1, xt0, xt1, yt0, yt1))
            stack.append((m, x1, y0, y1, xt0, xt1, yt0, yt1))
        elif dim == 1:
            m = (y0 + y1) >> 1
            stack.append((x0, x1, y0, m, xt0, xt1, yt0, yt1))
            stack.append((x0, x1, m, y1, xt0, xt1, yt0, yt1))
        elif dim == 2:
            m = (xt0 + xt1) >> 1
            stack.append((x0, x1, y0, y1, xt0, m, yt0, yt1))
            stack.append((x0, x1, y0, y1, m, xt1, yt0, yt1))
        else:
            m = (yt0 + yt1) >> 1
            stack.append((x0, x1, y0, y1, xt0, xt1, yt0, m))
            stack.append((x0, x1, y0, y1, xt0, xt1, m, yt1))

    MARGIN2 = LHS2_RIG - H2_CERT * MFAC_K5
    assert MARGIN2 > 0
    print(f"[{time.time()-t0:.1f}s] *** EXACT INTEGER 4D B&B COMPLETELY CERTIFIED |P3(z,zt)| < 4/25 = 0.16 on the certified halfplane intersection in [-1,1]^4! ***", flush=True)
    print(f"    splits={splits}, pruned={pruned}, accepted={accepted}", flush=True)
    print(f"  >>> THEOREM A CASE 2 (3 | N) EXACT RATIONAL MARGIN = +{float(MARGIN2):.6f} > 0 <<<", flush=True)
    print(f"\nALL EXACT RATIONAL ASSERTIONS PASSED IN {time.time()-t0:.1f}s!!", flush=True)


if __name__ == "__main__":
    main()

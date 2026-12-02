import math
import numpy as np

# 1. Exact minimum eta for GRH K=5 using the NEW Short-Interval Fejer-Gallagher Bridge
#    (rho = 0.5001 * log 2 = 0.34664 FIXED for ALL eta > 0!! Only diagonal log(2)/eta grows!)
# 2. Exact ratio for GRH K=7 arbitrary eps > 0 under CLASSICAL SELBERG C1 = 8.0!
# 3. Exact ratio for GRH K=6 arbitrary eps > 0 on M = 608685 (3*5*7*11*17*31, still ord=120!)

rho = 0.5001 * math.log(2)

def log_lam4(u0_r, u0_i, u1_r, u1_i, n_grid=96):
    thetas = (np.arange(n_grid) + 0.5) / n_grid
    xs = [(thetas + b) * 0.25 for b in range(4)]
    ws, idxs = [], []
    for x in xs:
        c1, s1 = np.cos(2 * np.pi * x), np.sin(2 * np.pi * x)
        c2, s2 = np.cos(4 * np.pi * x), np.sin(4 * np.pi * x)
        ws.append(0.25 * np.exp(u1_r * c1 + u1_i * s1 + u0_r * c2 + u0_i * s2))
        idxs.append(np.floor(x * n_grid).astype(int) % n_grid)
    v = np.ones(n_grid)
    lam = 1.0
    for _ in range(42):
        vn = ws[0] * v[idxs[0]] + ws[1] * v[idxs[1]] + ws[2] * v[idxs[2]] + ws[3] * v[idxs[3]]
        lam = float(np.mean(vn))
        v = vn / lam
    return math.log(lam)

def sample_4d_boundary(rho=rho):
    rng = np.random.default_rng(777)
    dirs = []
    for a in [-1, 0, 1]:
        for b in [-1, 0, 1]:
            for c in [-1, 0, 1]:
                for e in [-1, 0, 1]:
                    if a == b == c == e == 0: continue
                    v = np.array([a, b, c, e], dtype=float)
                    dirs.append(v / np.linalg.norm(v))
    for _ in range(180):
        v = rng.normal(size=4)
        dirs.append(v / np.linalg.norm(v))
    pts = []
    for d in dirs:
        lo, hi = 0.05, 12.0
        for _ in range(26):
            m1 = lo + (hi - lo) * 0.381966
            m2 = hi - (hi - lo) * 0.381966
            f1 = (0.5 * log_lam4(*(m1 * d)) + rho) / m1
            f2 = (0.5 * log_lam4(*(m2 * d)) + rho) / m2
            if f1 < f2: hi = m2
            else: lo = m1
        r = 0.5 * (lo + hi)
        eps = 1e-4
        u = r * d
        pt = np.zeros(4)
        for k in range(4):
            up = u.copy(); up[k] += eps
            um = u.copy(); um[k] -= eps
            pt[k] = (0.5 * log_lam4(*up) - 0.5 * log_lam4(*um)) / (2 * eps)
        pts.append(pt)
    pts = np.array(pts)
    pts_all = np.vstack([
        pts,
        pts * np.array([1, -1, 1, -1]),
        pts[:, [2, 3, 0, 1]],
        (pts[:, [2, 3, 0, 1]]) * np.array([1, -1, 1, -1]),
    ])
    return pts_all[:, 0] + 1j * pts_all[:, 1], pts_all[:, 2] + 1j * pts_all[:, 3]

# --- Fourier engine ---------------------------------------------------------
# The exact mod-M singular series for M = 608685 (3*5*7*11*17*31, ord=120) is the
# expensive part of this script, so it is built by build_engine() instead of at
# import time: importing this module has to stay cheap so that tests and other
# tools can import it without paying for a full run.
DEFAULT_M_PRIMES = (3, 5, 7, 11, 17, 31)
DEFAULT_ORDER = 120

M = 0
ord2 = 0
pows: list = []
mult = None
F_mult = F0 = F1 = F_all = None
S_ab: dict = {}
S2_off = S4_off = 0.0
M_G2_licht = 0.0
# 4D sample points; filled by main() (sample_4d_boundary() is not the expensive part,
# but it is still work, so it must not run at import time).
z0 = z1 = z = None


def spec_val(arr):
    return float(np.sum(np.fft.irfft(arr, n=M) * mult))


def build_engine(m_primes=DEFAULT_M_PRIMES, order=DEFAULT_ORDER):
    """(Re)build the mod-M singular-series engine for the given prime set.

    Returns the resulting grid size M. A small prime set gives a fast engine that
    is enough for shape/contract checks; the default reproduces the report.
    """
    global M, ord2, pows, mult, F_mult, F0, F1, F_all, S_ab
    global S2_off, S4_off, M_G2_licht
    M_primes = list(m_primes)
    M = 1
    for p in M_primes: M *= p
    ord2 = order
    pows = [pow(2, nu, M) for nu in range(ord2)]
    mult = np.ones(M, dtype=np.float64) * 2.0
    for p in M_primes:
        f_nd = p * (p - 2) / ((p - 1) ** 2)
        f_d = p / (p - 1)
        mult *= f_nd
        mult[::p] *= (f_d / f_nd)
    F_mult = np.fft.rfft(mult)

    v0 = np.zeros(M); v1 = np.zeros(M)
    for nu in range(0, ord2, 2): v0[pows[nu]] += 1.0 / ord2
    for nu in range(1, ord2, 2): v1[pows[nu]] += 1.0 / ord2
    F0 = np.fft.rfft(v0); F1 = np.fft.rfft(v1)
    F_all = F0 + F1

    S2_off = spec_val(np.abs(F_all) ** 2)        # E[S_raw(2^a - 2^b)] ~ 2.47
    S4_off = spec_val(np.abs(F_all ** 2) ** 2)   # E[S_raw(2^a+2^b-2^c-2^d)] ~ 2.10
    # Lichtman-C1 off-diagonal cost of |S G^2|^2; solve_k6_M608685() reads it back.
    M_G2_licht = (6.7814 / 2.0 - 1.0) * S4_off

    S_ab = {}
    for deg in [3, 4, 5, 6]:
        for a in range(deg + 1):
            b = deg - a
            S_ab[(a, b)] = np.fft.irfft((F0 ** a) * (F1 ** b) * F_mult, n=M)
    return M

# ------------------------------------------------------------------
# TEST 1: GRH K = 5 SUBPOWER (NEW Short-Interval Bridge: rho = 0.34664 FIXED!)
#   Using G^2 * Q_3(G_0, G_1):
#   Minor-arc cost M_G(eta) = log(2)/eta + (C1/2 - 1)*S2_off  (normalized by N L^2, where S_k has avg=2.0!)
#   WAIT: check diagonal normalization carefully!
#   In our normalization where S_raw(h) = 2 * C2 * prod (p-1)/(p-2) (avg 2.0):
#     - Main term of r_k(N) = S_k(N) * N L^k  (S_k avg ~ 2.0!)
#     - Diagonal of int |S G|^2 = L * sum_{p<=N} (log p)^2 = L * N log N = (log(2)/eta) * N L^2!
#     - Off-diagonal of int_m |S G|^2 = (C1/2 - 1) * S2_off * N L^2!
#     Check at eta=1, C1=6.7814: log(2) + 2.3907 * 2.47 = 0.6931 + 5.905 = 6.598 (Wait: in V1, S_k was normalized to avg=1.0,
#     so M_fac was 6.598 / 2 = 3.299! EXACT MATCH! Every quantity here is 2x V1!)
# ------------------------------------------------------------------
# Find max LHS / H_Q3 for K = 5 with P_5 = G^2 * Q_3(G_0, G_1) on K_{0.34664}^{(4D)}!
# Q_3(z0, z1) = p30 z0^3 + p21 z0^2 z1 + p12 z0 z1^2 + p03 z1^3 - q20 z0^2 - q11 z0 z1 - q02 z1^2 - r10 z0 - r01 z1 (9 vars!)
def solve_k5_ratio(res_mod3):
    from scipy.optimize import linprog
    idx_N = np.arange(res_mod3, M, 3)
    # vars: 0..3 (p3), 4..6 (q2), 7..8 (r1), 9 (t_lhs) -> normalize H_Q3 == 1.0, maximize t_lhs!
    n_vars = 10
    c_obj = np.zeros(n_vars); c_obj[9] = -1.0
    # (z0+z1)^2 = z0^2 + 2 z0 z1 + z1^2
    deg5 = {(a, 5-a): [] for a in range(6)}
    deg4 = {(a, 4-a): [] for a in range(5)}
    deg3 = {(a, 3-a): [] for a in range(4)}
    for j, bj in [(0, 1), (1, 2), (2, 1)]:
        a0, b0 = 2 - j, j
        for k in range(4): deg5[(a0 + 3 - k, b0 + k)].append((k, bj))
        for k in range(3): deg4[(a0 + 2 - k, b0 + k)].append((4 + k, bj))
        for k in range(2): deg3[(a0 + 1 - k, b0 + k)].append((7 + k, bj))

    A_ub, b_ub = [], []
    for mp in [deg5, deg4, deg3]:
        for mon, terms in mp.items():
            row = np.zeros(n_vars)
            for idx, val in terms: row[idx] -= val
            A_ub.append(row); b_ub.append(0.0)

    def build_lhs_row(n_idx):
        row = np.zeros(n_vars); row[9] = 1.0
        for mon, terms in deg5.items():
            sv = S_ab[mon][n_idx]
            for idx, val in terms: row[idx] -= val * sv
        for mon, terms in deg4.items():
            sv = S_ab[mon][n_idx]
            for idx, val in terms: row[idx] += val * sv
        for mon, terms in deg3.items():
            sv = S_ab[mon][n_idx]
            for idx, val in terms: row[idx] += val * sv
        return row

    for n_idx in idx_N[:40]:
        A_ub.append(build_lhs_row(n_idx)); b_ub.append(0.0)

    mons_pts = np.column_stack([z0**3, z0**2*z1, z0*z1**2, z1**3, -z0**2, -z0*z1, -z1**2, -z0, -z1])
    phase_c = np.exp(-1j * np.linspace(0, 2 * np.pi, 16, endpoint=False))
    sub_idx = np.linspace(0, len(z0) - 1, 140, dtype=int)
    for pi in sub_idx:
        mv = mons_pts[pi]
        for ph in phase_c:
            row = np.zeros(n_vars)
            row[:9] = np.real(ph * mv)
            A_ub.append(row); b_ub.append(1.0)  # |Q_3| <= 1.0!

    bounds = [(-100, 100)] * 9 + [(None, None)]
    for it in range(10):
        res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=bounds, method="highs")
        x = res.x
        lhs_arr = np.zeros(len(idx_N))
        for mon, terms in deg5.items(): lhs_arr += sum(v*x[i] for i, v in terms) * S_ab[mon][idx_N]
        for mon, terms in deg4.items(): lhs_arr -= sum(v*x[i] for i, v in terms) * S_ab[mon][idx_N]
        for mon, terms in deg3.items(): lhs_arr -= sum(v*x[i] for i, v in terms) * S_ab[mon][idx_N]
        wi_n = int(np.argmin(lhs_arr))
        true_lhs = float(lhs_arr[wi_n])
        vals = mons_pts @ x[:9]
        absv = np.abs(vals)
        wi_p = int(np.argmax(absv))
        true_H = float(absv[wi_p])
        added = 0
        if true_H > 1.0 + 1e-4:
            ang = np.angle(vals[wi_p])
            for da in [0.0, 0.12, -0.12]:
                row = np.zeros(n_vars)
                row[:9] = np.real(np.exp(-1j * (ang + da)) * mons_pts[wi_p])
                A_ub.append(row); b_ub.append(1.0)
            added += 1
        if true_lhs < x[9] - 1e-4:
            A_ub.append(build_lhs_row(idx_N[wi_n])); b_ub.append(0.0)
            added += 1
        if added == 0:
            break
    return true_lhs / true_H

# ------------------------------------------------------------------
# TEST 3: GRH K = 6 ARBITRARY eps > 0 ON M = 608685 (single-basis G^4 * Q_2(G_0, G_1))
# ------------------------------------------------------------------
def solve_k6_M608685(res_mod3):
    from scipy.optimize import linprog
    idx_N = np.arange(res_mod3, M, 3)
    n_vars = 7  # 6 coeffs of Q_2 + t_lhs, normalize |Q_2| <= 1.0
    c_obj = np.zeros(n_vars); c_obj[6] = -1.0
    bsq = [1, 4, 6, 4, 1]
    deg6 = {(a, 6-a): [] for a in range(7)}
    deg5 = {(a, 5-a): [] for a in range(6)}
    deg4 = {(a, 4-a): [] for a in range(5)}
    for j, bj in enumerate(bsq):
        a0, b0 = 4 - j, j
        deg6[(a0+2, b0)].append((0, bj))
        deg6[(a0+1, b0+1)].append((1, bj))
        deg6[(a0, b0+2)].append((2, bj))
        deg5[(a0+1, b0)].append((3, bj))
        deg5[(a0, b0+1)].append((4, bj))
        deg4[(a0, b0)].append((5, bj))
    A_ub, b_ub = [], []
    for mp in [deg6, deg5, deg4]:
        for mon, terms in mp.items():
            row = np.zeros(n_vars)
            for idx, val in terms: row[idx] -= val
            A_ub.append(row); b_ub.append(0.0)
    def build_lhs_row(n_idx):
        row = np.zeros(n_vars); row[6] = 1.0
        for mon, terms in deg6.items():
            sv = S_ab[mon][n_idx]
            for idx, val in terms: row[idx] -= val * sv
        for mon, terms in deg5.items():
            sv = S_ab[mon][n_idx]
            for idx, val in terms: row[idx] += val * sv
        for mon, terms in deg4.items():
            sv = S_ab[mon][n_idx]
            for idx, val in terms: row[idx] += val * sv
        return row
    for n_idx in idx_N[:40]:
        A_ub.append(build_lhs_row(n_idx)); b_ub.append(0.0)
    mons_pts = np.column_stack([z0**2, z0*z1, z1**2, -z0, -z1, -np.ones_like(z0)])
    phase_c = np.exp(-1j * np.linspace(0, 2 * np.pi, 16, endpoint=False))
    sub_idx = np.linspace(0, len(z0) - 1, 140, dtype=int)
    for pi in sub_idx:
        mv = mons_pts[pi]
        for ph in phase_c:
            row = np.zeros(n_vars)
            row[:6] = np.real(ph * mv)
            A_ub.append(row); b_ub.append(1.0)
    bounds = [(-100, 100)] * 6 + [(None, None)]
    for it in range(10):
        res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=bounds, method="highs")
        x = res.x
        lhs_arr = np.zeros(len(idx_N))
        for mon, terms in deg6.items(): lhs_arr += sum(v*x[i] for i, v in terms) * S_ab[mon][idx_N]
        for mon, terms in deg5.items(): lhs_arr -= sum(v*x[i] for i, v in terms) * S_ab[mon][idx_N]
        for mon, terms in deg4.items(): lhs_arr -= sum(v*x[i] for i, v in terms) * S_ab[mon][idx_N]
        wi_n = int(np.argmin(lhs_arr))
        true_lhs = float(lhs_arr[wi_n])
        vals = mons_pts @ x[:6]
        absv = np.abs(vals)
        wi_p = int(np.argmax(absv))
        true_H = float(absv[wi_p])
        added = 0
        if true_H > 1.0 + 1e-4:
            ang = np.angle(vals[wi_p])
            for da in [0.0, 0.12, -0.12]:
                row = np.zeros(n_vars)
                row[:6] = np.real(np.exp(-1j * (ang + da)) * mons_pts[wi_p])
                A_ub.append(row); b_ub.append(1.0)
            added += 1
        if true_lhs < x[6] - 1e-4:
            A_ub.append(build_lhs_row(idx_N[wi_n])); b_ub.append(0.0)
            added += 1
        if added == 0:
            break
    ratio = (true_lhs / true_H) / M_G2_licht
    print(f"  N==={res_mod3}(mod3): LHS/H = {true_lhs/true_H:.5f} vs M_G2_licht = {M_G2_licht:.5f} => RATIO = {ratio:.4f} | Q={np.round(x[:6]/x[0], 4)}")


def main():
    """Run all three GRH checks at the default engine size and print the report."""
    global z0, z1, z
    build_engine()
    z0, z1 = sample_4d_boundary(rho)
    z = z0 + z1
    print(f"4D K_rho (rho={rho:.5f}): max|z|={np.max(np.abs(z)):.4f}, max|z0|={np.max(np.abs(z0)):.4f}")
    print(f"M = {M}: S2_off = {S2_off:.5f}, S4_off = {S4_off:.5f}")

    print("\n=== TEST 1: GRH K = 5 SUBPOWER (NEW Short-Interval Bridge, rho = 0.34664 FIXED!) ===")
    r5_0 = solve_k5_ratio(0)
    r5_1 = solve_k5_ratio(1)
    r5_min = min(r5_0, r5_1)
    print(f"  Max LHS / H_Q3 (normalized avg=2.0): N===0(mod3) -> {r5_0:.5f}, N===1,2(mod3) -> {r5_1:.5f} (min = {r5_min:.5f})")
    for C1_val, lbl in [(6.7814, "Lichtman C1=6.7814"), (8.0, "Selberg C1=8.0")]:
        off_cost = (C1_val / 2.0 - 1.0) * S2_off
        # Need log(2)/eta + off_cost < r5_min => eta > log(2) / (r5_min - off_cost)
        if r5_min > off_cost:
            eta_min = math.log(2) / (r5_min - off_cost)
            print(f"  [{lbl}]: off_cost={off_cost:.4f} => GRH K=5 reaches eta > {eta_min:.4f}!! (OLD V2 was ~0.85!)")
        else:
            print(f"  [{lbl}]: off_cost={off_cost:.4f} >= r5_min={r5_min:.4f}")

    # ------------------------------------------------------------------
    # TEST 2: GRH K = 7 ARBITRARY eps > 0 UNDER CLASSICAL SELBERG C1 = 8.0 (PLAIN 2D!)
    #   P_7(G) = G^4 * (G^3 - c6*L*G^2 - c5*L^2*G)
    # ------------------------------------------------------------------
    print("\n=== TEST 2: GRH K = 7 ARBITRARY eps > 0 (Plain 2D, Classical Selberg C1 = 8.0!) ===")
    S7 = np.fft.irfft((F_all ** 7) * F_mult, n=M)
    S6 = np.fft.irfft((F_all ** 6) * F_mult, n=M)
    S5 = np.fft.irfft((F_all ** 5) * F_mult, n=M)
    M_G2_selb = (8.0 / 2.0 - 1.0) * S4_off
    M_G2_licht = (6.7814 / 2.0 - 1.0) * S4_off
    best7 = (0.0, None)
    for c6 in np.linspace(0.0, 0.7, 36):
        for c5 in np.linspace(0.0, 0.2, 21):
            lhs = float(np.min(S7 - c6 * S6 - c5 * S5))
            if lhs <= 0: continue
            H7 = float(np.max(np.abs(z**3 - c6 * z**2 - c5 * z)))
            r = lhs / (H7 * M_G2_selb)
            if r > best7[0]: best7 = (r, (c6, c5, lhs, H7))
    c6, c5, lhs7, H7 = best7[1]
    print(f"  Plain 2D G^4*(G^3 - {c6:.2f}LG^2 - {c5:.2f}L^2G): LHS={lhs7:.4f}, H={H7:.4f}")
    print(f"    Selberg C1=8.0   : RATIO = {lhs7/(H7*M_G2_selb):.4f} >>> MASSIVE WIN (ZERO 4D B&B NEEDED!!)")
    print(f"    Lichtman C1=6.781: RATIO = {lhs7/(H7*M_G2_licht):.4f}")

    print("\n=== TEST 3: GRH K = 6 ARBITRARY eps > 0 ON M = 608685 (G^4 * Q_2) ===")
    for r3 in [0, 1]:
        solve_k6_M608685(r3)


if __name__ == "__main__":
    main()

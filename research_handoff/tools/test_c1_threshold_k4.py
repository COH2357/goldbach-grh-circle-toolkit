import math
import numpy as np

# Compute the EXACT sieve constant threshold C1* (and implied distribution level theta* ~ 4/C1* or Chen-adjusted)
# needed by our FULL V2/V3 toolkit (mod-3 parity cone + even/odd sub-sum G_0, G_1 L^2 cost collapse!)
# to break:
#   1. GRH K = 4 (eta = 1, rho = 0.5001 * log 2)
#   2. GRH K = 3 (eta = 1, rho = 0.5001 * log 2)
#   3. Pure MPR K = 4 (eta = 1, rho = (7/12) * log 2)
#   4. GRH K = 5 at ARBITRARY eps > 0 (using |S G^2|^2 degree-4 sieve!)
#
# CRITICAL: Include ALL 4 degree-2 L^2 basis factors for K=4 (and K=3):
#   B0 = G   = z0 + z1
#   B1 = Gt  = z0 - z1
#   B2 = G0  = z0
#   B3 = G1  = z1
#   PLUS cross-term B_cross = G0 * G1 (Cauchy-Schwarz: sqrt(M(G0)*M(G1)) = M(G0)!!)
#   WAIT A SECOND!! CHECK THAT CROSS TERM!!
#   For K = 4: P_4(z0, z1) = z^2 Q_0 + zt^2 Q_1 + z0^2 Q_2 + z1^2 Q_3 + (z0*z1) Q_4!!
#   Where int_m |S|^2 |z0*z1| <= sqrt(int_m |S G0|^2 * int_m |S G1|^2) = int_m |S G0|^2!!
#   AND remember M(G0) = 1.1969 (in avg=1 norm, i.e., 2.3938 in avg=2 norm) vs M(G) = 3.253 (6.506 in avg=2 norm)!!
#   LET'S CHECK IF INCLUDING ALL 5 BASIS FACTORS (G^2, Gt^2, G0^2, G1^2, G0*G1) ALREADY LOWERS C1* FOR GRH K=4!!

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

def sample_4d_boundary(rho):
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
# The engine is the expensive part of this script (M = 3*5*7*17*31 = 55335 grid
# points plus every degree-2..4 singular-series table), so it is built by
# build_engine() instead of at import time: importing this module has to stay
# cheap so that tests and other tools can import it without a full run.
DEFAULT_M_PRIMES = (3, 5, 7, 17, 31)
DEFAULT_ORDER = 120

M = 0
ord2 = 0
pows: list = []
mult = None
F_mult = F0 = F1 = None
S_ab: dict = {}
pos_G = pos_Gt = pos_G0 = pos_G1 = 0.0
full_G = full_Gt = full_G0 = full_G1 = 0.0


def spec_val(arr):
    return float(np.sum(np.fft.irfft(arr, n=M) * mult))


def build_engine(m_primes=DEFAULT_M_PRIMES, order=DEFAULT_ORDER):
    """(Re)build the mod-M singular series engine for the given prime set.

    Returns the resulting grid size M. A small prime set gives a fast engine that
    is enough for shape/contract checks; the default reproduces the report.
    """
    global M, ord2, pows, mult, F_mult, F0, F1, S_ab
    global pos_G, full_G, pos_Gt, full_Gt, pos_G0, full_G0, pos_G1, full_G1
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

    S_ab = {}
    for deg in [2, 3, 4]:
        for a in range(deg + 1):
            b = deg - a
            S_ab[(a, b)] = np.fft.irfft((F0 ** a) * (F1 ** b) * F_mult, n=M)

    # Exact diagonal and off-diagonal (pos, full) constants (normalized avg=2.0, eta=1.0)
    # For G  = G0 + G1: diag = log(2), pos = full = S(|F0+F1|^2)
    # For Gt = G0 - G1: diag = log(2), pos = S(|F0|^2 + |F1|^2) (cross terms have negative sign -> dropped!), full = S(|F0-F1|^2)
    # For G0          : diag = 0.5*log(2), pos = full = S(|F0|^2)
    # For G1          : diag = 0.5*log(2), pos = full = S(|F1|^2)
    # For G0*G1 cross : Cauchy-Schwarz => cost = sqrt(M(G0) * M(G1)) = M(G0)!!
    pos_G,  full_G  = spec_val(np.abs(F0+F1)**2), spec_val(np.abs(F0+F1)**2)
    pos_Gt, full_Gt = spec_val(np.abs(F0)**2 + np.abs(F1)**2), spec_val(np.abs(F0-F1)**2)
    pos_G0, full_G0 = spec_val(np.abs(F0)**2), spec_val(np.abs(F0)**2)
    pos_G1, full_G1 = spec_val(np.abs(F1)**2), spec_val(np.abs(F1)**2)
    return M

log2 = math.log(2)

def M_costs_deg2(C1):
    m_G  = log2 + (C1 / 2.0) * pos_G  - full_G
    m_Gt = log2 + (C1 / 2.0) * pos_Gt - full_Gt
    m_G0 = 0.5 * log2 + (C1 / 2.0) * pos_G0 - full_G0
    m_G1 = 0.5 * log2 + (C1 / 2.0) * pos_G1 - full_G1
    m_01 = math.sqrt(m_G0 * m_G1)
    return [m_G, m_Gt, m_G0, m_G1, m_01]

# Basis polynomials (z0^2, z0*z1, z1^2):
B2_coeffs = [
    [1, 2, 1],   # 0: G^2
    [1, -2, 1],  # 1: Gt^2
    [1, 0, 0],   # 2: G0^2
    [0, 0, 1],   # 3: G1^2
    [0, 1, 0],   # 4: G0*G1 (Cauchy-Schwarz!)
]

def solve_k4_ratio(z0, z1, res_mod3, C1):
    from scipy.optimize import linprog
    idx_N = np.arange(res_mod3, M, 3)
    M_costs = M_costs_deg2(C1)
    K_b = 5
    # Each Q_k has 6 vars: c0 z0^2 + c1 z0 z1 + c2 z1^2 - c3 z0 - c4 z1 - c5
    n_vars = 6 * K_b + K_b + 1
    h_off = 6 * K_b
    t_var = n_vars - 1
    c_obj = np.zeros(n_vars); c_obj[t_var] = -1.0

    deg4 = {(a, 4-a): [] for a in range(5)}
    deg3 = {(a, 3-a): [] for a in range(4)}
    deg2 = {(a, 2-a): [] for a in range(3)}
    for k in range(K_b):
        base = 6 * k
        for j, bj in enumerate(B2_coeffs[k]):
            if bj == 0: continue
            a0, b0 = 2 - j, j
            deg4[(a0+2, b0)].append((base+0, bj))
            deg4[(a0+1, b0+1)].append((base+1, bj))
            deg4[(a0, b0+2)].append((base+2, bj))
            deg3[(a0+1, b0)].append((base+3, bj))
            deg3[(a0, b0+1)].append((base+4, bj))
            deg2[(a0, b0)].append((base+5, bj))

    A_ub, b_ub = [], []
    for mp in [deg4, deg3, deg2]:
        for mon, terms in mp.items():
            row = np.zeros(n_vars)
            for idx, val in terms: row[idx] -= val
            A_ub.append(row); b_ub.append(0.0)

    def build_lhs_row(n_idx):
        row = np.zeros(n_vars); row[t_var] = 1.0
        for mon, terms in deg4.items():
            sv = S_ab[mon][n_idx]
            for idx, val in terms: row[idx] -= val * sv
        for mon, terms in deg3.items():
            sv = S_ab[mon][n_idx]
            for idx, val in terms: row[idx] += val * sv
        for mon, terms in deg2.items():
            sv = S_ab[mon][n_idx]
            for idx, val in terms: row[idx] += val * sv
        return row

    for n_idx in idx_N[:30]:
        A_ub.append(build_lhs_row(n_idx)); b_ub.append(0.0)

    mons_pts = np.column_stack([z0**2, z0*z1, z1**2, -z0, -z1, -np.ones_like(z0)])
    phase_c = np.exp(-1j * np.linspace(0, 2 * np.pi, 12, endpoint=False))
    sub_idx = np.linspace(0, len(z0) - 1, 90, dtype=int)
    for pi in sub_idx:
        mv = mons_pts[pi]
        for ph in phase_c:
            rv = np.real(ph * mv)
            for k in range(K_b):
                row = np.zeros(n_vars)
                row[6*k : 6*k + 6] = rv
                row[h_off + k] = -1.0
                A_ub.append(row); b_ub.append(0.0)

    A_eq = np.zeros((1, n_vars))
    for k in range(K_b): A_eq[0, h_off + k] = M_costs[k]
    b_eq = np.array([1.0])
    bounds = [(-100, 100)] * (6 * K_b) + [(0, None)] * K_b + [(None, None)]

    for it in range(10):
        res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        x = res.x
        lhs_arr = np.zeros(len(idx_N))
        for mon, terms in deg4.items(): lhs_arr += sum(v*x[i] for i, v in terms) * S_ab[mon][idx_N]
        for mon, terms in deg3.items(): lhs_arr -= sum(v*x[i] for i, v in terms) * S_ab[mon][idx_N]
        for mon, terms in deg2.items(): lhs_arr -= sum(v*x[i] for i, v in terms) * S_ab[mon][idx_N]
        wi_n = int(np.argmin(lhs_arr))
        true_lhs = float(lhs_arr[wi_n])
        true_H = []
        added = 0
        for k in range(K_b):
            vals = mons_pts @ x[6*k : 6*k + 6]
            absv = np.abs(vals)
            wi = int(np.argmax(absv))
            true_H.append(float(absv[wi]))
            if absv[wi] > x[h_off + k] + 1e-4:
                ang = np.angle(vals[wi])
                for da in [0.0, 0.12, -0.12]:
                    row = np.zeros(n_vars)
                    row[6*k : 6*k + 6] = np.real(np.exp(-1j * (ang + da)) * mons_pts[wi])
                    row[h_off + k] = -1.0
                    A_ub.append(row); b_ub.append(0.0)
                added += 1
        if true_lhs < x[t_var] - 1e-4:
            A_ub.append(build_lhs_row(idx_N[wi_n])); b_ub.append(0.0)
            added += 1
        true_rhs = sum(M_costs[k] * true_H[k] for k in range(K_b))
        if added == 0:
            break
    return true_lhs / true_rhs, [(k, round(M_costs[k]*true_H[k], 3)) for k in range(K_b) if true_H[k] > 1e-4]

def main():
    """Run the C1 sweep at the default engine size and print the report."""
    build_engine()
    print("Sampling 4D K_rho for GRH (0.5001) and MPR (7/12)...")
    z0_g, z1_g = sample_4d_boundary(0.5001 * math.log(2))
    z0_m, z1_m = sample_4d_boundary((7.0/12.0 + 0.0005) * math.log(2))

    print("\n=== SWEEP OF C_1 FOR K = 4 (FULL 5-BASIS MOD-3 PARITY CONE: G^2, Gt^2, G0^2, G1^2, G0*G1) ===")
    for C1 in [6.7814, 6.2, 5.8, 5.5, 5.2, 5.0, 4.5, 4.0]:
        r_g0, act_g0 = solve_k4_ratio(z0_g, z1_g, 0, C1)
        r_g1, act_g1 = solve_k4_ratio(z0_g, z1_g, 1, C1)
        r_m0, _      = solve_k4_ratio(z0_m, z1_m, 0, C1)
        r_m1, _      = solve_k4_ratio(z0_m, z1_m, 1, C1)
        print(f"  C1={C1:6.4f} (theta~{4.0/C1:.3f}): GRH K=4 -> ({r_g0:.4f}, {r_g1:.4f}) {'WIN!!' if min(r_g0,r_g1)>1 else '     '} | MPR K=4 -> ({r_m0:.4f}, {r_m1:.4f}) {'WIN!!' if min(r_m0,r_m1)>1 else ''} | act={act_g0}")


if __name__ == "__main__":
    main()

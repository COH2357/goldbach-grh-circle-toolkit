import math
import numpy as np

# 1. Enhanced 4D LP for GRH K=6 arbitrary eps > 0:
#    Include B0 = G^2, B1 = G_tilde^2, B2 = G*G_tilde, B3 = G_0^2, B4 = G_0*G_1, B5 = G_1^2
#    PLUS cross-term B_cross = G^2 * (G*G_tilde) = (z0+z1)^3*(z0-z1) with Cauchy-Schwarz cost sqrt(M(B0)*M(B2))!
#    AND use M = 608685 (3*5*7*11*17*31, still ord=120!)
# 2. Also compute exact unconditional Short-Interval Fejer-Gallagher phase boundary:
#    eta * (6/5 - 11/6 * (1 - c(lam))) > 17/30  =>  c(lam) > 1 - (6/11)*(6/5 - 17/(30*eta))!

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
    for _ in range(200):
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
# The exact mod-M singular series (M = 3*5*7*17*31 = 55335 by default; the 608685
# variant is a different prime set) is the expensive part of this script, so it is
# built by build_engine() instead of at import time: importing this module has to
# stay cheap so that tests and other tools can import it without a full run.
DEFAULT_M_PRIMES = (3, 5, 7, 17, 31)
DEFAULT_ORDER = 120

M = 0
ord2 = 0
pows: list = []
mult = None
F_mult = F0 = F1 = None
S_ab: dict = {}
pos_G2 = full_G2 = 0.0
pos_Gt2 = full_Gt2 = 0.0
pos_GGt = full_GGt = 0.0
pos_G02 = full_G02 = 0.0
pos_G12 = full_G12 = 0.0


def spec_val(arr):
    return float(np.sum(np.fft.irfft(arr, n=M) * mult))


def build_engine(m_primes=DEFAULT_M_PRIMES, order=DEFAULT_ORDER):
    """(Re)build the mod-M singular-series engine for the given prime set.

    Returns the resulting grid size M. A small prime set gives a fast engine that
    is enough for shape/contract checks; the default reproduces the report.
    """
    global M, ord2, pows, mult, F_mult, F0, F1, S_ab
    global pos_G2, full_G2, pos_Gt2, full_Gt2, pos_GGt, full_GGt
    global pos_G02, full_G02, pos_G12, full_G12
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
    for deg in [4, 5, 6]:
        for a in range(deg + 1):
            b = deg - a
            S_ab[(a, b)] = np.fft.irfft((F0 ** a) * (F1 ** b) * F_mult, n=M)
    compute_costs_constants()
    return M

# 7 degree-4 basis factors:
# 0: G^4              = (z0+z1)^4
# 1: G_tilde^4        = (z0-z1)^4
# 2: (G*G_tilde)^2    = (z0^2-z1^2)^2
# 3: G^3*G_tilde      = (z0+z1)^3*(z0-z1)  [Cauchy-Schwarz: sqrt(M(G^2) * M(G*G_tilde))]
# 4: G*G_tilde^3      = (z0+z1)*(z0-z1)^3  [Cauchy-Schwarz: sqrt(M(G_tilde^2) * M(G*G_tilde))]
# 5: G_0^4            = z0^4
# 6: G_1^4            = z1^4
def compute_costs_constants():
    """Fill the five (pos, full) sieve constants read by get_M_costs()."""
    global pos_G2, full_G2, pos_Gt2, full_Gt2, pos_GGt, full_GGt
    global pos_G02, full_G02, pos_G12, full_G12
    pos_G2, full_G2 = spec_val(np.abs((F0+F1)**2)**2), spec_val(np.abs((F0+F1)**2)**2)
    pos_Gt2, full_Gt2 = spec_val(np.abs(F0**2+F1**2)**2 + np.abs(2*F0*F1)**2), spec_val(np.abs((F0-F1)**2)**2)
    pos_GGt, full_GGt = spec_val(np.abs(F0**2)**2 + np.abs(F1**2)**2), spec_val(np.abs(F0**2-F1**2)**2)
    pos_G02, full_G02 = spec_val(np.abs(F0**2)**2), spec_val(np.abs(F0**2)**2)
    pos_G12, full_G12 = spec_val(np.abs(F1**2)**2), spec_val(np.abs(F1**2)**2)

B_sq_coeffs = [
    [1, 4, 6, 4, 1],     # 0: (z0+z1)^4
    [1, -4, 6, -4, 1],   # 1: (z0-z1)^4
    [1, 0, -2, 0, 1],    # 2: (z0^2-z1^2)^2
    [1, 2, 0, -2, -1],   # 3: (z0+z1)^3*(z0-z1)
    [1, -2, 0, 2, -1],   # 4: (z0+z1)*(z0-z1)^3
    [1, 0, 0, 0, 0],     # 5: z0^4
    [0, 0, 0, 0, 1],     # 6: z1^4
]

def get_M_costs(C1_val):
    m0 = (C1_val / 2.0) * pos_G2 - full_G2
    m1 = (C1_val / 2.0) * pos_Gt2 - full_Gt2
    m2 = (C1_val / 2.0) * pos_GGt - full_GGt
    m3 = math.sqrt(m0 * m2)
    m4 = math.sqrt(m1 * m2)
    m5 = (C1_val / 2.0) * pos_G02 - full_G02
    m6 = (C1_val / 2.0) * pos_G12 - full_G12
    return [m0, m1, m2, m3, m4, m5, m6]

def solve_k6_enhanced(z0, z1, res_mod3, C1_val, label, print_poly=False):
    from scipy.optimize import linprog
    idx_N = np.arange(res_mod3, M, 3)
    M_costs = get_M_costs(C1_val)
    K_b = len(B_sq_coeffs)
    n_vars = 6 * K_b + K_b + 1
    h_off = 6 * K_b
    t_var = n_vars - 1
    c_obj = np.zeros(n_vars); c_obj[t_var] = -1.0

    deg6_map = {(a, 6 - a): [] for a in range(7)}
    deg5_map = {(a, 5 - a): [] for a in range(6)}
    deg4_map = {(a, 4 - a): [] for a in range(5)}
    for k in range(K_b):
        base = 6 * k
        bsq = B_sq_coeffs[k]
        for j in range(5):
            bj = bsq[j]
            if bj == 0: continue
            a0, b0 = 4 - j, j
            deg6_map[(a0 + 2, b0)].append((base + 0, bj))
            deg6_map[(a0 + 1, b0 + 1)].append((base + 1, bj))
            deg6_map[(a0, b0 + 2)].append((base + 2, bj))
            deg5_map[(a0 + 1, b0)].append((base + 3, bj))
            deg5_map[(a0, b0 + 1)].append((base + 4, bj))
            deg4_map[(a0, b0)].append((base + 5, bj))

    A_ub, b_ub = [], []
    for mp in [deg6_map, deg5_map, deg4_map]:
        for mon, terms in mp.items():
            row = np.zeros(n_vars)
            for idx, val in terms: row[idx] -= val
            A_ub.append(row); b_ub.append(0.0)

    def build_lhs_row(n_idx):
        row = np.zeros(n_vars); row[t_var] = 1.0
        for mon, terms in deg6_map.items():
            sv = S_ab[mon][n_idx]
            for idx, val in terms: row[idx] -= val * sv
        for mon, terms in deg5_map.items():
            sv = S_ab[mon][n_idx]
            for idx, val in terms: row[idx] += val * sv
        for mon, terms in deg4_map.items():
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

    for it in range(12):
        res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        x = res.x
        lhs_arr = np.zeros(len(idx_N))
        for mon, terms in deg6_map.items():
            coeff = sum(val * x[idx] for idx, val in terms)
            lhs_arr += coeff * S_ab[mon][idx_N]
        for mon, terms in deg5_map.items():
            coeff = sum(val * x[idx] for idx, val in terms)
            lhs_arr -= coeff * S_ab[mon][idx_N]
        for mon, terms in deg4_map.items():
            coeff = sum(val * x[idx] for idx, val in terms)
            lhs_arr -= coeff * S_ab[mon][idx_N]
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
                mv = mons_pts[wi]
                ang = np.angle(vals[wi])
                for da in [0.0, 0.12, -0.12]:
                    ph = np.exp(-1j * (ang + da))
                    row = np.zeros(n_vars)
                    row[6*k : 6*k + 6] = np.real(ph * mv)
                    row[h_off + k] = -1.0
                    A_ub.append(row); b_ub.append(0.0)
                added += 1
        if true_lhs < x[t_var] - 1e-4:
            A_ub.append(build_lhs_row(idx_N[wi_n])); b_ub.append(0.0)
            added += 1
        true_rhs = sum(M_costs[k] * true_H[k] for k in range(K_b))
        if added == 0:
            break

    ratio = true_lhs / true_rhs
    active = [(k, round(M_costs[k] * true_H[k], 3)) for k in range(K_b) if true_H[k] > 1e-4]
    print(f"  [{label}] N==={res_mod3}(mod3): RATIO = {ratio:.4f} {'>>> WIN!!!' if ratio > 1.0 else '(short)'} | active={active}")
    if print_poly:
        for k in range(K_b):
            if true_H[k] > 1e-4:
                # Normalize so leading coeff of B0 is ~1
                print(f"     B[{k}] Q={np.round(x[6*k:6*k+6], 4)} (H={true_H[k]:.5f}, cost={M_costs[k]:.4f})")
    return ratio

def main():
    """Run both enhanced-K6 checks at the default engine size and print the report."""
    build_engine()
    print("=== 1. ENHANCED GRH K=6 ARBITRARY eps > 0 (rho = 0.5001 * log 2) ===")
    z0_grh, z1_grh = sample_4d_boundary(0.5001 * math.log(2))
    for C1_val, lbl in [(6.7814, "Lichtman C1=6.7814"), (8.0, "Selberg C1=8.0")]:
        for r3 in [0, 1]:
            solve_k6_enhanced(z0_grh, z1_grh, r3, C1_val, lbl, print_poly=(C1_val == 6.7814))

    # 2. Check UNCONDITIONAL Short-Interval Fejer-Gallagher (Huxley 12/5 zero-density):
    #    eta * (6/5 - (11/6)*(1 - c(lam))) > 17/30
    #    => required c(lam) = 1 - (6/11)*(6/5 - 17/(30*eta)) + 0.001
    print("\n=== 2. UNCONDITIONAL SUBPOWER (Huxley 12/5 Short-Interval Bridge): c_req(eta) & K_min(eta) ===")
    # Compare against old unconditional boundary (MPR 7/12 => eta * c(lam) > 7/12 => c_req_old = (7/12)/eta)
    for eta in [0.85, 0.75, 0.65, 0.55, 0.50, 0.48]:
        c_new = 1.0 - (6.0 / 11.0) * (1.2 - 17.0 / (30.0 * eta))
        c_old = (7.0 / 12.0) / eta
        print(f"  eta={eta:.2f}: c_req_NEW(Huxley-FG) = {c_new:.4f} vs c_req_OLD(MPR) = {c_old:.4f} {'(OLD IMPOSSIBLE!)' if c_old >= 1.0 else ''}")


if __name__ == "__main__":
    main()

import math
import numpy as np

# MULTI-DEGREE POINTWISE L^2-MAJORANT LP FOR GRH K = 4 (NO algebraic divisibility restriction!!)
#
# Instead of factoring P_4 = B^2 * Q and taking sup |Q|, we allow ANY valid K=4 polynomial:
#   P_4(z0, z1) = sum_{a+b=4} W_{a,b} z0^a z1^b
#               - sum_{a+b=3} U_{a,b} z0^a z1^b
#               - sum_{a+b=2} V_{a,b} z0^a z1^b
#               (with W_{a,b} >= 0, U_{a,b} >= 0, V_{a,b} >= 0! Note NO degree-1 or degree-0 terms,
#                because every term must vanish to order >= 2 at (0,0) to be majorized by |F_k|^2!)
#
# And on ALL of K_{0.34664}^{(4D)} (BOTH boundary AND interior points!!), we enforce POINTWISE:
#   |P_4(z0, z1)| <= sum_{k} c_k * |F_k(z0, z1)|^2   (c_k >= 0!)
#
# where {F_k} includes ALL degree-1, degree-2, AND degree-3 physical-space L^2 sieve factors:
#   Deg 1 (|F|^2 is deg 2): G, G_tilde, G0, G1, |G0*G1| (via Cauchy-Schwarz!)
#   Deg 2 (|F|^2 is deg 4): G^2, G_tilde^2, G0^2 - G1^2, G0^2, G0*G1, G1^2
#   Deg 3 (|F|^2 is deg 6): G^3, G0^3, G1^3, G0^2*G1, G0*G1^2
#
# Notice:
#   int_{m \ E} |S^2 P_4(G0, G1)| <= sum_k c_k * int_m |S * F_k|^2 <= sum_k c_k * M_k(C_1) * N L^4 !!
#   (Normalize sum_k c_k * M_k(C_1) == 1.0, MAXIMIZE min_{N === r mod 3} LHS(N)!)
#   Wait: |P_4(z)| <= sum c_k |F_k(z)|^2 is LINEAR in (W, U, V, c_k) once we discretize phase Re(e^{-i phi} P_4(z)) <= sum c_k |F_k(z)|^2!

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

def sample_4d_body(rho=rho):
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
    bpts = []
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
        bpts.append(pt)
    bpts = np.array(bpts)
    bpts_sym = np.vstack([
        bpts,
        bpts * np.array([1, -1, 1, -1]),
        bpts[:, [2, 3, 0, 1]],
        (bpts[:, [2, 3, 0, 1]]) * np.array([1, -1, 1, -1]),
    ])
    # IMPORTANT: Because |P_4| - sum c_k |F_k|^2 is NOT subharmonic, include MANY interior scales!
    # Scales s in [0.02, 0.05, 0.1, 0.2, 0.35, 0.5, 0.65, 0.8, 0.92, 1.0] (since 0 is in K_rho and K_rho is convex!)
    all_pts = [bpts_sym]
    for s in [0.02, 0.08, 0.2, 0.35, 0.5, 0.65, 0.8, 0.92]:
        all_pts.append(s * bpts_sym[::2])
    # Also random convex combinations of boundary points to cover interior!
    for _ in range(1500):
        i1, i2 = rng.integers(0, len(bpts_sym), size=2)
        lam = rng.uniform(0.0, 1.0)
        sc = rng.uniform(0.05, 1.0)
        all_pts.append((sc * (lam * bpts_sym[i1] + (1 - lam) * bpts_sym[i2]))[None, :])
    P = np.vstack(all_pts)
    return P[:, 0] + 1j * P[:, 1], P[:, 2] + 1j * P[:, 3]

# --- Fourier engine ---------------------------------------------------------
# The exact mod-M singular series (M = 3*5*7*17*31 = 55335) is the expensive part
# of this script, so it is built by build_engine() instead of at import time:
# importing this module has to stay cheap so that tests and other tools can import
# it without paying for a full run. The sampled 4D points and the resulting basis
# table live in build_basis(), which main() calls after the engine is up.
DEFAULT_M_PRIMES = (3, 5, 7, 17, 31)
DEFAULT_ORDER = 120

M = 0
ord2 = 0
pows: list = []
mult = None
F_mult = F0 = F1 = Fall = Ftil = None
S_ab: dict = {}
# Sampled 4D points and the 14 basis majorants; filled by build_basis().
z0 = z1 = None
K_b = 0
basis_info: list = []
B_vals = None
M_pts = None


def spec_val(arr):
    return float(np.sum(np.fft.irfft(arr, n=M) * mult))


def build_engine(m_primes=DEFAULT_M_PRIMES, order=DEFAULT_ORDER):
    """(Re)build the mod-M singular-series engine for the given prime set.

    Returns the resulting grid size M. A small prime set gives a fast engine that
    is enough for shape/contract checks; the default reproduces the report.
    """
    global M, ord2, pows, mult, F_mult, F0, F1, Fall, Ftil, S_ab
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
    Fall = F0 + F1
    Ftil = F0 - F1

    S_ab = {}
    for deg in [2, 3, 4]:
        for a in range(deg + 1):
            b = deg - a
            S_ab[(a, b)] = np.fft.irfft((F0 ** a) * (F1 ** b) * F_mult, n=M)
    return M


def build_basis():
    """Sample K_rho^(4D) and fill the 14 basis majorants used by the LP."""
    global z0, z1, K_b, basis_info, B_vals, M_pts
    z0, z1 = sample_4d_body(rho)
    basis_info = [
        ("G",        np.abs(z0+z1)**2,         log2,     spec_val(np.abs(Fall)**2),                      spec_val(np.abs(Fall)**2)),
        ("Gt",       np.abs(z0-z1)**2,         log2,     spec_val(np.abs(F0)**2 + np.abs(F1)**2),        spec_val(np.abs(Ftil)**2)),
        ("G0",       np.abs(z0)**2,            0.5*log2, spec_val(np.abs(F0)**2),                        spec_val(np.abs(F0)**2)),
        ("G1",       np.abs(z1)**2,            0.5*log2, spec_val(np.abs(F1)**2),                        spec_val(np.abs(F1)**2)),
        ("G^2",      np.abs((z0+z1)**2)**2,    0.0,      spec_val(np.abs(Fall**2)**2),                   spec_val(np.abs(Fall**2)**2)),
        ("Gt^2",     np.abs((z0-z1)**2)**2,    0.0,      spec_val(np.abs(F0**2+F1**2)**2 + np.abs(2*F0*F1)**2), spec_val(np.abs(Ftil**2)**2)),
        ("G0^2-G1^2",np.abs(z0**2-z1**2)**2,   0.0,      spec_val(np.abs(F0**2)**2 + np.abs(F1**2)**2),  spec_val(np.abs(F0**2-F1**2)**2)),
        ("G0^2",     np.abs(z0**2)**2,         0.0,      spec_val(np.abs(F0**2)**2),                     spec_val(np.abs(F0**2)**2)),
        ("G0*G1",    np.abs(z0*z1)**2,         0.0,      spec_val(np.abs(F0*F1)**2),                     spec_val(np.abs(F0*F1)**2)),
        ("G1^2",     np.abs(z1**2)**2,         0.0,      spec_val(np.abs(F1**2)**2),                     spec_val(np.abs(F1**2)**2)),
        ("G^3",      np.abs((z0+z1)**3)**2,    0.0,      spec_val(np.abs(Fall**3)**2),                   spec_val(np.abs(Fall**3)**2)),
        ("G0^3",     np.abs(z0**3)**2,         0.0,      spec_val(np.abs(F0**3)**2),                     spec_val(np.abs(F0**3)**2)),
        ("G1^3",     np.abs(z1**3)**2,         0.0,      spec_val(np.abs(F1**3)**2),                     spec_val(np.abs(F1**3)**2)),
        ("G0^2*G1",  np.abs(z0**2*z1)**2,      0.0,      spec_val(np.abs(F0**2*F1)**2),                  spec_val(np.abs(F0**2*F1)**2)),
        ("G0*G1^2",  np.abs(z0*z1**2)**2,      0.0,      spec_val(np.abs(F0*F1**2)**2),                  spec_val(np.abs(F0*F1**2)**2)),
    ]

    K_b = len(basis_info)
    B_vals = np.column_stack([item[1] for item in basis_info])  # shape (N_pts, K_b)

    M_pts = np.column_stack([sgn * (z0 ** a) * (z1 ** b) for (a, b, sgn) in mon_list])  # shape (N_pts, 12)

# Build the 14 basis majorants |F_k(z0, z1)|^2 and their exact (diag, pos, full) sieve parameters!
log2 = math.log(2)
# Deg-1 factors (diag > 0)
# Deg-2 factors (diag = 0 as N -> inf)
# Deg-3 factors (diag = 0 as N -> inf)

# Polynomial monomials (12 total: 5 deg-4 W >= 0, 4 deg-3 subtracted U >= 0, 3 deg-2 subtracted V >= 0)
mon_list = [
    (4, 0, +1), (3, 1, +1), (2, 2, +1), (1, 3, +1), (0, 4, +1),
    (3, 0, -1), (2, 1, -1), (1, 2, -1), (0, 3, -1),
    (2, 0, -1), (1, 1, -1), (0, 2, -1),
]

def solve_multideg_k4(res_mod3, C1):
    from scipy.optimize import linprog
    idx_N = np.arange(res_mod3, M, 3)
    M_costs = [diag + (C1 / 2.0) * pos - full for (_, _, diag, pos, full) in basis_info]

    # Vars: 0..11 (W, U, V >= 0), 12..12+K_b-1 (c_k >= 0), last var = t_lhs
    n_vars = 12 + K_b + 1
    t_var = n_vars - 1
    c_obj = np.zeros(n_vars); c_obj[t_var] = -1.0

    A_ub, b_ub = [], []
    def build_lhs_row(n_idx):
        row = np.zeros(n_vars); row[t_var] = 1.0
        for i, (a, b, sgn) in enumerate(mon_list):
            row[i] = -sgn * S_ab[(a, b)][n_idx]
        return row

    for n_idx in idx_N[:40]:
        A_ub.append(build_lhs_row(n_idx)); b_ub.append(0.0)

    # Seed pointwise constraints on 300 diverse points (boundary + interior!)
    phase_c = np.exp(-1j * np.linspace(0, 2 * np.pi, 12, endpoint=False))
    seed_idx = np.linspace(0, len(z0) - 1, 260, dtype=int)
    for pi in seed_idx:
        mv = M_pts[pi]
        bv = B_vals[pi]
        for ph in phase_c:
            row = np.zeros(n_vars)
            row[:12] = np.real(ph * mv)
            row[12 : 12 + K_b] = -bv
            A_ub.append(row); b_ub.append(0.0)

    # Normalize sum_k c_k * M_costs[k] == 1.0
    A_eq = np.zeros((1, n_vars))
    for k in range(K_b): A_eq[0, 12 + k] = M_costs[k]
    b_eq = np.array([1.0])
    bounds = [(0, None)] * (12 + K_b) + [(None, None)]

    # Cutting-plane refinement over ALL points & ALL residues!
    for it in range(18):
        res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        x = res.x
        # Check exact LHS over all idx_N
        lhs_arr = np.zeros(len(idx_N))
        for i, (a, b, sgn) in enumerate(mon_list):
            lhs_arr += sgn * x[i] * S_ab[(a, b)][idx_N]
        wi_n = int(np.argmin(lhs_arr))
        true_lhs = float(lhs_arr[wi_n])

        # Check pointwise violation |P_4(z)| - sum c_k |F_k(z)|^2 over ALL sampled points!
        p_vals = M_pts @ x[:12]
        rhs_vals = B_vals @ x[12 : 12 + K_b]
        # Avoid dividing by 0 at origin: check absolute gap |P| - rhs AND relative ratio |P|/rhs where rhs > 1e-9
        gaps = np.abs(p_vals) - rhs_vals
        # Also check worst relative ratio where rhs > 1e-7
        rel = np.where(rhs_vals > 1e-7, np.abs(p_vals) / np.maximum(rhs_vals, 1e-12), 1.0)
        wi_rel = int(np.argmax(rel))
        wi_gap = int(np.argmax(gaps))
        max_rel = float(rel[wi_rel])

        added = 0
        # Add top 15 worst relative violators + top 5 worst absolute violators
        bad_idx = set()
        if max_rel > 1.0005:
            top_rel = np.argsort(rel)[-15:]
            for idx_p in top_rel:
                if rel[idx_p] > 1.0002:
                    bad_idx.add(int(idx_p))
        if gaps[wi_gap] > 1e-5:
            top_gap = np.argsort(gaps)[-5:]
            for idx_p in top_gap:
                if gaps[idx_p] > 1e-6:
                    bad_idx.add(int(idx_p))

        for idx_p in bad_idx:
            ang = np.angle(p_vals[idx_p])
            for da in [0.0, 0.15, -0.15]:
                row = np.zeros(n_vars)
                row[:12] = np.real(np.exp(-1j * (ang + da)) * M_pts[idx_p])
                row[12 : 12 + K_b] = -B_vals[idx_p]
                A_ub.append(row); b_ub.append(0.0)
            added += 1
        if true_lhs < x[t_var] - 1e-4:
            A_ub.append(build_lhs_row(idx_N[wi_n])); b_ub.append(0.0)
            added += 1
        if added == 0:
            break

    # True rigorous ratio = true_lhs / max_rel (scaling c_k by max_rel makes |P| <= rhs everywhere on grid!)
    true_ratio = true_lhs / max(1.0, max_rel)
    active = [(basis_info[k][0], round(M_costs[k] * x[12 + k], 3)) for k in range(K_b) if M_costs[k] * x[12 + k] > 0.005]
    return true_ratio, max_rel, active, x[:12]

def main():
    """Run the multi-degree K=4 sweep at the default engine size."""
    build_engine()
    build_basis()
    print(f"Sampled {len(z0)} boundary + interior points of K_rho^(4D).")
    print("\n=== MULTI-DEGREE POINTWISE L^2-MAJORANT LP FOR GRH K = 4 ===")
    for C1 in [6.7814, 6.40, 6.00, 5.80, 5.50]:
        r0, rel0, act0, p0 = solve_multideg_k4(0, C1)
        r1, rel1, act1, p1 = solve_multideg_k4(1, C1)
        print(f"  C1={C1:6.4f}: GRH K=4 -> N===0: {r0:.4f} (rel={rel0:.4f}), N===1,2: {r1:.4f} (rel={rel1:.4f}) {'>>> WIN!!' if min(r0,r1)>1.0 else ''}")
        print(f"     active(N===0): {act0}")
        print(f"     active(N===1): {act1}")


if __name__ == "__main__":
    main()

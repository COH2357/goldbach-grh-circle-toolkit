import math
import numpy as np

# Test the brand-new Pointwise L^2-Majorant trick (dropping algebraic divisibility!)
# on our TWO flagship tight Case-1 frontiers:
#   1. Pure-MPR Unconditional K = 5 (rho = 0.4044, zero #5705 weak 4th moment, zero GRH!)
#      |P_5(z0, z1)| <= c_G |G|^2 + c_Gt |Gt|^2 + c_0 |G0|^2 + c_1 |G1|^2
#   2. GRH Arbitrary-eps K = 6 (rho = 0.34664, down to exp((log N)^{1/2+delta})!)
#      |P_6(z0, z1)| <= c_0 |G^2|^2 + c_1 |Gt^2|^2 + c_2 |G0^2-G1^2|^2 + c_3 |G0^2|^2 + c_4 |G0*G1|^2 + c_5 |G1^2|^2

C1_licht = 6.7814
log2 = math.log(2)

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

def sample_4d_body(rho):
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
    all_pts = [bpts_sym]
    for s in [0.02, 0.08, 0.2, 0.35, 0.5, 0.65, 0.8, 0.92]:
        all_pts.append(s * bpts_sym[::2])
    for _ in range(1500):
        i1, i2 = rng.integers(0, len(bpts_sym), size=2)
        lam = rng.uniform(0.0, 1.0)
        sc = rng.uniform(0.05, 1.0)
        all_pts.append((sc * (lam * bpts_sym[i1] + (1 - lam) * bpts_sym[i2]))[None, :])
    P = np.vstack(all_pts)
    return P[:, 0] + 1j * P[:, 1], P[:, 2] + 1j * P[:, 3]

# --- Fourier engine ---------------------------------------------------------
# Building the engine is the expensive part of this script (M = 3*5*7*17*31 =
# 55335 by default), so it is a function rather than import-time work: importing
# this module has to stay cheap so that tests and other tools can pull in
# solve_pointwise() without paying for a full run. Call build_engine() before
# solve_pointwise(); main() does it with the defaults.
DEFAULT_M_PRIMES = (3, 5, 7, 17, 31)

S_ab: dict = {}
M = 0
ord2 = 120
pows: list = []
mult = None
F_mult = F0 = F1 = Fall = Ftil = None


def build_engine(m_primes=DEFAULT_M_PRIMES, order=120):
    """(Re)build the Fourier engine for the given modulus primes.

    Returns the resulting grid size M. Passing a smaller prime set yields a small,
    fast engine, which is enough for shape/contract checks; the default reproduces
    the numbers this script reports.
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
    Fall = F0 + F1; Ftil = F0 - F1

    S_ab = {}
    for deg in [2, 3, 4, 5, 6]:
        for a in range(deg + 1):
            b = deg - a
            S_ab[(a, b)] = np.fft.irfft((F0 ** a) * (F1 ** b) * F_mult, n=M)
    return M


def spec_val(arr):
    return float(np.sum(np.fft.irfft(arr, n=M) * mult))


def pointwise_ratios(lhs, rhs):
    ratios = np.full_like(rhs, np.inf)
    np.divide(lhs, rhs, out=ratios, where=rhs > 0)
    ratios[(rhs == 0) & (lhs == 0)] = 1.0
    return ratios


def solve_pointwise(z0, z1, mon_list, basis_info, res_mod3, *, holdout_count=0):
    from scipy.optimize import linprog
    # The last holdout_count rows only evaluate the candidate after fitting.
    fit_count = len(z0) - holdout_count
    if not 0 < fit_count <= len(z0):
        raise ValueError("holdout_count must leave at least one fitting point")
    idx_N = np.arange(res_mod3, M, 3)
    K_b = len(basis_info)
    n_m = len(mon_list)
    M_costs = [diag + (C1_licht / 2.0) * pos - full for (_, _, diag, pos, full) in basis_info]
    B_vals = np.column_stack([item[1] for item in basis_info])
    M_pts = np.column_stack([sgn * (z0 ** a) * (z1 ** b) for (a, b, sgn) in mon_list])
    # Scaling both sides leaves the constraints unchanged and keeps small points
    # near the origin visible to the LP solver's absolute feasibility tolerance.
    scale = np.maximum(np.max(np.abs(M_pts), axis=1), np.max(np.abs(B_vals), axis=1))
    scale[scale == 0] = 1.0
    M_pts /= scale[:, None]
    B_vals /= scale[:, None]

    M_check, B_check = M_pts[fit_count:], B_vals[fit_count:]
    M_pts, B_vals = M_pts[:fit_count], B_vals[:fit_count]

    n_vars = n_m + K_b + 1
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

    phase_c = np.exp(-1j * np.linspace(0, 2 * np.pi, 12, endpoint=False))
    seed_idx = np.linspace(0, fit_count - 1, 260, dtype=int)
    for pi in seed_idx:
        mv = M_pts[pi]; bv = B_vals[pi]
        for ph in phase_c:
            row = np.zeros(n_vars)
            row[:n_m] = np.real(ph * mv)
            row[n_m : n_m + K_b] = -bv
            A_ub.append(row); b_ub.append(0.0)

    A_eq = np.zeros((1, n_vars))
    for k in range(K_b): A_eq[0, n_m + k] = M_costs[k]
    b_eq = np.array([1.0])
    bounds = [(0, None)] * (n_m + K_b) + [(None, None)]

    for it in range(20):
        res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        x = res.x
        lhs_arr = np.zeros(len(idx_N))
        for i, (a, b, sgn) in enumerate(mon_list):
            lhs_arr += sgn * x[i] * S_ab[(a, b)][idx_N]
        wi_n = int(np.argmin(lhs_arr))
        true_lhs = float(lhs_arr[wi_n])

        p_vals = M_pts @ x[:n_m]
        rhs_vals = B_vals @ x[n_m : n_m + K_b]
        lhs_vals = np.abs(p_vals)
        rel = pointwise_ratios(lhs_vals, rhs_vals)
        gaps = lhs_vals - rhs_vals
        wi_rel = int(np.argmax(rel))
        max_rel = float(rel[wi_rel])
        added = 0
        bad_idx = set()
        if max_rel > 1.0005:
            for idx_p in np.argsort(rel)[-18:]:
                if rel[idx_p] > 1.0002: bad_idx.add(int(idx_p))
        if np.max(gaps) > 1e-5:
            for idx_p in np.argsort(gaps)[-6:]:
                if gaps[idx_p] > 1e-6: bad_idx.add(int(idx_p))
        for idx_p in bad_idx:
            ang = np.angle(p_vals[idx_p])
            for da in [0.0, 0.14, -0.14]:
                row = np.zeros(n_vars)
                row[:n_m] = np.real(np.exp(-1j * (ang + da)) * M_pts[idx_p])
                row[n_m : n_m + K_b] = -B_vals[idx_p]
                A_ub.append(row); b_ub.append(0.0)
            added += 1
        if true_lhs < x[t_var] - 1e-4:
            A_ub.append(build_lhs_row(idx_N[wi_n])); b_ub.append(0.0)
            added += 1
        if added == 0:
            break
    if holdout_count:
        ratios = pointwise_ratios(np.abs(M_check @ x[:n_m]), B_check @ x[n_m : n_m + K_b])
        check_rel = float(np.max(ratios))
        print(f"    N={res_mod3} mod 3 | max |P|/RHS: fit={max_rel:.6f} holdout={check_rel:.6f}")
        max_rel = max(max_rel, check_rel)
    # A negative majorant, or a zero majorant with nonzero |P|, cannot
    # be repaired by any finite rescaling of the candidate.
    true_ratio = true_lhs / max(1.0, max_rel) if math.isfinite(max_rel) else math.nan
    active = [(basis_info[k][0], round(M_costs[k] * x[n_m + k], 3)) for k in range(K_b) if M_costs[k] * x[n_m + k] > 0.005]
    return true_ratio, max_rel, active

def main():
    """Run both flagship frontiers at the default engine size."""
    build_engine()
    # 1. Pure-MPR Unconditional K = 5 (rho = 0.4044)
    print("=== 1. PURE-MPR UNCONDITIONAL K = 5 (rho = 0.4044) — POINTWISE L^2-MAJORANT ===")
    z0_m, z1_m = sample_4d_body(0.4044)
    mon_k5 = (
        [(a, 5-a, +1) for a in range(6)]
        + [(a, 4-a, -1) for a in range(5)]
        + [(a, 3-a, -1) for a in range(4)]
        + [(a, 2-a, -1) for a in range(3)]
    )
    bas_deg2_m = [
        ("G",  np.abs(z0_m+z1_m)**2, log2,     spec_val(np.abs(Fall)**2),                      spec_val(np.abs(Fall)**2)),
        ("Gt", np.abs(z0_m-z1_m)**2, log2,     spec_val(np.abs(F0)**2 + np.abs(F1)**2),        spec_val(np.abs(Ftil)**2)),
        ("G0", np.abs(z0_m)**2,      0.5*log2, spec_val(np.abs(F0)**2),                        spec_val(np.abs(F0)**2)),
        ("G1", np.abs(z1_m)**2,      0.5*log2, spec_val(np.abs(F1)**2),                        spec_val(np.abs(F1)**2)),
    ]
    for r3 in [0, 1]:
        rat, rel, act = solve_pointwise(z0_m, z1_m, mon_k5, bas_deg2_m, r3)
        print(f"  N==={r3}(mod3): RATIO = {rat:.4f} (rel={rel:.4f}) | active={act}   [OLD V2 algebraic-div was ~1.015 / 1.011]")

    # 2. GRH Arbitrary-eps K = 6 (rho = 0.5001 * log 2 = 0.34664)
    print("\n=== 2. GRH ARBITRARY-eps K = 6 (rho = 0.34664) — POINTWISE DEGREE-4 L^2-MAJORANT ===")
    z0_g, z1_g = sample_4d_body(0.5001 * log2)
    mon_k6 = (
        [(a, 6-a, +1) for a in range(7)]
        + [(a, 5-a, -1) for a in range(6)]
        + [(a, 4-a, -1) for a in range(5)]
    )
    bas_deg4_g = [
        ("G^2",       np.abs((z0_g+z1_g)**2)**2,  0.0, spec_val(np.abs(Fall**2)**2),                               spec_val(np.abs(Fall**2)**2)),
        ("Gt^2",      np.abs((z0_g-z1_g)**2)**2,  0.0, spec_val(np.abs(F0**2+F1**2)**2 + np.abs(2*F0*F1)**2),      spec_val(np.abs(Ftil**2)**2)),
        ("G0^2-G1^2", np.abs(z0_g**2-z1_g**2)**2, 0.0, spec_val(np.abs(F0**2)**2 + np.abs(F1**2)**2),              spec_val(np.abs(F0**2-F1**2)**2)),
        ("G0^2",      np.abs(z0_g**2)**2,         0.0, spec_val(np.abs(F0**2)**2),                                 spec_val(np.abs(F0**2)**2)),
        ("G0*G1",     np.abs(z0_g*z1_g)**2,       0.0, spec_val(np.abs(F0*F1)**2),                                 spec_val(np.abs(F0*F1)**2)),
        ("G1^2",      np.abs(z1_g**2)**2,         0.0, spec_val(np.abs(F1**2)**2),                                 spec_val(np.abs(F1**2)**2)),
    ]
    for r3 in [0, 1]:
        rat, rel, act = solve_pointwise(z0_g, z1_g, mon_k6, bas_deg4_g, r3)
        print(f"  N==={r3}(mod3): RATIO = {rat:.4f} (rel={rel:.4f}) | active={act}   [OLD algebraic-div was 1.0201 / 1.0045]")



if __name__ == "__main__":
    main()

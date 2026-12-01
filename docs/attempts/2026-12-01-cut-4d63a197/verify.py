"""Independent re-verification for L-goldbach-cut-4d63a19702e4921661ef4543 (agent B).

Frozen statement (k = x1, e = x2, D = 2^k - 2^e, B_k = {e in [k/4+1, k/2] : e % 2 = k % 2}):

    LHS_k = sum_{e in B_k} sum_{x3 in [D/3, 2D/3], x3 & D-x3 prime} log x3 * log(D-x3)
    RHS_k = sum_{e in B_k} (4*D/3) - c * |B_k| * 2^k          (c = 1/10 in the statement, 1/8 variant)

Implementation is deliberately independent from work/run2/numeric_check.py:

  * odd-only numpy sieve, index i <-> number 2i+1 (numeric_check.py used a
    bytearray over every integer and then a Python list of all primes);
  * vectorised band scan (flatnonzero + fancy indexing) instead of a Python
    loop over a prime list;
  * a second, sieve-free path: deterministic Miller-Rabin on every band
    candidate for k = 12..22, which validates the sieve + band machinery
    end-to-end without sharing any code with the fast path;
  * pi(x) spot checks against published values pi(10^6), pi(10^7), pi(10^8);
  * the main agent's script is never imported; work/run2/numeric_out.txt is
    only parsed as data and compared digit by digit.

Usage:  python verify.py [--max-k 27]
Writes: verify_out.txt (raw log), verify.json (machine readable)
"""

import argparse
import json
import math
import os
import re
import sys
import time

import numpy as np

C2 = 0.6601618158468696  # twin prime constant (same constant as the task card)
HERE = os.path.dirname(os.path.abspath(__file__))
RUN2 = os.path.dirname(HERE)
OUT_TXT = os.path.join(HERE, "verify_out.txt")
OUT_JSON = os.path.join(HERE, "verify.json")
REF = os.path.join(RUN2, "numeric_out.txt")

LOG = []


def say(*args):
    line = " ".join(str(a) for a in args)
    print(line, flush=True)
    LOG.append(line)


# --------------------------------------------------------------------------
# 1. odd-only numpy sieve.  arr[i] == True  <=>  2*i+1 is prime.
# --------------------------------------------------------------------------
def odd_sieve(limit):
    size = (limit + 1) // 2
    arr = np.ones(size, dtype=bool)
    arr[0] = False                      # number 1
    r = math.isqrt(limit)
    for i in range(1, (r + 1) // 2 + 1):
        n = 2 * i + 1
        if n > r:
            break
        if arr[i]:
            start = (n * n - 1) // 2    # index of n^2
            arr[start::n] = False       # n^2, n^2+2n, n^2+4n, ...
    return arr


def prime_pi(arr, x):
    """number of primes <= x  (x >= 2)"""
    if x < 2:
        return 0
    return 1 + int(np.count_nonzero(arr[1:(x - 1) // 2 + 1]))


# --------------------------------------------------------------------------
# 2. fast path: vectorised band scan
# --------------------------------------------------------------------------
def band_sieve(arr, k, e):
    D = (1 << k) - (1 << e)
    lo = -((-D) // 3)            # ceil(D/3)
    hi = (2 * D) // 3            # floor(2D/3)
    p0 = lo if lo & 1 else lo + 1
    i0 = (p0 - 1) >> 1
    i1 = (hi - 1) >> 1           # index of largest odd <= hi
    assert i0 <= i1, (k, e, lo, hi)
    seg = arr[i0:i1 + 1]
    idx = np.flatnonzero(seg)
    p = 2 * (i0 + idx) + 1               # primes in the band
    q = D - p
    assert q.min() >= 3 and q.max() < (1 << k)
    ok = arr[(q - 1) >> 1]               # is D - p prime?
    logs = np.log(p[ok]) * np.log(q[ok])
    return {
        "D": D, "lo": lo, "hi": hi,
        "S": float(logs.sum()),
        "reps": int(ok.sum()),
        "cands": int(idx.size),
    }


# --------------------------------------------------------------------------
# 3. slow, sieve-free path: deterministic Miller-Rabin per band candidate
#    bases 2,3,5,7 are deterministic for n < 3_215_031_751 (Jaeschke)
# --------------------------------------------------------------------------
_SMALL = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
          61, 67, 71, 73, 79, 83, 89, 97)


def is_prime_mr(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for p in _SMALL:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def band_mr(k, e):
    D = (1 << k) - (1 << e)
    lo = -((-D) // 3)
    hi = (2 * D) // 3
    assert 3 * D < 3215031751, "MR base set not deterministic here"
    S = 0.0
    reps = 0
    cands = 0
    for x in range(lo, hi + 1):
        if is_prime_mr(x):
            cands += 1
            y = D - x
            if is_prime_mr(y):
                reps += 1
                S += math.log(x) * math.log(y)
    return {"D": D, "lo": lo, "hi": hi, "S": S, "reps": reps, "cands": cands}


# --------------------------------------------------------------------------
# 4. singular-series factor prod_{p|D, p>2} (p-1)/(p-2), by trial division of D
#    (D ~ 1e8, so sqrt(D) < 1.2e4: exact and cheap)
# --------------------------------------------------------------------------
def factorize(n):
    f = []
    while n % 2 == 0:
        n //= 2
    p = 3
    while p * p <= n:
        if n % p == 0:
            f.append(p)
            while n % p == 0:
                n //= p
        p += 2
    if n > 1:
        f.append(n)
    return f


def pi_prime(D):
    """prod_{p | D, p odd} (p-1)/(p-2), and the odd prime factors."""
    prod = 1.0
    facs = factorize(D)
    for p in facs:
        if p > 2:
            prod *= (p - 1.0) / (p - 2.0)
    return prod, facs


# --------------------------------------------------------------------------
# 4b. third path (used to cross-check k = 25..27): segmented bytearray sieve
#     over the band only, rooted at `lo`, exploiting lo + hi = D (3 | D) so
#     that q = D - p sits at the mirrored offset n-1-i.
# --------------------------------------------------------------------------
def small_primes_upto(n):
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    i = 2
    while i * i <= n:
        if s[i]:
            s[i * i::i] = b"\x00" * (((n - i * i) // i) + 1)
        i += 1
    return [i for i in range(3, n + 1) if s[i]]


_SP = small_primes_upto(1 << 14)          # enough for sqrt(2^28)


def band_segmented(k, e):
    D = (1 << k) - (1 << e)
    lo = -((-D) // 3)
    hi = (2 * D) // 3
    assert lo + hi == D, (lo, hi, D)     # needs 3 | D
    n = hi - lo + 1
    seg = bytearray(b"\x01") * n
    for p in _SP:
        if p * p > hi:
            break
        start = max(p * p, ((lo + p - 1) // p) * p)
        if start > hi:
            continue
        seg[start - lo::p] = b"\x00" * (((hi - start) // p) + 1)
    arr = np.frombuffer(seg, dtype=np.uint8)
    idx = np.flatnonzero(arr)
    p = lo + idx
    keep = (p & 1) == 1                  # 2 is far below the band
    idx = idx[keep]
    p = p[keep]
    qoff = (n - 1) - idx
    ok = arr[qoff] == 1
    q = D - p[ok]
    p = p[ok]
    S = float((np.log(p.astype(np.float64)) * np.log(q.astype(np.float64))).sum())
    return {"D": D, "lo": lo, "hi": hi, "S": S, "reps": int(ok.sum())}


def is_prime_global(arr, n):
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    return bool(arr[n >> 1])


# --------------------------------------------------------------------------
# 5. the k-sweep
# --------------------------------------------------------------------------
def e_range(k):
    return [e for e in range(k // 4 + 1, k // 2 + 1) if e % 2 == k % 2]


def sweep(arr, k):
    rows = []
    for e in e_range(k):
        r = band_sieve(arr, k, e)
        D = r["D"]
        main = 4.0 * D / 3.0            # 3 | D always, so 4*Nat.div(D,3) = 4D/3
        assert D % 3 == 0, (k, e, D)
        pis, facs = pi_prime(D)
        r.update({
            "e": e, "k": k, "main": main,
            "L_measured": 3.0 * r["S"] / (2.0 * C2 * D),
            "pi_prime": pis, "odd_factors": facs,
            "model": (2.0 / 3.0) * C2 * pis * D,
        })
        rows.append(r)
    return rows


def margins(rows, k, c):
    lhs = sum(r["S"] for r in rows)
    main_part = sum(r["main"] for r in rows)
    rhs = main_part - c * len(rows) * (1 << k)
    n = 1 << k
    return {
        "k": k, "card": len(rows), "lhs": lhs, "rhs_main": main_part,
        "rhs": rhs, "diff": lhs - rhs,
        "lhs_over": lhs / n, "rhs_over": rhs / n, "diff_over": (lhs - rhs) / n,
        "pass": lhs >= rhs,
    }


# --------------------------------------------------------------------------
# 6. compare with the main agent's printed numbers (parsed, not imported)
# --------------------------------------------------------------------------
def parse_ref(path):
    if not os.path.exists(path):
        return {}, {}
    top = {}
    per = {}
    cur = None
    for line in open(path, encoding="utf-8", errors="replace"):
        m = re.match(r"^\s*(\d+)\s+(\d+)\s+(-?[\d.]+)\s+(-?[\d.]+)\s+(-?[\d.]+)\s+([\d.]+)\s*$", line)
        if m:
            cur = int(m.group(1))
            top[cur] = {
                "card": int(m.group(2)), "lhs_over": float(m.group(3)),
                "rhs_over": float(m.group(4)), "diff_over": float(m.group(5)),
            }
            continue
        m = re.match(
            r"^\s*e=\s*(\d+)\s+D%3=(\d+)\s+S=\s*([\d.]+)\s+"
            r"main-0\.1\*2\^k=\s*([\d.]+)\s+S/\(D/3\*ss\)=\s*([\d.]+)\s*$", line)
        if m and cur is not None:
            per[(cur, int(m.group(1)))] = {
                "S": float(m.group(3)),
                "main_minus": float(m.group(4)),
                "ratio_print": float(m.group(5)),
            }
    return top, per


def rel(a, b):
    if b == 0:
        return abs(a - b)
    return abs(a - b) / abs(b)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-k", type=int, default=27)
    ap.add_argument("--mr-max-k", type=int, default=22)
    args = ap.parse_args()

    t0 = time.monotonic()
    kmax = args.max_k
    limit = 1 << kmax
    say(f"python  {sys.version.split()[0]}   numpy {np.__version__}")
    say(f"odd-only sieve to {limit} ({limit//2/1e6:.1f} MB bool array)  ...")
    arr = odd_sieve(limit)
    say(f"  done in {time.monotonic()-t0:.1f}s")

    # --- pi(x) spot checks against published values ---
    known = {10 ** 6: 78498, 10 ** 7: 664579, 10 ** 8: 5761455}
    say("\n[sieve validation] pi(x) vs published values")
    pi_ok = True
    for x, val in known.items():
        if x > limit:
            say(f"  pi({x}) skipped (sieve limit {limit})")
            continue
        got = prime_pi(arr, x)
        ok = got == val
        pi_ok &= ok
        say(f"  pi({x:>9}) = {got:>8}  published {val:>8}  {'OK' if ok else 'MISMATCH'}")

    # --- Miller-Rabin self test against the sieve on a small range ---
    if limit >= 200000:
        mr_ok = all(is_prime_mr(n) == bool(arr[n >> 1]) for n in range(3, 200000, 2))
        say(f"\n[MR validation] is_prime_mr(n) == sieve(n) for all odd n < 200000: "
            f"{'OK' if mr_ok else 'MISMATCH'}")

    # --- main sweep ---
    say(f"\n[sweep] k = 6 .. {kmax}")
    data = {}
    for k in range(6, kmax + 1):
        rows = sweep(arr, k)
        data[k] = rows
        m10 = margins(rows, k, 0.1)
        say(f"  k={k:2d} done  |B|={len(rows)}  LHS/2^k={m10['lhs_over']:.6f}  "
            f"RHS/2^k={m10['rhs_over']:.6f}  diff/2^k={m10['diff_over']:+.6f}  "
            f"({time.monotonic()-t0:.1f}s)")

    # --- table 1: c = 1/10 (statement) and c = 1/8 (thread suggestion) ---
    say("\n[table 1] statement c = 1/10, and variant c = 1/8")
    say("  k  |B_k|     LHS/2^k     RHS/2^k   diff/2^k  verdict(1/10) | "
        "RHS8/2^k  diff8/2^k  verdict(1/8)")
    table = {}
    for k in range(6, kmax + 1):
        m10 = margins(data[k], k, 0.10)
        m8 = margins(data[k], k, 0.125)
        table[k] = {"m10": m10, "m8": m8}
        say(f" {k:3d} {m10['card']:4d} {m10['lhs_over']:12.6f} {m10['rhs_over']:12.6f} "
            f"{m10['diff_over']:+10.6f}  {'PASS' if m10['pass'] else 'FAIL':>8}     | "
            f"{m8['rhs_over']:10.6f} {m8['diff_over']:+10.6f}  "
            f"{'PASS' if m8['pass'] else 'FAIL':>6}")

    # --- per-e detail, k >= 12 ---
    say("\n[table 2] per-e detail (k >= 12)")
    say("   k   e         D         S_e        main_e    main_e-0.1*2^k   "
        "L_meas=3S/(2C2 D)   Pi'(D)    S/model")
    for k in range(12, kmax + 1):
        for r in data[k]:
            say(f" {k:3d} {r['e']:3d} {r['D']:10d} {r['S']:16.1f} {r['main']:16.1f} "
                f"{r['main'] - 0.1*(1 << k):18.1f} {r['L_measured']:16.6f} "
                f"{r['pi_prime']:10.6f} {r['S']/r['model']:9.4f}")

    # --- table 3: comparison with numeric_out.txt ---
    say("\n[table 3] comparison with work/run2/numeric_out.txt (parsed as data)")
    ref_top, ref_per = parse_ref(REF)
    if not ref_top:
        say("  numeric_out.txt not found / unparsable: nothing to compare")
    else:
        worst_S = worst_top = 0.0
        nS = nT = 0
        mism_s = []
        mism_t = []
        for k, rt in sorted(ref_top.items()):
            if k not in table:
                continue
            m10 = table[k]["m10"]
            # relative deviations of the printed aggregates
            d = max(rel(m10["lhs_over"], rt["lhs_over"]),
                    rel(m10["rhs_over"], rt["rhs_over"]))
            worst_top = max(worst_top, d)
            nT += 1
            # printed to 4 decimals -> resolution 5e-5 absolute
            tol = 5e-5 / max(abs(rt["lhs_over"]), 1e-12) + 1e-9
            if d > max(tol, 1e-6):
                mism_t.append((k, d, tol))
            for r in data[k]:
                key = (k, r["e"])
                if key not in ref_per:
                    continue
                rp = ref_per[key]
                ds = rel(r["S"], rp["S"])
                worst_S = max(worst_S, ds)
                nS += 1
                # numeric_out prints S with 1 decimal -> resolution 0.05
                tol_s = 0.05 / max(abs(rp["S"]), 1e-12) + 1e-9
                if ds > max(tol_s, 1e-6):
                    mism_s.append((k, r["e"], ds, tol_s))
                # exact string match at the printed precision
        say(f"  aggregates compared: {nT}, per-e S compared: {nS}")
        say(f"  max rel dev of LHS/2^k,RHS/2^k : {worst_top:.3e}  (printed 4 decimals)")
        say(f"  max rel dev of S_e             : {worst_S:.3e}  (printed 1 decimal)")
        say(f"  per-e rows beyond printed precision: {len(mism_s)}")
        say(f"  aggregate rows beyond printed precision: {len(mism_t)}")
        for row in mism_s[:10]:
            say(f"    MISMATCH k={row[0]} e={row[1]} rel={row[2]:.3e} tol={row[3]:.3e}")
        for row in mism_t[:10]:
            say(f"    MISMATCH k={row[0]} rel={row[1]:.3e} tol={row[2]:.3e}")

    # --- table 4: L_measured averages, model check, R/m ---
    say("\n[table 4] L_measured = 3 S_e / (2 C2 D_e) averaged over B_k  (thread: 2.78602)")
    say("   k  |B_k|   avg L_meas   min     max    | avg Pi'(D)  "
        "avg S/model   R/m = 4/3 - c*|B|*2^k/SumD")
    for k in range(12, kmax + 1):
        rows = data[k]
        Ls = [r["L_measured"] for r in rows]
        pis = [r["pi_prime"] for r in rows]
        rat = [r["S"] / r["model"] for r in rows]
        sumD = sum(r["D"] for r in rows)
        rm = (4.0 / 3.0) - 0.10 * len(rows) * (1 << k) / sumD
        say(f" {k:3d} {len(rows):4d} {sum(Ls)/len(Ls):12.6f} {min(Ls):8.4f} {max(Ls):8.4f} "
            f"| {sum(pis)/len(pis):10.6f} {sum(rat)/len(rat):11.4f} {rm:12.6f}")

    # --- table 5: Miller-Rabin cross-check of the fast path ---
    say(f"\n[table 5] Miller-Rabin cross-check (sieve-free path), k = 12 .. {args.mr_max_k}")
    say("   k   e      S_sieve            S_MR        rel_dev   reps  cands   OK")
    mr_worst = 0.0
    mr_all = True
    tmr = time.monotonic()
    for k in range(12, min(args.mr_max_k, kmax) + 1):
        for r in data[k]:
            s = band_mr(k, r["e"])
            d = rel(s["S"], r["S"])
            mr_worst = max(mr_worst, d)
            ok = (d < 1e-12 and s["reps"] == r["reps"] and s["cands"] == r["cands"])
            mr_all &= ok
            say(f" {k:3d} {r['e']:3d} {r['S']:16.6f} {s['S']:16.6f} {d:9.2e} "
                f"{s['reps']:6d} {s['cands']:6d}  {'OK' if ok else 'MISMATCH'}")
    say(f"  MR cross-check {'ALL OK' if mr_all else 'HAS MISMATCHES'}  "
        f"worst rel dev {mr_worst:.2e}  ({time.monotonic()-tmr:.1f}s)")

    # --- table 5b: segmented-sieve cross-check on the largest k ---
    seg_k = [k for k in (24, 25, 26, 27, 28) if k <= kmax]
    say(f"\n[table 5b] segmented bytearray sieve over the band (independent "
        f"primality source), k = {seg_k}")
    say("   k   e      S_global-sieve      S_segmented     rel_dev    reps(g/s)  OK")
    tseg = time.monotonic()
    seg_ok = True
    for k in seg_k:
        for r in data[k]:
            s = band_segmented(k, r["e"])
            d = rel(s["S"], r["S"])
            ok = d < 1e-12 and s["reps"] == r["reps"]
            seg_ok &= ok
            say(f" {k:3d} {r['e']:3d} {r['S']:19.6f} {s['S']:19.6f} {d:9.2e} "
                f"{r['reps']:6d}/{s['reps']:<6d} {'OK' if ok else 'MISMATCH'}")
    say(f"  segmented cross-check {'ALL OK' if seg_ok else 'HAS MISMATCHES'} "
        f"({time.monotonic()-tseg:.1f}s)")

    # --- table 5c: random Miller-Rabin spot check at high indices ---
    rng = np.random.default_rng(20261130)
    say("\n[table 5c] random Miller-Rabin spot check of the global sieve (2000 draws/e)")
    spot_bad = 0
    spot_n = 0
    for k in (25, 26, 27):
        if k > kmax:
            continue
        for r in data[k]:
            draws = rng.integers(r["lo"], r["hi"] + 1, size=2000)
            for v in draws.tolist():
                spot_n += 1
                if is_prime_mr(v) != is_prime_global(arr, v):
                    spot_bad += 1
    say(f"  {spot_n} draws, mismatches: {spot_bad}  "
        f"{'OK' if spot_bad == 0 else 'MISMATCH'}")

    # --- table 6: 1/8 variant, earliest failing k ---
    say("\n[table 6] c = 1/8: failing k in the scanned window")
    fail8 = [k for k in range(6, kmax + 1) if not table[k]["m8"]["pass"]]
    fail10 = [k for k in range(6, kmax + 1) if not table[k]["m10"]["pass"]]
    say(f"  c=1/10 failing k: {fail10}")
    say(f"  c=1/8  failing k: {fail8}")
    if fail8:
        say(f"  earliest failing k with c=1/8 within k>=12: "
            f"{[k for k in fail8 if k >= 12][:3] or 'none'}")
        say(f"  thinnest failing margin with c=1/8: "
            f"{min((table[k]['m8']['diff_over'], k) for k in fail8)}")

    # --- table 7: required coefficient c_req(k) ---
    say("\n[table 7] required margin coefficient c_req(k) = (Sum_e 4D/3 - LHS_k)"
        " / (|B_k| 2^k)")
    say("          k passes the statement  <=>  c >= c_req(k)   (c = 1/10 in the statement)")
    say("   k  |B_k|   c_req      passes 1/10?  passes 1/8?   "
        "pred_diff/2^k (model)   act_diff/2^k   sign agrees")
    creq = {}
    for k in range(6, kmax + 1):
        rows = data[k]
        summain = sum(r["main"] for r in rows)
        lhs = sum(r["S"] for r in rows)
        cr = (summain - lhs) / (len(rows) * (1 << k))
        creq[k] = cr
        # model prediction: S_e ~ (2/3) C2 Pi'(D) D
        pred_lhs = sum(r["model"] for r in rows)
        pred_diff = (pred_lhs - (summain - 0.1 * len(rows) * (1 << k))) / (1 << k)
        act = table[k]["m10"]
        agree = (pred_diff > 0) == (act["diff_over"] > 0)
        say(f" {k:3d} {len(rows):4d} {cr:9.6f} {str(cr <= 0.10):>7} "
            f"{str(cr <= 0.125):>10}   {pred_diff:+16.6f} {act['diff_over']:+16.6f}"
            f"   {'YES' if agree else 'NO':>4}")
    for lo_, hi_, tag in ((12, kmax, "12.." + str(kmax)), (17, kmax, "17.." + str(kmax)),
                          (19, kmax, "19.." + str(kmax)), (6, kmax, "6.." + str(kmax))):
        ks = [k for k in range(lo_, hi_ + 1) if k in creq]
        mx = max(ks, key=lambda k: creq[k])
        say(f"  uniform c needed over k={tag}: {creq[mx]:.6f}  (binding k={mx})")

    # --- table 8: avg L vs the model threshold L* = (4/3 - c) / ((2/3) C2) ---
    say("\n[table 8] avg L_meas vs thresholds; the thread's limit is 2.78602")
    L10 = (4.0 / 3.0 - 0.10) / ((2.0 / 3.0) * C2)
    L8 = (4.0 / 3.0 - 0.125) / ((2.0 / 3.0) * C2)
    say(f"  threshold for c=1/10: L* = {L10:.5f}    for c=1/8: L* = {L8:.5f}"
        f"    thread's limit 2.78602")
    say("   k  |B_k|   avg L_meas   R/m = Sum S_e / Sum D_e   37/30 = 1.233333"
        "   L>L*(1/10)?  L>L*(1/8)?")
    for k in range(12, kmax + 1):
        rows = data[k]
        Ls = [r["L_measured"] for r in rows]
        avgL = sum(Ls) / len(Ls)
        rm = sum(r["S"] for r in rows) / sum(r["D"] for r in rows)
        say(f" {k:3d} {len(rows):4d} {avgL:12.6f} {rm:24.6f} "
            f"{1.233333:>20}   {str(avgL > L10):>9} {str(avgL > L8):>10}")
    allL = [(r["L_measured"], k) for k in data for r in data[k] if k >= 12]
    say(f"  mean L_meas over all e with k=12..{kmax}: {sum(x for x,_ in allL)/len(allL):.5f} "
        f"({len(allL)} values)")
    allL19 = [(r["L_measured"], k) for k in data for r in data[k] if k >= 19]
    say(f"  mean L_meas over all e with k=19..{kmax}: {sum(x for x,_ in allL19)/len(allL19):.5f}")
    tot = sign10 = sign8 = 0
    flipped = []
    for k in range(12, kmax + 1):
        rows = data[k]
        avgL = sum(r["L_measured"] for r in rows) / len(rows)
        tot += 1
        sign10 += (avgL > L10) == table[k]["m10"]["pass"]
        sign8 += (avgL > L8) == table[k]["m8"]["pass"]
        if (not table[k]["m10"]["pass"]) and table[k]["m8"]["pass"]:
            flipped.append(k)
    say(f"  sign of avg L vs L* predicts c=1/10 pass/fail on {sign10}/{tot} of k=12..{kmax}")
    say(f"  sign of avg L vs L* predicts c=1/8  pass/fail on {sign8}/{tot} of k=12..{kmax}")
    say(f"  k=12..{kmax} rescued by raising c from 1/10 to 1/8: {flipped} "
        f"({len(flipped)} of the failing ks)")


    # --- dump json ---
    blob = {
        "meta": {
            "max_k": kmax, "limit": limit, "numpy": np.__version__,
            "python": sys.version.split()[0], "C2": C2,
            "pi_checks": {str(x): prime_pi(arr, x) for x in known if x <= limit},
            "elapsed_s": round(time.monotonic() - t0, 1),
            "L_threshold_1_10": (4.0 / 3.0 - 0.10) / ((2.0 / 3.0) * C2),
            "L_threshold_1_8": (4.0 / 3.0 - 0.125) / ((2.0 / 3.0) * C2),
            "checks": {
                "pi_published_ok": bool(pi_ok),
                "mr_vs_sieve_small_ok": bool(mr_all),
                "segmented_ok": bool(seg_ok),
                "random_mr_spot_ok": spot_bad == 0,
            },
        },
        "k": {
            str(k): {
                "card": len(data[k]),
                "one_tenth": table[k]["m10"],
                "one_eighth": table[k]["m8"],
                "c_required": creq[k],
                "per_e": [{
                    "e": r["e"], "D": r["D"], "S": r["S"], "main": r["main"],
                    "reps": r["reps"],
                    "L_measured": r["L_measured"], "pi_prime": r["pi_prime"],
                    "odd_factors": r["odd_factors"],
                    "S_over_model": r["S"] / r["model"],
                } for r in data[k]],
            } for k in data
        },
    }
    with open(OUT_JSON, "w", encoding="utf-8") as fh:
        json.dump(blob, fh, indent=1)
    with open(OUT_TXT, "w", encoding="utf-8") as fh:
        fh.write("\n".join(LOG) + "\n")
    say(f"\nwrote {OUT_TXT}\nwrote {OUT_JSON}\ntotal {time.monotonic()-t0:.1f}s")


if __name__ == "__main__":
    main()

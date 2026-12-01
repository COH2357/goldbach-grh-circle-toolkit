"""Numeric truth check for L-goldbach-cut-b664f921e8f212184b4e75cd.

Statement (k = x2 >= x1):
  x4 = 2^k, x5 = 2^(k - k/4), x6 = 2^(k/4 - 3), x7 = x4/2 + x8*x5 + x9
  (8951/80000 + 1/1000) * 2^k  <=  sum_{x8<x6} sum_{x9<x5} Λ(x7) Λ(x4 - x7)

The (x8,x9) grid is a disjoint tiling of the window [2^(k-1), 5*2^(k-3)), so the
RHS is the von Mangoldt weighted Goldbach mass over that window.
"""
import math

C = 8951 / 80000 + 1 / 1000  # 0.1128875


def sieve(n):
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    i = 2
    while i * i <= n:
        if s[i]:
            s[i * i :: i] = b"\x00" * (((n - i * i) // i) + 1)
        i += 1
    return s


def prime_powers(n, pbool):
    """dict m -> log p for m = p^j, j>=2, m <= n."""
    d = {}
    p = 2
    while p * p <= n:
        if pbool[p]:
            q = p * p
            lp = math.log(p)
            while q <= n:
                d[q] = lp
                q *= p
        p += 1
    return d


def window_sum(k, pbool, pp):
    n = 1 << k
    lo = n // 2
    hi = lo + (n // 8)  # [2^(k-1), 2^(k-1)+2^(k-3))
    total = 0.0
    lg = math.log
    for m in range(lo, hi):
        if pbool[m]:
            wm = lg(m)
        else:
            wm = pp.get(m, 0.0)
        if wm == 0.0:
            continue
        q = n - m
        if pbool[q]:
            total += wm * lg(q)
        else:
            wq = pp.get(q, 0.0)
            if wq:
                total += wm * wq
    return total


def main():
    kmax = 26
    lim = 1 << kmax
    print(f"sieve to {lim} ...", flush=True)
    pbool = sieve(lim)
    pp = prime_powers(lim, pbool)
    print(f"prime powers (j>=2): {len(pp)}", flush=True)
    print("k  S/2^k      C          S-C*2^k      pass", flush=True)
    for k in range(12, kmax + 1):
        S = window_sum(k, pbool, pp)
        n = 1 << k
        print(
            f"{k:2d} {S/n:10.6f} {C:10.6f} {(S - C*n):14.1f} "
            f"{'PASS' if S >= C*n else 'FAIL'}",
            flush=True,
        )


if __name__ == "__main__":
    main()

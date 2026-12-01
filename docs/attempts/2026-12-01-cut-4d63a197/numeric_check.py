"""Numeric sanity check for L-goldbach-cut-4d63a19702e4921661ef4543.

Statement shape (k = x1, e = x2, t = x3, D = 2^k - 2^e):
  sum over e in I = [k/4+1, k/2], e % 2 == k % 2, of
      sum over t in [D/3, 2D/3] with t prime and D - t prime,
          log t * log(D - t)
  >=
  sum over same e of [ 4D/3 if 3 | D else D/2 ]
  - (1/10) * |I| * 2^k
"""
import math

C2 = 0.6601618158468696  # twin prime constant


def sieve(n):
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    i = 2
    while i * i <= n:
        if s[i]:
            s[i * i :: i] = b"\x00" * (((n - i * i) // i) + 1)
        i += 1
    return s


def band_sum(k, prem, pbool):
    total = 0.0
    per_e = []
    I = [e for e in range(k // 4 + 1, k // 2 + 1) if e % 2 == k % 2]
    for e in I:
        D = (1 << k) - (1 << e)
        lo = (D + 2) // 3
        hi = (2 * D) // 3
        s = 0.0
        for p in prem:
            if p < lo:
                continue
            if p > hi:
                break
            q = D - p
            if pbool[q]:
                s += math.log(p) * math.log(q)
        main = (4.0 * D / 3.0) if D % 3 == 0 else (D / 2.0)
        per_e.append((e, D, s, main))
        total += s
    return I, per_e, total


def singular_series(D):
    dd = D
    prod = 1.0
    p = 3
    while p * p <= dd:
        if dd % p == 0:
            if p > 2:
                prod *= (p - 1) / (p - 2)
            while dd % p == 0:
                dd //= p
        p += 2
    if dd > 2:
        prod *= (dd - 1) / (dd - 2)
    return 2 * C2 * prod


def main():
    kmax = 25
    lim = (1 << kmax)
    print(f"sieve to {lim} ...", flush=True)
    pbool = sieve(lim)
    prem = [i for i in range(3, lim + 1) if pbool[i]]
    print(f"primes: {len(prem)}", flush=True)
    print("k |I| LHS/2^k RHS/2^k (LHS-RHS)/2^k ratio", flush=True)
    for k in range(12, kmax + 1):
        I, per_e, total = band_sum(k, prem, pbool)
        rhs = sum(m for (_, _, _, m) in per_e) - 0.1 * len(I) * (1 << k)
        n = 1 << k
        print(
            f"{k:3d} {len(I):3d} {total/n:10.4f} {rhs/n:10.4f} "
            f"{(total-rhs)/n:10.4f} {total/rhs:8.4f}",
            flush=True,
        )
        for e, D, s, m in per_e:
            exp = singular_series(D) * D / 3.0
            print(
                f"    e={e:3d} D%3={D%3} S={s:14.1f} main-0.1*2^k={m - 0.1*(1<<k):14.1f} "
                f"S/(D/3*ss)={s/exp:6.3f}",
                flush=True,
            )


if __name__ == "__main__":
    main()

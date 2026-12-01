"""Independent exact recheck for Task4d63a19702e4921661ef4543.

Computes, for each k, the exact frozen-statement LHS/RHS on the SAME-parity
sub-band B_k = {e in [k/4+1, k/2] : e % 2 == k % 2}, plus the OPPOSITE-parity
half and the FULL band I_k, so the additive bookkeeping of
Cutae55790ab7ec5465f8f3493e (split by parity, 1/10 kept on both halves) can be
checked term by term.

All quantities are normalized by 2^k, and per-element quantities by |band|*2^k.
"""
import math

def sieve(n):
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    i = 2
    while i * i <= n:
        if s[i]:
            s[i * i::i] = b"\x00" * (((n - i * i) // i) + 1)
        i += 1
    return s

KMAX = 26
N = 1 << KMAX
print("sieve to", N, flush=True)
pb = sieve(N)
plist = [p for p in range(2, N + 1) if pb[p]]
print("primes:", len(plist), flush=True)

def R_of(D, lo, hi):
    """exact weighted central-band prime-pair mass for target D."""
    s = 0.0
    for p in plist:
        if p < lo:
            continue
        if p > hi:
            break
        q = D - p
        if pb[q]:
            s += math.log(p) * math.log(q)
    return s

def main_term(D):
    return (4.0 * D / 3.0) if D % 3 == 0 else (D / 2.0)

hdr = ("k |B|  S_B/2^k  M_B/2^k   (S_M - 0.1)/el   opp_S/2^k  opp_M/2^k"
       "  full_S/2^k  full_M/2^k  avg_R/m  need_c*")
print(hdr, flush=True)

rows = []
for k in range(12, KMAX + 1):
    lo_e, hi_e = k // 4 + 1, k // 2
    I = list(range(lo_e, hi_e + 1))
    if not I:
        continue
    B = [e for e in I if e % 2 == k % 2]
    Ob = [e for e in I if e % 2 != k % 2]
    def band(es):
        S = 0.0
        M = 0.0
        Dsum = 0
        for e in es:
            D = (1 << k) - (1 << e)
            Dsum += D
            S += R_of(D, (D + 2) // 3, (2 * D) // 3)
            M += main_term(D)
        return S, M, Dsum
    SB, MB, DB = band(B)
    SO, MO, DO = band(Ob)
    SF, MF, DF = SB + SO, MB + MO, DB + DO
    pk = float(1 << k)
    nB = len(B)
    slackB = (SB - (MB - 0.1 * nB * pk)) / (nB * pk) if nB else float('nan')
    avgRm = SB / DB if DB else float('nan')
    needc = (MB - SB) / (nB * pk) if nB else float('nan')
    print("%2d %2d  %8.4f %8.4f  %+10.5f  %9.4f %9.4f  %9.4f %9.4f  %7.5f %8.5f"
          % (k, nB, SB / pk, MB / pk, slackB,
             SO / pk if Ob else float('nan'), MO / pk if Ob else float('nan'),
             SF / pk, MF / pk, avgRm, needc), flush=True)
    rows.append((k, nB, SB/pk, MB/pk, slackB, SF/pk, MF/pk, avgRm, needc))

print()
print("summary: passing k (same-parity 1/10) =",
      [r[0] for r in rows if r[4] >= 0])
print("weighted avg avg_R/m over same-parity band (by |B|) =",
      sum(r[7]*r[1] for r in rows) / sum(r[1] for r in rows))
print("37/30 =", 37/30, " needed allowance 1/10 ->", 4/3 - 0.1,
      " 1/8 ->", 4/3 - 0.125)
print("max needed allowance c* over k =", max(r[8] for r in rows))
print()
print("full-band check of Cut8913161 h2 (needs sum(R-main) >= -0.1*|I|*2^k):")
for r in rows:
    k = r[0]
    full_I = k // 2 - (k // 4 + 1) + 1
    slackF = (r[5] - (r[6] - 0.1 * full_I)) / full_I
    print("  k=%2d |I|=%2d (full_S-main+0.1)/|I| = %+9.5f  -> %s"
          % (k, full_I, slackF, "pass" if slackF >= 0 else "FAIL"))

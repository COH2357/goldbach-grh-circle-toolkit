"""Enclose K=6 singular-series margins using the mod-55335 wheel and full trace bounds."""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as F
from math import ceil, comb, floor, isqrt, prod
from operator import add
from pathlib import Path
from statistics import median

PRIMES = (3, 5, 7, 17, 31)
MODULUS = prod(PRIMES)
PHI = prod(p - 1 for p in PRIMES)
PERIOD = 120
POWERS = tuple(pow(2, i, MODULUS) for i in range(PERIOD))
EVEN, ODD = POWERS[::2], POWERS[1::2]
C1 = F("6.7814")
# Li–Liu, eq. (22), for the sums over odd squarefree denominators including q=1.
TRACE4_UPPER, TRACE6_UPPER = F("1.0555"), F("1.0136")


def shifts(values, displacements):
    out = [0] * len(values)
    for step in displacements:
        step %= len(values)
        out = list(map(add, out, values[-step:] + values[:-step]))
    return out


def kernel():
    # 2 M / phi(M)^2 times this array is the wheel's singular series.
    return [prod(p - 2 + int(h % p == 0) for p in PRIMES) for h in range(MODULUS)]


def wheel_moments(values):
    def energy(orbit1, orbit2):
        pair = shifts(shifts(values, orbit1), orbit2)
        return F(
            MODULUS * sum(pair[(a + b) % MODULUS] for a in orbit1 for b in orbit2),
            PHI**2 * PERIOD**4,
        )

    fourth = energy(POWERS, POWERS)
    basis = [fourth, energy(EVEN, EVEN), energy(EVEN, ODD), energy(ODD, ODD)]
    triple = shifts(shifts(shifts(values, POWERS), POWERS), POWERS)
    sixth = F(
        MODULUS
        * sum(
            triple[(a + b + c) % MODULUS]
            for a in POWERS
            for b in POWERS
            for c in POWERS
        ),
        PHI**2 * PERIOD**6,
    )
    return basis, sixth


def wheel_minima(values, candidates, scale):
    # Row a at degree k is the unnormalised count for x^a y^(k-a).
    totals = [[0] * MODULUS for _ in candidates]
    row = [values]
    for degree in range(1, 7):
        row = [shifts(row[0], ODD)] + [shifts(entry, EVEN) for entry in row]
        if degree < 4:
            continue
        for total, candidate in zip(totals, candidates):
            for coeff, entry in zip(candidate["P"][degree - 4], row):
                if coeff:
                    factor = coeff * PERIOD ** (6 - degree)
                    for i, v in enumerate(entry):
                        total[i] += factor * v
    unit = F(2 * MODULUS, PHI**2 * PERIOD**6 * scale)
    return [
        unit * min(total[c["residue"] :: 3]) for total, c in zip(totals, candidates)
    ]


def upper_sqrt(x):
    """Outward rational bound, including for non-square denominators."""
    if x < 0:
        raise ValueError("negative trace remainder")
    precision = 10**8
    n = isqrt(x.numerator * precision**2 // x.denominator)
    if n * n * x.denominator < x.numerator * precision**2:
        n += 1
    return F(n, precision)


def fibre_bounds(candidate, scale, cells=256):
    # On each cell the smaller of |x|, |y| ranges over [lo, hi] after
    # scaling the larger to 1. Numerator bounds have nonnegative coefficients.
    bounds = [F(0)] * 4
    b_g, b_x, b_xy, b_y = (F(c, scale) for c in candidate["B"])
    # Remove a multiple of G^k first: its unit-fraction trace already has
    # coefficient 1. A rational median is sufficient; optimality is unnecessary.
    parts = []
    for k, coeffs in enumerate(candidate["P"], start=4):
        coeffs = [F(c, scale) for c in coeffs]
        common = median(c / comb(k, a) for a, c in enumerate(coeffs))
        parts.append((common, [c - common * comb(k, a) for a, c in enumerate(coeffs)]))
    for i in range(cells):
        lo, hi = F(i, cells), F(i + 1, cells)
        d4 = F(3, 4) * ((1 - hi) ** 4 + 1 + 4 * lo**2 + lo**4)
        d6 = F(3, 4) * ((1 - hi) ** 6 + (1 - hi**3) ** 2 + 9 * lo**2 + 9 * lo**4)
        for x, y in [(hi, 1), (1, hi)]:
            for k, (common, coeffs) in enumerate(parts, start=4):
                major = sum(
                    abs(c)
                    * (
                        F(3, 2)
                        if (2 * a - k - candidate["residue"]) % 3 == 0
                        else F(3, 4)
                    )
                    * x**a
                    * y ** (k - a)
                    for a, c in enumerate(coeffs)
                )
                if k == 5:
                    ratio = upper_sqrt(major**2 / (d4 * d6))
                else:
                    ratio = major / (d4 if k == 4 else d6)
                bounds[k - 4] = max(bounds[k - 4], abs(common) + ratio)
            cost = b_g + F(3, 2) * (b_x * x**4 + b_xy * x**2 * y**2 + b_y * y**4) / d4
            bounds[3] = max(bounds[3], cost)
    return bounds


def enclosure(candidate, scale, minimum, basis, sixth):
    t4, t6 = TRACE4_UPPER - basis[0], TRACE6_UPPER - sixth
    c4, c5, c6, cb = fibre_bounds(candidate, scale)
    phase4, phase5, phase6 = phased_fibre_bounds(candidate, scale)
    c4, c5, c6 = min(c4, phase4), min(c5, phase5), min(c6, phase6)
    lost = 2 * (c4 * t4 + c5 * upper_sqrt(t4 * t6) + c6 * t6)
    finite_cost = (C1 - 2) * sum(
        F(weight, scale) * value for weight, value in zip(candidate["B"], basis)
    )
    return minimum - lost, finite_cost + (C1 - 2) * cb * t4


def sqrt_up(n):
    root = isqrt(n)
    return root + (root * root != n)


def taylor_upper(row, u, v, d):
    # Centre (u+iv)/d, box radius <= sqrt(2)/d. Common denominator 2*d^k.
    k = len(row) - 1
    powers = [(1, 0)]
    for _ in range(k):
        a, b = powers[-1]
        powers.append((a * u - b * v, a * v + b * u))
    twice_sum = 0
    for j in range(k + 1):
        coefficients = [comb(a, j) * row[a] * d ** (k - a) for a in range(j, k + 1)]
        re = sum(c * w[0] for c, w in zip(coefficients, powers))
        im = sum(c * w[1] for c, w in zip(coefficients, powers))
        # 2*(sqrt(2))^j <= (2 or 3)*2^(j//2).
        twice_sum += (3 if j % 2 else 2) * 2 ** (j // 2) * sqrt_up(re * re + im * im)
    return F(twice_sum, 2 * d**k)


def distance_sq(i, j, n):
    # Minimum |w|^2 in the square [i,i+1]/n x [j,j+1]/n (j>=0).
    return F(max(i, -1 - i, 0) ** 2 + j * j, n * n)


def phased_fibre_bounds(candidate, scale, divisions=64):
    """Bound each signed translation triple on both charts of the unit disc."""
    rows = [
        [c * (2 if (2 * a - k - candidate["residue"]) % 3 == 0 else 1)
         for a, c in enumerate(row)]
        for k, row in enumerate(candidate["P"], start=4)
    ]
    fourth = fifth_sq = sixth = F(0)
    for i in range(-divisions, divisions):
        for j in range(divisions):
            r2 = distance_sq(i, j, divisions)
            if r2 > 1:
                continue
            s2 = distance_sq(i + divisions, j, divisions)
            # D4 and D6 here are multiplied by 4/3, just like the numerator.
            d4 = s2**2 + 1 + 4 * r2 + r2**2
            # Lower-bound Re(w^3) = u^3 - 3*u*v^2 on this upper-half-plane box.
            right = i + 1
            uv2_max = right * ((j + 1)**2 if right >= 0 else j**2)
            re3 = F(i**3 - 3 * uv2_max, divisions**3)
            d6 = s2**3 + max(0, 1 + 2 * re3 + r2**3) + 9 * r2 + 9 * r2**2
            for reverse in (False, True):
                p4, p5, p6 = [
                    taylor_upper(row[::-1] if reverse else row,
                                 2 * i + 1, 2 * j + 1, 2 * divisions) / scale
                    for row in rows
                ]
                fourth = max(fourth, p4 / d4)
                fifth_sq = max(fifth_sq, p5**2 / (d4 * d6))
                sixth = max(sixth, p6 / d6)
    return fourth, upper_sqrt(fifth_sq), sixth


def verify_inner_polydisc(candidate, h, max_depth=16):
    if not 0 < h <= 1:
        raise ValueError("inner radius must be in (0, 1]")
    worst = F(0)
    boxes = 0
    for reverse in (False, True):
        bg, bx, bxy, by = candidate["B"]
        rows = candidate["P"]
        if reverse:
            bx, by = by, bx
            rows = [row[::-1] for row in rows]
        # Real coefficients allow restriction to the upper half of |w|<=1.
        stack = [(-1, 0, 1, 0), (0, 0, 1, 0)]
        while stack:
            i, j, n, depth = stack.pop()
            boxes += 1
            r2 = distance_sq(i, j, n)
            if r2 > 1:
                continue
            cost = bg * distance_sq(i + n, j, n) ** 2 + bx * r2**2 + bxy * r2 + by
            major = sum(
                h**k * taylor_upper(row, 2 * i + 1, 2 * j + 1, 2 * n)
                for k, row in enumerate(rows)
            )
            if cost > 0 and major <= cost:
                worst = max(worst, major / cost)
                continue
            if depth >= max_depth:
                raise ValueError(
                    f"pointwise check inconclusive on box {(i, j, n, reverse)}"
                )
            stack.extend(
                (2 * i + p, 2 * j + q, 2 * n, depth + 1) for p in (0, 1) for q in (0, 1)
            )
    return boxes, worst


def read_candidates(path):
    data = json.loads(path.read_text(encoding="utf8"))
    scale, candidates = data["scale"], data["candidates"]
    if type(scale) is not int or scale <= 0 or not candidates:
        raise ValueError("expected a positive integer scale and at least one candidate")
    for c in candidates:
        if (
            type(c["residue"]) is not int
            or c["residue"] not in (0, 1, 2)
            or list(map(len, c["P"])) != [5, 6, 7]
            or len(c["B"]) != 4
        ):
            raise ValueError(
                "expected residue 0/1/2, P rows of lengths 5/6/7, and 4 basis weights"
            )
        if not all(type(a) is int for row in c["P"] for a in row):
            raise ValueError("P coefficients must be signed integer numerators")
        if not all(type(b) is int and b >= 0 for b in c["B"]) or not any(c["B"]):
            raise ValueError(
                "expected nonnegative integer B weights, with at least one positive"
            )
    return scale, candidates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "coefficients", type=Path, help="JSON with common scale and P/B coefficients"
    )
    parser.add_argument(
        "--inner-radius",
        type=F,
        metavar="H",
        help="also prove |P| <= B on max(|x|, |y|) <= H (e.g. 7/40)",
    )
    args = parser.parse_args()
    try:
        scale, candidates = read_candidates(args.coefficients)
    except (OSError, KeyError, TypeError, ValueError) as exc:
        parser.error(str(exc))
    values = kernel()
    basis, sixth = wheel_moments(values)
    minima = wheel_minima(values, candidates, scale)
    print(f"wheel traces (degrees 4, 6): {basis[0]}, {sixth}")
    for c, minimum in zip(candidates, minima):
        lower, upper = enclosure(c, scale, minimum, basis, sixth)
        # Directed decimal bounds, computed as integers.
        lo = floor(10**6 * lower)
        hi = ceil(10**6 * upper)
        line = f"residue {c['residue']}: major >= {lo}/10^6, cost <= {hi}/10^6"
        if lower > 0:
            line += f", major/cost >= {floor(10**6 * lower / upper)}/10^6"
        print(line)
        if args.inner_radius is not None:
            try:
                boxes, ratio = verify_inner_polydisc(c, args.inner_radius)
            except ValueError as exc:
                parser.exit(1, f"{exc}\n")
            print(
                f"  pointwise on radius {args.inner_radius}: {boxes} boxes, |P| <= ({ratio}) B"
            )


if __name__ == "__main__":
    main()

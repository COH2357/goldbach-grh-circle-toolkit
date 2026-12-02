"""Check an ergodic base-four digit witness against a fixed K=6 majorant."""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, factorial, floor, isqrt, prod
from pathlib import Path
from typing import NamedTuple

if __package__:
    from .certify_k6_wheel_tail import read_candidates
else:
    from certify_k6_wheel_tail import read_candidates


GRID = 1 << 64


class Interval(NamedTuple):
    lo: F
    hi: F

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __mul__(self, other):
        corners = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return Interval(min(corners), max(corners))

    def scale(self, value):
        a, b = self.lo * value, self.hi * value
        return Interval(min(a, b), max(a, b))

    def square(self):
        a, b = self.lo**2, self.hi**2
        lower = 0 if self.lo <= 0 <= self.hi else min(a, b)
        return Interval(lower, max(a, b))

    def round_out(self):
        return Interval(F(floor(self.lo * GRID), GRID), F(ceil(self.hi * GRID), GRID))


class ComplexBox(NamedTuple):
    real: Interval
    imag: Interval

    def __add__(self, other):
        return ComplexBox(self.real + other.real, self.imag + other.imag)

    def __mul__(self, other):
        real = self.real * other.real + -(self.imag * other.imag)
        imag = self.real * other.imag + self.imag * other.real
        return ComplexBox(real, imag)

    def scale(self, value):
        return ComplexBox(self.real.scale(value), self.imag.scale(value))

    def norm_squared(self):
        return self.real.square() + self.imag.square()

    def round_out(self):
        return ComplexBox(self.real.round_out(), self.imag.round_out())


ZERO = ComplexBox(Interval(F(0), F(0)), Interval(F(0), F(0)))
ONE = ComplexBox(Interval(F(1), F(1)), Interval(F(0), F(0)))


def validate_flow(flow):
    """Check a stationary de Bruijn flow, active irreducibility, and h > log 2."""
    size = len(flow)
    if size < 1 or size & (size - 1) or (size.bit_length() - 1) % 2:
        raise ValueError("the number of rows must be a power of four")
    incoming = [0] * size
    forward = [set() for _ in flow]
    reverse = [set() for _ in flow]
    for state, row in enumerate(flow):
        if len(row) != 4 or any(type(w) is not int or w < 0 for w in row):
            raise ValueError("each row must contain four nonnegative integers")
        for digit, w in enumerate(row):
            if w:
                target = (4 * state + digit) % size
                incoming[target] += w
                forward[state].add(target)
                reverse[target].add(state)
    masses = tuple(map(sum, flow))
    if tuple(incoming) != masses:
        raise ValueError("incoming and outgoing masses differ")
    active = {s for s, mass in enumerate(masses) if mass}
    if not active:
        raise ValueError("empty stationary support")

    def reachable(edges):
        seen = set()
        pending = [min(active)]
        while pending:
            state = pending.pop()
            if state not in seen:
                seen.add(state)
                pending.extend(edges[state] - seen)
        return seen

    if reachable(forward) != active or reachable(reverse) != active:
        raise ValueError("active states are not strongly connected")
    # H = (sum_s r_s log r_s - sum_{s,d} f_sd log f_sd) / total.
    # Exponentiating total*(H-log 2) gives this exact integer comparison.
    numerator = prod(r**r for r in masses if r)
    denominator = prod(w**w for row in flow for w in row if w)
    if numerator <= (denominator << sum(masses)):
        raise ValueError("entropy does not exceed log 2 per base-four digit")
    return masses


@lru_cache(maxsize=1)
def pi_bounds():
    # Machin's identity and consecutive partial sums of the atan series.
    def atan(inv):
        x = F(1, inv)
        lo = sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(22))
        return Interval(lo, lo + x**45 / 45)

    return atan(5).scale(16) + atan(239).scale(-4)


@lru_cache(maxsize=512)
def digit_phase(digit, position, harmonic):
    """Enclose exp(2*pi*i*harmonic*digit/4**position) on a dyadic grid."""
    t = F(harmonic * digit, 4**position)
    quadrant = floor(4 * t)
    factor = 2 * (t - F(quadrant, 4))
    pi = pi_bounds()
    # Take a short decimal bracket outward before powering the rational angle.
    small_pi = Interval(
        F(floor(pi.lo * 10**20), 10**20), F(ceil(pi.hi * 10**20), 10**20)
    )
    angle = small_pi.lo * factor
    angle_error = (small_pi.hi - small_pi.lo) * factor

    def trig(parity):
        # Taylor's remainder and the 1-Lipschitz dependence on the angle.
        val = sum(
            (-1) ** j * angle ** (2 * j + parity) / factorial(2 * j + parity)
            for j in range(13)
        )
        order = 25 + parity
        error = angle_error + angle**order / factorial(order)
        return Interval(val - error, val + error).round_out()

    c, s = trig(0), trig(1)
    return (ComplexBox(c, s), ComplexBox(-s, c), ComplexBox(-c, -s), ComplexBox(s, -c))[
        quadrant % 4
    ]


def parity_coordinates(flow, depth=20):
    """Enclose x=E[e(2t)]/2 and y=E[e(t)]/2 for a stationary digit chain."""
    if type(depth) is not int or depth < 1:
        raise ValueError("depth must be a positive integer")
    masses = validate_flow(flow)
    size, total = len(flow), sum(masses)

    def coordinate(harmonic):
        # v[s] is a conditional expectation given the state before this digit.
        v = [ONE] * size
        for j in range(depth, 0, -1):
            phases = [digit_phase(d, j, harmonic) for d in range(4)]
            updated = [ZERO] * size
            for s, mass in enumerate(masses):
                if mass:
                    weighted = sum(
                        (
                            (v[(4 * s + d) % size] * phases[d]).scale(w)
                            for d, w in enumerate(flow[s])
                            if w
                        ),
                        ZERO,
                    )
                    updated[s] = weighted.scale(F(1, mass)).round_out()
            v = updated
        mean = sum((value.scale(m) for value, m in zip(v, masses) if m), ZERO).scale(
            F(1, 2 * total)
        )
        # Discarded digits change t by at most 4^-depth. Each parity has mass 1/2.
        error = pi_bounds().hi * harmonic / 4**depth
        pad = Interval(-error, error)
        return (mean + ComplexBox(pad, pad)).round_out()

    return coordinate(2), coordinate(1)


def ratio_squared_bounds(candidate, x, y):
    """Bound |P(x,y)|²/B(x,y)². Coefficient numerators share one scale."""
    xp, yp = [ONE], [ONE]
    for _ in range(6):
        xp.append(xp[-1] * x)
        yp.append(yp[-1] * y)
    p = ZERO
    for degree, row in enumerate(candidate["P"], 4):
        for j, coefficient in enumerate(row):
            p += (xp[j] * yp[degree - j]).scale(coefficient)
    a, b, c = x.norm_squared(), y.norm_squared(), (x + y).norm_squared()
    basis = (c.square(), a.square(), a * b, b.square())
    cost = sum(
        (term.scale(w) for term, w in zip(basis, candidate["B"])), Interval(F(0), F(0))
    )
    if cost.lo <= 0:
        raise ValueError("could not certify a positive denominator")
    norm = p.norm_squared()
    return F(norm.lo, cost.hi**2), F(norm.hi, cost.lo**2)


def verify_witness(flow, candidate, factor=F("1.0055"), depth=20):
    """Return exact squared-ratio bounds, or raise if the strict test fails."""
    if factor < 0:
        raise ValueError("factor must be nonnegative")
    x, y = parity_coordinates(flow, depth)
    low, high = ratio_squared_bounds(candidate, x, y)
    if low <= factor**2:
        raise ValueError(f"could not certify a strict violation at factor {factor}")
    return low, high


def decimal_ratio_bounds(low, high, digits=6):
    scale = 10**digits
    a = isqrt(floor(low * scale**2))
    b = isqrt(floor(high * scale**2))
    if F(b * b, scale**2) < high:
        b += 1
    return a, b


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coefficients", type=Path)
    parser.add_argument("flow", type=Path)
    parser.add_argument("--residue", type=int, choices=(0, 1, 2), default=1)
    parser.add_argument("--factor", type=F, default=F("1.0055"))
    args = parser.parse_args()
    try:
        _, candidates = read_candidates(args.coefficients)
        matching = [c for c in candidates if c["residue"] == args.residue]
        if len(matching) != 1:
            raise ValueError("expected exactly one candidate for the requested residue")
        flow = json.loads(args.flow.read_text(encoding="utf8"))["flow"]
        bounds = verify_witness(flow, matching[0], args.factor)
        lo, hi = decimal_ratio_bounds(*bounds)
    except (OSError, KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        parser.exit(1, f"{exc}\n")
    print(
        f"active states = {sum(bool(sum(r)) for r in flow)}, total flow = {sum(map(sum, flow))}, h > log 2"
    )
    print(
        f"residue {args.residue}: {lo}/10^6 <= |P|/B <= {hi}/10^6, strictly above {args.factor}"
    )


if __name__ == "__main__":
    main()

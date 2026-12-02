"""Check wheel signs, normalization, and the outward square root without an FFT."""

import unittest
from fractions import Fraction
from itertools import product
from unittest.mock import patch

from research_handoff.tools import certify_k6_wheel_tail as cert


class WheelCertificateTest(unittest.TestCase):
    def test_wheel_against_direct_tuple_enumeration(self):
        # Two primes give different local weights at the four divisibility patterns.
        powers = (1, 2, 4, 8)
        even, odd = powers[::2], powers[1::2]
        with patch.multiple(
            cert,
            PRIMES=(3, 5),
            MODULUS=15,
            PHI=8,
            PERIOD=4,
            POWERS=powers,
            EVEN=even,
            ODD=odd,
        ):
            values = cert.kernel()

            def enumerated(n, orbits, signs):
                tuples = product(*orbits)
                total = sum(
                    values[(n - sum(s * t for s, t in zip(signs, v))) % 15]
                    for v in tuples
                )
                return Fraction(15 * total, 8**2 * 4 ** len(orbits))

            basis, sixth = cert.wheel_moments(values)
            for value, (a, b) in zip(
                basis, [(powers, powers), (even, even), (even, odd), (odd, odd)]
            ):
                self.assertEqual(value, enumerated(0, [a, b, a, b], [1, 1, -1, -1]))
            self.assertEqual(sixth, enumerated(0, [powers] * 6, [1, 1, 1, -1, -1, -1]))

            # Each parity has total mass 1/2. This mixed, signed polynomial
            # distinguishes a positive from a negative shift modulo 3.
            rows = [[0, -1, 0, 0, 0], [0] * 6, [0, 0, 0, 0, 3, 0, 0]]
            candidates = [{"residue": j, "P": rows} for j in range(3)]
            actual = cert.wheel_minima(values, candidates, scale=7)
            for j in range(3):
                expected = min(
                    2
                    * (
                        3 * enumerated(n, [even] * 4 + [odd] * 2, [1] * 6)
                        - enumerated(n, [even] + [odd] * 3, [1] * 4)
                    )
                    / 7
                    for n in range(j, 15, 3)
                )
                self.assertEqual(actual[j], expected)

    def test_square_root_rounds_up(self):
        for value in (
            Fraction(0),
            Fraction(1, 4),
            Fraction(8, 13),
            Fraction(1, 10**18),
        ):
            up = cert.upper_sqrt(value)
            self.assertGreaterEqual(up**2, value)
            if value:
                self.assertLess(max(Fraction(0), up - Fraction(1, 10**8)) ** 2, value)
            else:
                self.assertEqual(up, 0)

    def test_polydisc_covers_both_axes(self):
        # y^4/8 <= |x|^4 + |y|^4. Reverse the imbalance and it fails at y=0.
        p = [[1, 0, 0, 0, 0], [0] * 6, [0] * 7]
        candidate = {"P": p, "B": [0, 8, 0, 8]}
        boxes, bound = cert.verify_inner_polydisc(candidate, Fraction(1, 6))
        self.assertGreater(boxes, 0)
        self.assertLessEqual(bound, 1)
        p[0][-1] = 9
        with self.assertRaisesRegex(ValueError, "inconclusive"):
            cert.verify_inner_polydisc(candidate, Fraction(1, 6), max_depth=3)

    def test_sixth_moment_retains_the_translation_phase(self):
        # For x^2*y^4 the character is 2*2-6 = 1 mod 3. The triple
        # doubles in class 1. Swapping x,y exchanges classes 1 and 2.
        row = [0, 0, 10**6, 0, 0, 0, 0]

        def bound(residue, coeffs):
            return cert.phased_fibre_bounds(
                {"residue": residue, "P": [[0] * 5, [0] * 6, coeffs]}, 10**6, divisions=16
            )[2]

        resonant, other = bound(1, row), bound(2, row)
        self.assertGreater(resonant, Fraction(1999, 1000) * other)
        self.assertLess(resonant, Fraction(2001, 1000) * other)
        self.assertEqual(resonant, bound(2, row[::-1]))
        # At x=-y=1 the scaled denominator is 18 and the numerator is 2.
        self.assertGreaterEqual(resonant, Fraction(2, 18))

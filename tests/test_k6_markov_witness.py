"""Exercise the exact Markov witness through its public CLI."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


TOOLS = Path(__file__).resolve().parents[1] / "research_handoff" / "tools"
CHECK = TOOLS / "certify_k6_markov_witness.py"
CANDIDATES = TOOLS / "k6_wheel_candidates.json"
FLOW = TOOLS / "k6_markov_flow.json"


def run_check(coefficients, flow, *options):
    return subprocess.run(
        [sys.executable, str(CHECK), str(coefficients), str(flow), *options],
        capture_output=True, text=True,
    )


class MarkovWitnessTest(unittest.TestCase):
    def test_reported_bracket_and_residue(self):
        passes = run_check(CANDIDATES, FLOW, "--factor", "1.005575")
        self.assertEqual(passes.returncode, 0, passes.stderr)
        for options in [("--factor", "1.005577"), ("--residue", "0")]:
            with self.subTest(options=options):
                self.assertNotEqual(run_check(CANDIDATES, FLOW, *options).returncode, 0)

    def test_coordinate_order_with_a_single_monomial(self):
        # x^4 against |y|^4 distinguishes the two Fourier coordinates.
        candidate = {
            "residue": 1,
            "P": [[0, 0, 0, 0, 1], [0] * 6, [0] * 7],
            "B": [0, 0, 0, 1],
        }
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "coefficients.json"
            path.write_text(json.dumps({"scale": 1, "candidates": [candidate]}))
            result = run_check(path, FLOW, "--factor", "2")
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_balance_ergodicity_and_strict_entropy(self):
        # Adding an off-diagonal edge breaks stationarity. The second flow has
        # two closed components. The last flow is iid on two digits (h=log 2).
        unbalanced = [[1] * 4 for _ in range(4)]
        unbalanced[0][1] += 1
        disconnected = [[1, 1, 1, 0] for _ in range(3)] + [[0, 0, 0, 1]]
        two_digits = [[1, 1, 0, 0] for _ in range(2)] + [[0] * 4 for _ in range(2)]
        cases = (
            (unbalanced, "incoming and outgoing"),
            (disconnected, "strongly connected"),
            (two_digits, "entropy"),
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "flow.json"
            for flow, message in cases:
                with self.subTest(message=message):
                    path.write_text(json.dumps({"flow": flow}))
                    result = run_check(CANDIDATES, path)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(message, result.stderr)


if __name__ == "__main__":
    unittest.main()

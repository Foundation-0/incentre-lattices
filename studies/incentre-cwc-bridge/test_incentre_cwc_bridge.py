"""Isolated discovery, with the test runner's report on standard output."""

from fractions import Fraction
import importlib.util
from itertools import combinations
from pathlib import Path
import sys
import unittest


HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("silver_check", HERE / "verify_incentre_cwc_bridge.py")
check = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(check)


class BridgeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.blocks, _ = check.link()
        cls.total, cls.survivors = check.sixsets(cls.blocks)

    def test_small_and_near_zero_signs(self):
        # Consecutive Pell convergents alternate above and below the root.
        p, q = 1, 1
        for _ in range(80):
            self.assertEqual(check.nonneg((p, -q)), p*p-2*q*q == 1)
            self.assertNotEqual(check.nonneg((p, -q)), check.nonneg((-p, q)))
            self.assertTrue(check.nonneg(check.sq((p, -q))))
            p, q = p+2*q, p+q
        self.assertTrue(check.nonneg((0, 0)))
        self.assertFalse(check.nonneg((-1, -1)))

    def test_integer_vectors_not_only_indicators(self):
        x, y = (-13, 0, 44, -5), (9, 1, -3, -5)
        for k in ((0, 0), (-1, 0), (0, -3), (-7, 5), check.C, check.R):
            self.assertEqual(check.scaled_dist(k, x, y), check.mul(check.sq(k), (2694, 0)))

    def test_exact_packing_contact(self):
        info = check.shell()
        self.assertEqual(info["packing_radius_squared"], (6, -4))
        self.assertEqual(info["signed_cross"], [8, 10, 12, 14, 16])
        self.assertEqual(info["signed_same"], [8, 16, 24])

    def test_local_realization(self):
        all_points = (1 << 23)-1
        for i in range(23):
            star = [b ^ (1 << i) for b in self.blocks if b & (1 << i)]
            self.assertEqual(len(star), 5)
            self.assertTrue(all(not (a & b) for a, b in combinations(star, 2)))
            self.assertEqual((all_points ^ sum(star) ^ (1 << i)).bit_count(), 2)

    def test_universe_and_affine_class(self):
        self.assertEqual(self.total, 100947)
        self.assertEqual(check.affine_classification()["bases"], 506)
        reps = {min(check.affine(x, 1, s) for s in x_shift(x)) for x in self.survivors}
        self.assertEqual(len(reps), 33)
        self.assertEqual(len(reps) * 23, len(self.survivors))

    def test_dual_masses_and_floors(self):
        for d, mass, bound in ((20, 1265, 63), (1000, 59984, 59)):
            with self.subTest(denominator=d):
                r = check.dual_check(d, check.DUAL[d], self.survivors)
                self.assertEqual((r["mass"], r["min_charge"], r["extension"]), (mass, d, bound))
                self.assertEqual(Fraction(r["ratio"]), Fraction(mass, d))
                self.assertEqual(r["tight"], 184)

    def test_fault_codes(self):
        self.assertEqual(set(check.controls(self.survivors)),
                         {"DUAL_COVER", "LINK_PAIR", "LEAVE", "SHELL", "CLEARANCE",
                          "SIGNED_SPECTRUM", "BINARY_SPECTRUM"})
        with self.assertRaises(check.CheckError) as caught:
            check.ledger(((1, 4, 1), (3, 22, 7)))
        self.assertEqual(caught.exception.code, "ORBIT_COLLISION")


def x_shift(x):
    return (-i for i in x)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.discover(str(HERE), pattern=Path(__file__).name)
    result = unittest.TextTestRunner(stream=sys.stdout).run(suite)
    sys.exit(not result.wasSuccessful())

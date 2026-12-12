#!/usr/bin/env python3
# SPDX-License-Identifier: MIT AND CC-BY-4.0
"""Isolated unittest suite for studies/brocot-unimodular-lattices (zero bare asserts)."""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
import unittest

_STUDY_DIR = Path(__file__).resolve().parent
if str(_STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(_STUDY_DIR))

import verify_brocot_lattices as vbl  # noqa: E402


class TestBrocotUnimodularLattices(unittest.TestCase):
    def test_full_verifier_passes_deterministically(self) -> None:
        r1 = vbl.run_all_checks()
        r2 = vbl.run_all_checks()
        self.assertTrue(r1["overall_pass"])
        self.assertEqual(r1, r2)

    def test_brocot_dominance_and_unimodularity(self) -> None:
        b = vbl.verify_brocot_scale_dominance()
        self.assertTrue(b["all_32_wins"])
        self.assertTrue(b["all_unimodular"])
        self.assertTrue(b["all_limit_den_exact"])
        self.assertTrue(b["geomean_by_q"]["256"]["geomean_exceeds_52x"])
        self.assertTrue(b["geomean_by_q"]["1024"]["geomean_exceeds_197x"])

    def test_pell_silver_incentre_bridge(self) -> None:
        p = vbl.verify_pell_silver_incentre_bridge()
        self.assertTrue(p["all_pell_identity_ok"])
        self.assertTrue(p["all_consecutive_unimodular_ok"])
        self.assertTrue(p["all_incentre_r_residual_ok"])
        self.assertTrue(p["all_incentre_tstar_residual_ok"])
        self.assertTrue(p["zsqrt2_shell_clearance_ok"])

    def test_gauss_lagrange_preserves_covolume(self) -> None:
        res = vbl.gauss_lagrange_reduce_2d((7, 22), (113, 355))
        self.assertEqual(abs(res["unimodular_det"]), 1)
        self.assertTrue(res["abs_det_preserved"])
        self.assertTrue(res["gram_det_preserved"])
        self.assertTrue(res["minkowski_reduced"])

    def test_obstructions_and_planted_faults(self) -> None:
        g = vbl.verify_gauss_lagrange_and_obstructions()
        self.assertTrue(g["all_gauss_lagrange_reduced_ok"])
        self.assertTrue(g["cayley_unit_norm_exact_zero"])
        self.assertTrue(g["dyadic_one_third_obstructed_0_64"])
        self.assertTrue(g["zu_113_not_two_wheel_smooth_64"])
        self.assertTrue(g["all_6_planted_faults_rejected"])
        with self.assertRaises(ValueError):
            vbl.gauss_lagrange_reduce_2d((4, 6), (6, 9))
        with self.assertRaises(ZeroDivisionError):
            vbl.q_div(Fraction(3, 5), Fraction(0, 1))


if __name__ == "__main__":
    unittest.main(verbosity=2)

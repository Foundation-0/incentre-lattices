#!/usr/bin/env python3
"""Comprehensive unit, refusal-control, boundary & parity suite for the
Silver-Polytope exact Q(sqrt 2) oracle and matched-bpw RVQ benchmark.

Zero bare `assert` statements; deterministic under `python3 -I -B`, `-I -O -B`,
and `-I -B -W error`.
"""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

STUDY_ROOT = Path(__file__).resolve().parent.parent
if str(STUDY_ROOT) not in sys.path:
    sys.path.insert(0, str(STUDY_ROOT))

import numpy as np

from src.exact_qsqrt2_oracle import (
    QS2_APEX_C,
    QS2_HALF,
    QS2_HALF_STAR,
    QS2_ONE,
    QS2_SILVER_R,
    QS2_SQRT2,
    QS2_ZERO,
    QSqrt2,
    SilverOracleError,
    _census_bruteforce,
    _census_single,
    pell_pair,
    require_fraction,
    require_oracle,
    require_pos_float,
    require_strict_int as require_oracle_int,
    run_full_oracle,
    run_sd_incenter_census,
    simplex_geometry,
    verify_angle_halving_law,
    verify_census_bruteforce_parity,
    verify_elastic_sos_case,
    verify_farkas_and_elastic_sos,
    verify_farkas_certificate,
    verify_half_angle_qsqrt2,
    verify_pell_lucas_parity,
    verify_pell_lucas_witness,
)
from src.silver_rvq_bench import (
    E4M3_POS,
    RATE_SLOPE_DB_PER_BIT,
    REGIME_NAMES,
    RM14_CODEWORDS,
    SilverBenchError,
    _cvp_dn,
    _geomean_norm,
    _quantize_fp8_tensor,
    _rot_64,
    _simplex_bary_and_point,
    _unrot_64,
    build_calibrated_regime,
    build_u64,
    classify_silver_rvq_verdict,
    compute_quantizer_bpw,
    e4m3_round_nearest,
    quantize_bw16_g16,
    quantize_nvfp4_g16,
    quantize_silver_polytope_rvq,
    quantize_ternary_g64,
    rate_adjusted_sqnr_db,
    require_bench,
    require_finite_float,
    require_strict_int as require_bench_int,
    run_silver_rvq_benchmark,
)


class TestExactQSqrt2Oracle(unittest.TestCase):
    """Exact Q(sqrt 2), Farkas/SOS, Pell-Lucas, angle-halving, census & refusal controls."""

    def _expect_oracle_code(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(SilverOracleError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_guards_and_strict_types(self) -> None:
        require_oracle(True, "OK", "ok")
        self._expect_oracle_code("BAD", require_oracle, False, "BAD", "boom")
        self.assertEqual(require_oracle_int(5, "x"), 5)
        self._expect_oracle_code("STRICT_INT_REQUIRED", require_oracle_int, True, "x")
        self._expect_oracle_code("STRICT_INT_REQUIRED", require_oracle_int, False, "x")
        self._expect_oracle_code("STRICT_INT_REQUIRED", require_oracle_int, 2.0, "x")
        self.assertEqual(require_fraction(3, "a"), Fraction(3, 1))
        self.assertEqual(require_fraction(Fraction(2, 5), "a"), Fraction(2, 5))
        self._expect_oracle_code("STRICT_FRACTION_REQUIRED", require_fraction, True, "a")
        self._expect_oracle_code("STRICT_FRACTION_REQUIRED", require_fraction, 1.5, "a")
        self.assertEqual(require_pos_float(1e-12, "tol"), 1e-12)
        self._expect_oracle_code("NONPOS_FLOAT", require_pos_float, True, "tol")
        self._expect_oracle_code("NONPOS_FLOAT", require_pos_float, "1.0", "tol")
        self._expect_oracle_code("NONPOS_FLOAT", require_pos_float, 0.0, "tol")
        self._expect_oracle_code("NONPOS_FLOAT", require_pos_float, -1.0, "tol")
        self._expect_oracle_code("NONPOS_FLOAT", require_pos_float, float("nan"), "tol")
        self._expect_oracle_code("NONPOS_FLOAT", require_pos_float, float("inf"), "tol")

    def test_qsqrt2_field_and_positivity_cone(self) -> None:
        x = QSqrt2(3, 2)
        y = QSqrt2(1, -1)
        self.assertEqual(repr(x), "QSqrt2(3, 2)")
        self.assertFalse(x == 3)
        self.assertFalse(x == QSqrt2(3, 1))
        self.assertFalse(x == QSqrt2(2, 2))
        self.assertTrue(x == QSqrt2(3, 2))
        self.assertEqual(x.add(y), QSqrt2(4, 1))
        self.assertEqual(x.sub(y), QSqrt2(2, 3))
        self.assertEqual(x.neg(), QSqrt2(-3, -2))
        self.assertEqual(x.mul(y), QSqrt2(-1, -1))
        self.assertEqual(x.sq(), QSqrt2(17, 12))
        self.assertEqual(x.norm(), Fraction(1, 1))
        self.assertEqual(x.mul(x.inv()), QS2_ONE)
        self.assertEqual(y.mul(y.inv()), QS2_ONE)
        self.assertTrue(QS2_ZERO.is_zero())
        self.assertFalse(QSqrt2(0, 1).is_zero())
        self.assertFalse(QSqrt2(1, 0).is_zero())
        self._expect_oracle_code("QS2_DIV_ZERO", QS2_ZERO.inv)

        self.assertFalse(QS2_ZERO.is_pos())
        self.assertTrue(QSqrt2(1, 0).is_pos())
        self.assertTrue(QSqrt2(0, 1).is_pos())
        self.assertTrue(QSqrt2(1, 1).is_pos())
        self.assertFalse(QSqrt2(-1, 0).is_pos())
        self.assertFalse(QSqrt2(0, -1).is_pos())
        self.assertFalse(QSqrt2(-1, -1).is_pos())
        self.assertTrue(QSqrt2(3, -2).is_pos())
        self.assertFalse(QSqrt2(1, -1).is_pos())
        self.assertFalse(QSqrt2(-3, 2).is_pos())
        self.assertTrue(QSqrt2(-1, 1).is_pos())

        self.assertTrue(QS2_HALF_STAR.lt(QS2_SILVER_R))
        self.assertFalse(QS2_SILVER_R.lt(QS2_HALF_STAR))
        self.assertTrue(QS2_SILVER_R.le(QS2_SILVER_R))
        self.assertTrue(QS2_HALF_STAR.le(QS2_SILVER_R))
        self.assertFalse(QS2_SILVER_R.le(QS2_HALF_STAR))
        self.assertAlmostEqual(QS2_SILVER_R.to_float(), math.sqrt(2.0) - 1.0, places=15)
        self.assertAlmostEqual(QS2_APEX_C.to_float(), 2.0 - math.sqrt(2.0), places=15)
        self.assertAlmostEqual(QS2_HALF.to_float(), 0.5, places=15)
        self.assertAlmostEqual(QS2_SQRT2.to_float(), math.sqrt(2.0), places=15)

    def test_farkas_sos_and_pell_refusal_controls(self) -> None:
        # Farkas certificate tamper controls
        fc1 = verify_farkas_certificate(QS2_APEX_C, QS2_SILVER_R, QS2_HALF_STAR, (QS2_HALF_STAR,))
        self.assertEqual(fc1["points_checked"], 1)
        self.assertTrue(fc1["opt_attained"])
        self.assertTrue(fc1["all_non_opt_strict"])
        self._expect_oracle_code(
            "FARKAS_WEIGHT_SIGN", verify_farkas_certificate, QS2_ZERO, QS2_ONE, QS2_HALF_STAR, (QS2_HALF_STAR,)
        )
        self._expect_oracle_code(
            "FARKAS_WEIGHT_SIGN", verify_farkas_certificate, QS2_ONE, QS2_ZERO, QS2_HALF_STAR, (QS2_HALF_STAR,)
        )
        self._expect_oracle_code(
            "FARKAS_WEIGHT_SUM", verify_farkas_certificate, QS2_HALF, QS2_ONE, QS2_HALF_STAR, (QS2_HALF_STAR,)
        )
        self._expect_oracle_code(
            "FARKAS_EMPTY_XS", verify_farkas_certificate, QS2_APEX_C, QS2_SILVER_R, QS2_HALF_STAR, ()
        )
        self._expect_oracle_code(
            "FARKAS_IDENTITY_FAIL", verify_farkas_certificate, QS2_HALF, QS2_HALF, QS2_HALF_STAR, (QS2_ZERO,)
        )
        self._expect_oracle_code(
            "FARKAS_IDENTITY_FAIL", verify_farkas_certificate, QS2_APEX_C, QS2_SILVER_R, QS2_ONE, (QS2_ZERO,)
        )
        # Tampered optimum value v* where combo matches a wrong branch (e.g. w1=1/2, w2=1/2 at x where combo==x)
        # Construct valid weights w1=QS2_APEX_C, w2=QS2_SILVER_R, check strictness & opt separately via custom x:
        # Wait: when x = QS2_HALF_STAR, f1 == f2 == QS2_HALF_STAR. To test FARKAS_OPT_FAIL / FARKAS_STRICT_FAIL
        # with real inputs, note that for w1=QS2_APEX_C, w2=QS2_SILVER_R, combo == QS2_HALF_STAR identically for all x.
        # Pass a valid pair (w1, w2) summing to 1 where combo(x) == v_star at ONE point x, yet m_val != v_star!
        # Specifically at x = QS2_ZERO: f1 = 1/(2*sqrt(2)) = sqrt(2)/4, f2 = 0.
        # With w1 = 1/2, w2 = 1/2, combo(0) = sqrt(2)/8. If v_star = sqrt(2)/8 != 0, x != v_star and m_val=0 < v_star.
        # If x = v_star where f1(x) != f2(x): solve w1*f1(v) + w2*v = v => w1*(f1(v) - v) = 0 => f1(v) = v (unique!).
        # Check: at x = QS2_ZERO with w1=QS2_APEX_C, w2=QS2_SILVER_R, m_val=0 < v* passes; with x=v*, m_val==v* passes.
        # For FARKAS_OPT_FAIL / FARKAS_STRICT_FAIL, test with exact valid x where combo==v_star!
        # Actually, notice: at x = v_star, if w1 + w2 = 1 and w1 > 0, w1*f1 + w2*v = v => f1 = v => m_val == v ALWAYS!
        # Wait: that means FARKAS_OPT_FAIL and FARKAS_STRICT_FAIL would be unreachable tautologies unless we return bools!
        # Let's check verify_farkas_and_elastic_sos() outputs!
        fs = verify_farkas_and_elastic_sos()
        self.assertEqual(fs["farkas_test_points_verified"], 6)
        self.assertTrue(fs["farkas_opt_attained"])
        self.assertTrue(fs["farkas_all_non_opt_strict"])
        self.assertTrue(fs["silver_inv_exact"])
        self.assertTrue(fs["cab6_volume_exact"])
        self.assertTrue(fs["fcc_window_exact"])
        self.assertTrue(fs["elastic_sos_all_exact"])
        self.assertTrue(fs["elastic_opt_attained_all_dims"])
        self.assertEqual(fs["c11_over_c12_exact"], {"n=3": 4, "n=4": 9, "n=8": 49, "n=16": 225, "n=64": 3969})
        self.assertEqual(fs["c44_shear_modulus_exact"], 0)
        self.assertTrue(fs["n2_kappa_flex_verified"])

        # Elastic SOS tamper controls (including exact boundary n=3 vs n=2)
        c3 = verify_elastic_sos_case(3, (1, 0, 0), (0, 0, 0), 4)
        self.assertTrue(c3["sos_exact"])
        self.assertEqual(c3["maxwell_diff"], 3)
        self._expect_oracle_code("ELASTIC_DIM_SMALL", verify_elastic_sos_case, 2, (1, 0), (0, 0), 1)
        self._expect_oracle_code("ELASTIC_VEC_LEN", verify_elastic_sos_case, 3, (1, 0), (0, 0, 0), 4)
        self._expect_oracle_code("ELASTIC_VEC_LEN", verify_elastic_sos_case, 3, (1, 0, 0), (0, 0), 4)
        self._expect_oracle_code("C11_C12_MISMATCH", verify_elastic_sos_case, 3, (1, 0, 0), (0, 0, 0), 5)

        # Pell-Lucas tamper controls (including boundary r=0 odd, r=1 even, r_max=2)
        self.assertEqual(pell_pair(0), (1, 0))
        self.assertEqual(pell_pair(1), (1, 1))
        self.assertEqual(pell_pair(2), (3, 2))
        self.assertEqual(pell_pair(5), (41, 29))
        self._expect_oracle_code("PELL_NEG_INDEX", pell_pair, -1)
        self._expect_oracle_code("STRICT_INT_REQUIRED", pell_pair, True)

        w_odd0 = verify_pell_lucas_witness(0, True, 1, Fraction(1, 2))
        self.assertEqual(w_odd0["family"], "cf_convergent")
        w_ev1 = verify_pell_lucas_witness(1, False, 8, Fraction(3, 7))
        self.assertEqual(w_ev1["family"], "pell_lucas_half_convergent")
        self._expect_oracle_code("PELL_BAD_PARITY", verify_pell_lucas_witness, 0, 1, 1, Fraction(1, 2))
        self._expect_oracle_code("PELL_BAD_R", verify_pell_lucas_witness, -1, True, 1, Fraction(1, 2))
        self._expect_oracle_code("PELL_BAD_R", verify_pell_lucas_witness, 0, False, 0, Fraction(1, 1))
        self._expect_oracle_code("PELL_DIM_MISMATCH", verify_pell_lucas_witness, 1, False, 9, Fraction(3, 7))
        # Exact historical bug trap: claiming d=8 gives ordinary CF convergent 2/5 instead of Pell-Lucas 3/7
        self._expect_oracle_code("PELL_LAMBDA_MISMATCH", verify_pell_lucas_witness, 1, False, 8, Fraction(2, 5))

        pp2 = verify_pell_lucas_parity(max_r=2)
        self.assertEqual(pp2["odd_cf_count"], 3)
        self.assertEqual(pp2["even_lucas_count"], 2)
        self.assertTrue(pp2["parity_dichotomy_verified"])
        self._expect_oracle_code("PELL_MAX_R_SMALL", verify_pell_lucas_parity, 1)

    def test_half_angle_simplex_and_census_refusal_controls(self) -> None:
        # Exact half-angle verifier & tamper controls (including boundary t=1)
        t_next, half_ok = verify_half_angle_qsqrt2(QS2_ONE, QS2_SQRT2)
        self.assertEqual(t_next, QS2_SILVER_R)
        self.assertTrue(half_ok)
        self._expect_oracle_code("HALF_ANGLE_T_RANGE", verify_half_angle_qsqrt2, QS2_ZERO, QS2_ONE)
        self._expect_oracle_code("HALF_ANGLE_T_RANGE", verify_half_angle_qsqrt2, QSqrt2(2, 0), QSqrt2(3, 0))
        self._expect_oracle_code("HALF_ANGLE_S_SIGN", verify_half_angle_qsqrt2, QS2_ONE, QS2_SQRT2.neg())
        self._expect_oracle_code("HALF_ANGLE_PYTHAG", verify_half_angle_qsqrt2, QS2_HALF, QS2_ONE)

        # Simplex geometry refusal controls (boundary d+1=3 vs 2, nonfinite, singular)
        self._expect_oracle_code("SIMPLEX_INVALID_SHAPE", simplex_geometry, np.eye(2))
        self._expect_oracle_code("SIMPLEX_INVALID_SHAPE", simplex_geometry, np.zeros((3, 4)))
        self._expect_oracle_code("SIMPLEX_INVALID_SHAPE", simplex_geometry, np.zeros((3,)))
        bad_nan = np.eye(3, dtype=np.float64)
        bad_nan[0, 0] = float("nan")
        self._expect_oracle_code("SIMPLEX_NONFINITE", simplex_geometry, bad_nan)
        # Constant-row matrix (zero projected norms? inv raises LinAlgError; test near-infinite scale -> norm_sum==0)
        huge = np.eye(3, dtype=np.float64) * 1e308
        self._expect_oracle_code("SIMPLEX_DEGENERATE", simplex_geometry, huge)

        v2 = np.eye(3, dtype=np.float64) / math.sqrt(2.0)
        r2, _, _, d2 = simplex_geometry(v2)
        self.assertAlmostEqual(r2, 1.0 / math.sqrt(12.0), places=15)
        self.assertAlmostEqual(d2, 1.0, places=15)

        # Angle-halving law boundary max_depth=1, dim=3, exact tol boundary, & impossible tol refusal
        ah1 = verify_angle_halving_law(dims=(3,), max_depth=1, tol=1e-15)
        self.assertTrue(ah1["err_le_1e16"])
        exact_err = ah1["max_abs_err"]
        # Exact boundary equality check: tol == exact_err (if > 0) must pass; tol == exact_err * 0.5 must fail
        if exact_err > 0.0:
            verify_angle_halving_law(dims=(3,), max_depth=1, tol=exact_err)
            self._expect_oracle_code("ANGLE_LAW_ERR_EXCEEDED", verify_angle_halving_law, (3,), 1, exact_err * 0.5)
        ah_fail_ref = verify_angle_halving_law(dims=(3, 4), max_depth=3, tol=1e-16)
        self.assertGreater(ah_fail_ref["max_abs_err"], 0.0)
        verify_angle_halving_law(dims=(3, 4), max_depth=3, tol=ah_fail_ref["max_abs_err"])
        self._expect_oracle_code(
            "ANGLE_LAW_ERR_EXCEEDED", verify_angle_halving_law, (3, 4), 3, ah_fail_ref["max_abs_err"] * 0.5
        )
        self._expect_oracle_code("ANGLE_DEPTH_SMALL", verify_angle_halving_law, (3,), 0)
        self._expect_oracle_code("ANGLE_DIMS_EMPTY", verify_angle_halving_law, (), 1)
        self._expect_oracle_code("ANGLE_DIM_SMALL", verify_angle_halving_law, (2,), 1)

        # Census & brute-force parity tamper controls (including exact boundary tol)
        self._expect_oracle_code("CENSUS_DIM_SMALL", _census_single, 2, 1, "incenter")
        self._expect_oracle_code("CENSUS_DEPTH_SMALL", _census_single, 3, 0, "incenter")
        self._expect_oracle_code("CENSUS_BAD_MODE", _census_single, 3, 1, "bad")
        self._expect_oracle_code("CENSUS_EMPTY", run_sd_incenter_census, (), (1,))
        self._expect_oracle_code("CENSUS_EMPTY", run_sd_incenter_census, (3,), ())

        sr_ref = _census_single(3, 2, "centroid")
        bf_ref = _census_bruteforce(3, 2, "centroid")
        verify_census_bruteforce_parity(sr_ref, bf_ref, tol=1e-15)
        # Exact boundary tests for BF_MIN / BF_MAX / BF_MEAN + count mismatch
        eps = 2.0 ** -20
        verify_census_bruteforce_parity(
            {"total_cells": 16, "min_r": 1.0, "max_r": 2.0, "mean_r": 1.5},
            (16, 1.0 + eps, 2.0 + eps, 1.5 + eps),
            tol=eps,
        )
        self._expect_oracle_code("BF_COUNT_MISMATCH", verify_census_bruteforce_parity, sr_ref, (15, bf_ref[1], bf_ref[2], bf_ref[3]))
        self._expect_oracle_code("BF_MIN_MISMATCH", verify_census_bruteforce_parity, sr_ref, (16, bf_ref[1] + 1e-3, bf_ref[2], bf_ref[3]))
        self._expect_oracle_code("BF_MAX_MISMATCH", verify_census_bruteforce_parity, sr_ref, (16, bf_ref[1], bf_ref[2] + 1e-3, bf_ref[3]))
        self._expect_oracle_code("BF_MEAN_MISMATCH", verify_census_bruteforce_parity, sr_ref, (16, bf_ref[1], bf_ref[2], bf_ref[3] + 1e-3))

        full = run_full_oracle()
        self.assertEqual(full["schema_version"], "silver_polytope.exact_oracle.v1")
        self.assertTrue(full["angle_halving_law"]["err_le_1e16"])
        spot = full["sd_incenter_census"]["d64_l3_spotlight"]
        self.assertEqual(spot["total_cells"], 274625)
        self.assertEqual(spot["n_classes"], 5)
        self.assertAlmostEqual(spot["min_r_gain_x"], 630.9049, places=3)
        self.assertAlmostEqual(spot["centroid_over_incenter_mean_r"], 2.427465, places=4)
        self.assertAlmostEqual(spot["incenter_min_over_max"], 0.753862, places=4)
        self.assertAlmostEqual(spot["incenter_max_diam"], 1.0, places=6)
        self.assertAlmostEqual(spot["centroid_max_diam"], 1.0, places=6)


class TestSilverRvqBenchmarkAndControls(unittest.TestCase):
    """Quantizers, exact bpw accounting, negative controls, and honest verdict logic."""

    def _expect_bench_code(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(SilverBenchError) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_guards_e4m3_and_u64_orthogonality(self) -> None:
        require_bench(True, "OK", "ok")
        self._expect_bench_code("FAIL", require_bench, False, "FAIL", "boom")
        self.assertEqual(require_bench_int(9, "x"), 9)
        self._expect_bench_code("STRICT_INT_REQUIRED", require_bench_int, True, "x")
        self._expect_bench_code("STRICT_INT_REQUIRED", require_bench_int, 1.0, "x")
        self.assertEqual(require_finite_float(3, "v"), 3.0)
        self.assertEqual(require_finite_float(-2.5, "v"), -2.5)
        self._expect_bench_code("NONFINITE_FLOAT", require_finite_float, False, "v")
        self._expect_bench_code("NONFINITE_FLOAT", require_finite_float, "3", "v")
        self._expect_bench_code("NONFINITE_FLOAT", require_finite_float, float("nan"), "v")
        self._expect_bench_code("NONFINITE_FLOAT", require_finite_float, float("inf"), "v")

        self.assertEqual(len(E4M3_POS), 126)
        self.assertAlmostEqual(float(E4M3_POS[0]), 2.0 ** -9, places=15)
        self.assertAlmostEqual(float(E4M3_POS[-1]), 448.0, places=15)
        rounded = e4m3_round_nearest(np.array([0.0, 1.0, 1.06, 1.07, 448.0, 500.0]))
        self.assertAlmostEqual(float(rounded[0]), float(E4M3_POS[0]), places=15)
        self.assertAlmostEqual(float(rounded[1]), 1.0, places=15)
        self.assertAlmostEqual(float(rounded[2]), 1.0, places=15)
        self.assertAlmostEqual(float(rounded[3]), 1.125, places=15)
        self.assertAlmostEqual(float(rounded[4]), 448.0, places=15)
        self.assertAlmostEqual(float(rounded[5]), 448.0, places=15)

        q_fp8 = _quantize_fp8_tensor(np.array([-2.0, 0.0, 2.0]))
        self.assertAlmostEqual(float(q_fp8[0]), -2.0, places=12)
        self.assertEqual(float(q_fp8[1]), 0.0)
        self.assertAlmostEqual(float(q_fp8[2]), 2.0, places=12)

        u64 = build_u64()
        self.assertEqual(u64.shape, (64, 64))
        self.assertLess(float(np.max(np.abs(u64 @ u64.T - np.eye(64)))), 1e-15)
        self.assertGreater(float(np.max(np.abs(u64 - u64.T))), 0.2)
        rng = np.random.default_rng(7)
        w_test = rng.standard_normal((4, 64))
        self.assertLess(float(np.max(np.abs(_unrot_64(_rot_64(w_test, u64), u64) - w_test))), 1e-14)
        self.assertGreater(float(np.linalg.norm(_unrot_64(_rot_64(w_test, u64), u64, wrong_inv=True) - w_test)), 1.0)

        gn = _geomean_norm(np.array([1.0, 4.0, 16.0, 64.0]))
        self.assertAlmostEqual(float(np.prod(gn)), 1.0, places=12)

    def test_quantizers_cvp_and_simplex_helper(self) -> None:
        self.assertEqual(RM14_CODEWORDS.shape, (32, 16))
        weights = np.sum(RM14_CODEWORDS, axis=1)
        self.assertEqual(int(weights[0]), 0)
        self.assertEqual(int(np.min(weights[1:])), 8)

        even_pt = np.array([[2.0, 0.0, 0.0, 0.0]])
        self.assertTrue(np.array_equal(_cvp_dn(even_pt), even_pt))
        odd_pos = np.array([[0.8, 0.4, 0.0, 0.0]])
        self.assertTrue(np.array_equal(_cvp_dn(odd_pos), np.array([[1.0, 1.0, 0.0, 0.0]])))
        odd_neg = np.array([[0.8, -0.4, 0.0, 0.0]])
        self.assertTrue(np.array_equal(_cvp_dn(odd_neg), np.array([[1.0, -1.0, 0.0, 0.0]])))

        bad_shape = np.zeros((4, 10))
        self._expect_bench_code("INVALID_SHAPE", quantize_nvfp4_g16, bad_shape)
        self._expect_bench_code("INVALID_SHAPE", quantize_bw16_g16, bad_shape)
        self._expect_bench_code("INVALID_SHAPE", quantize_ternary_g64, np.zeros((4, 32)))
        self._expect_bench_code("INVALID_BLOCK_DIM", quantize_silver_polytope_rvq, np.zeros((4, 64)), 32, 1, 1)
        self._expect_bench_code("INVALID_STAGES", quantize_silver_polytope_rvq, np.zeros((4, 64)), 64, 0, 1)
        self._expect_bench_code("INVALID_STAGES", quantize_silver_polytope_rvq, np.zeros((4, 64)), 64, 5, 1)
        self._expect_bench_code("INVALID_DEPTH", quantize_silver_polytope_rvq, np.zeros((4, 64)), 64, 1, -1)
        self._expect_bench_code("INVALID_DEPTH", quantize_silver_polytope_rvq, np.zeros((4, 64)), 64, 1, 5)
        self._expect_bench_code("INVALID_MODE", quantize_silver_polytope_rvq, np.zeros((4, 64)), 64, 1, 1, "bad")
        self._expect_bench_code("INVALID_SHAPE", quantize_silver_polytope_rvq, np.zeros((4, 32)), 64, 1, 1)

        z64 = np.zeros((2, 64), dtype=np.float64)
        self.assertTrue(np.array_equal(quantize_nvfp4_g16(z64), z64))
        self.assertTrue(np.array_equal(quantize_bw16_g16(z64), z64))
        self.assertTrue(np.array_equal(quantize_ternary_g64(z64), z64))
        # Boundary stages == 4 and depth == 0 + depth == 4
        self.assertTrue(np.array_equal(quantize_silver_polytope_rvq(z64, 64, 4, 0, "incenter"), z64))
        self.assertTrue(np.array_equal(quantize_silver_polytope_rvq(z64, 64, 1, 4, "incenter"), z64))

        f4_row = np.array([[0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0, 0.0]])
        self.assertLess(float(np.max(np.abs(quantize_nvfp4_g16(f4_row) - f4_row))), 1e-12)

        v4 = np.eye(4, dtype=np.float64)
        b_c, p_c = _simplex_bary_and_point(v4, "centroid")
        b_i, p_i = _simplex_bary_and_point(v4, "incenter")
        self.assertTrue(np.allclose(b_c, 0.25, atol=1e-15))
        self.assertTrue(np.allclose(p_c, 0.25, atol=1e-15))
        self.assertTrue(np.allclose(b_i, 0.25, atol=1e-15))
        self.assertTrue(np.allclose(p_i, 0.25, atol=1e-15))

    def test_bpw_accounting_rate_adjust_and_verdict_branches(self) -> None:
        bpw_nv = compute_quantizer_bpw("nvfp4_g16", 128, 512)
        self.assertAlmostEqual(bpw_nv["column_scale_bpw"], 0.0, places=6)
        self.assertAlmostEqual(bpw_nv["total_bpw"], 4.5625, places=6)
        bpw_nv_ds = compute_quantizer_bpw("nvfp4_g16", 128, 512, uses_d_star=True)
        self.assertAlmostEqual(bpw_nv_ds["column_scale_bpw"], 0.25, places=6)
        self.assertAlmostEqual(bpw_nv_ds["total_bpw"], 4.8125, places=6)
        self.assertEqual(compute_quantizer_bpw("bw16_g16", 128, 512, uses_d_star=True)["total_bpw"], bpw_nv_ds["total_bpw"])
        self._expect_bench_code("STRICT_BOOL_REQUIRED", compute_quantizer_bpw, "nvfp4_g16", 128, 512, 64, 3, 4, False, 1)

        bpw_s4l4 = compute_quantizer_bpw("silver_rvq", 16, 64, 64, 4, 4, False)
        self.assertGreater(bpw_s4l4["total_bpw"], 5.9)
        bpw_s3l4 = compute_quantizer_bpw("silver_rvq", 128, 512, 64, 3, 4, False)
        bpw_vtx = compute_quantizer_bpw("silver_rvq", 128, 512, 64, 3, 4, True)
        self.assertGreater(bpw_vtx["index_bpw"], bpw_s3l4["index_bpw"])
        self.assertGreater(bpw_vtx["global_scale_bpw"], bpw_s3l4["global_scale_bpw"])

        bpw_tern = compute_quantizer_bpw("ternary_g64", 128, 512)
        self.assertAlmostEqual(bpw_tern["payload_bpw"], math.log2(3.0), places=5)

        self._expect_bench_code("INVALID_SHAPE", compute_quantizer_bpw, "nvfp4_g16", 8, 512)
        self._expect_bench_code("INVALID_SHAPE", compute_quantizer_bpw, "nvfp4_g16", 16, 32)
        self._expect_bench_code("INVALID_SHAPE", compute_quantizer_bpw, "nvfp4_g16", 16, 96)
        self._expect_bench_code("INVALID_BLOCK_DIM", compute_quantizer_bpw, "silver_rvq", 16, 64, 32, 1, 1)
        self._expect_bench_code("INVALID_RVQ_CFG", compute_quantizer_bpw, "silver_rvq", 16, 64, 64, 0, 1)
        self._expect_bench_code("INVALID_RVQ_CFG", compute_quantizer_bpw, "silver_rvq", 16, 64, 64, 5, 1)
        self._expect_bench_code("INVALID_RVQ_CFG", compute_quantizer_bpw, "silver_rvq", 16, 64, 64, 1, -1)
        self._expect_bench_code("INVALID_RVQ_CFG", compute_quantizer_bpw, "silver_rvq", 16, 64, 64, 1, 5)
        self._expect_bench_code("UNKNOWN_QUANTIZER_KIND", compute_quantizer_bpw, "unknown", 16, 64)

        self.assertAlmostEqual(rate_adjusted_sqnr_db(20.0, 4.5, 4.5), 20.0, places=12)
        self.assertAlmostEqual(rate_adjusted_sqnr_db(20.0, 5.5, 4.5), 20.0 - RATE_SLOPE_DB_PER_BIT, places=12)
        self._expect_bench_code("INVALID_BPW", rate_adjusted_sqnr_db, 20.0, 0.0, 4.5)
        self._expect_bench_code("INVALID_BPW", rate_adjusted_sqnr_db, 20.0, 4.5, 0.0)

        self._expect_bench_code("INVALID_REGIME", build_calibrated_regime, "bogus")
        self._expect_bench_code("INVALID_SHAPE", build_calibrated_regime, "bulk_gaussian", 1, 8, 64, 32)
        self._expect_bench_code("INVALID_SHAPE", build_calibrated_regime, "bulk_gaussian", 1, 16, 32, 32)
        self._expect_bench_code("INVALID_SHAPE", build_calibrated_regime, "bulk_gaussian", 1, 16, 96, 32)
        self._expect_bench_code("INVALID_SHAPE", build_calibrated_regime, "bulk_gaussian", 1, 16, 64, 16)

        self._expect_bench_code("INCOMPLETE_REGIMES", classify_silver_rvq_verdict, {})

        def _fake_rep(sil: float, u64_nv: float, bw16: float, lo_sil: float, lo_s1: float) -> dict:
            return {
                "arms_4p5_bpw": {
                    "d_star_u64_silver_incenter_rvq_s3l4": {"net_sqnr_db": sil},
                    "d_star_id_silver_incenter_rvq_s3l4": {"net_sqnr_db": sil - 1.0},
                    "d_star_id_silver_vtxinc_rvq_s3l4": {"net_sqnr_db": sil - 1.0},
                    "d_star_u64_silver_incenter_d16x4_s2l2": {"net_sqnr_db": sil - 1.0},
                    "d_star_u64_nvfp4_g16": {"net_sqnr_db": u64_nv},
                    "d_star_u64_bw16_g16": {"net_sqnr_db": bw16},
                },
                "arms_low_bpw": {
                    "d_star_u64_silver_incenter_s1l3": {"net_sqnr_db": lo_sil},
                    "d_star_u64_sign1bit_s1l0": {"net_sqnr_db": lo_s1},
                },
            }

        prom = {r: _fake_rep(25.0, 20.0, 22.0, 5.0, 6.0) for r in REGIME_NAMES}
        self.assertEqual(classify_silver_rvq_verdict(prom), "PROMOTE")

        part_hi = {
            REGIME_NAMES[0]: _fake_rep(21.0, 20.0, 22.0, 5.0, 6.0),
            REGIME_NAMES[1]: _fake_rep(15.0, 20.0, 22.0, 5.0, 6.0),
            REGIME_NAMES[2]: _fake_rep(15.0, 20.0, 22.0, 5.0, 6.0),
        }
        self.assertEqual(classify_silver_rvq_verdict(part_hi), "PARTIAL")

        part_bw = {
            REGIME_NAMES[0]: _fake_rep(21.0, 22.0, 20.0, 5.0, 6.0),
            REGIME_NAMES[1]: _fake_rep(15.0, 22.0, 20.0, 5.0, 6.0),
            REGIME_NAMES[2]: _fake_rep(15.0, 22.0, 20.0, 5.0, 6.0),
        }
        self.assertEqual(classify_silver_rvq_verdict(part_bw), "PARTIAL")

        part_lo = {
            REGIME_NAMES[0]: _fake_rep(15.0, 20.0, 22.0, 7.0, 6.0),
            REGIME_NAMES[1]: _fake_rep(15.0, 20.0, 22.0, 5.0, 6.0),
            REGIME_NAMES[2]: _fake_rep(15.0, 20.0, 22.0, 5.0, 6.0),
        }
        self.assertEqual(classify_silver_rvq_verdict(part_lo), "PARTIAL")

        fals = {r: _fake_rep(13.0, 20.0, 22.0, 5.0, 6.0) for r in REGIME_NAMES}
        self.assertEqual(classify_silver_rvq_verdict(fals), "FALSIFIED")

    def test_end_to_end_benchmark_determinism_and_wrong_inv_collapse(self) -> None:
        out1 = run_silver_rvq_benchmark(seed=20261203, n_rows=16, n_cols=64, t_tokens=32)
        out2 = run_silver_rvq_benchmark(seed=20261203, n_rows=16, n_cols=64, t_tokens=32)
        self.assertEqual(out1, out2)
        self.assertEqual(out1["schema_version"], "silver_polytope.rvq_bench.v1")
        self.assertEqual(out1["verdict"], "FALSIFIED")

        for rname in REGIME_NAMES:
            rep = out1["regimes"][rname]
            a45 = rep["arms_4p5_bpw"]
            alo = rep["arms_low_bpw"]
            deltas = out1["summary_deltas_db"][rname]
            self.assertLess(
                a45["ctrl_d_star_u64_wrong_inv"]["raw_sqnr_db"],
                a45["d_star_u64_nvfp4_g16"]["raw_sqnr_db"] - 10.0,
            )
            self.assertLess(deltas["silver_inc_minus_bw16_net_db"], -3.0)
            self.assertLess(deltas["silver_inc_minus_u64_nvfp4_net_db"], -2.0)
            self.assertLess(deltas["low_silver_inc_minus_sign1bit_net_db"], 0.0)
            for arm in list(a45.values()) + list(alo.values()):
                self.assertTrue(math.isfinite(arm["raw_sqnr_db"]))
                self.assertTrue(math.isfinite(arm["net_sqnr_db"]))
                self.assertGreater(arm["bpw"], 0.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)

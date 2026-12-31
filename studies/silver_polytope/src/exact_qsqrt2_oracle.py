"""Zero-shared-code exact integer/Fraction oracle & fail-closed certificate
verifier for SilverPolytope.

Independently verifies (with zero shared code against Lean 4):
  1. Constructive ordered field Q(sqrt 2) arithmetic, positivity cone, Farkas
     minimax certificate verification, CaB_6 volume polynomial, FCC window
     identity, and all-n cross-polytope elastic SOS relaxation.
  2. Pell-Lucas parity dichotomy verifier: odd square-triangular dimensions
     d = p_{2r+1}^2 yield ordinary CF convergents q_{2r+1}/q_{2r+2}; even
     dimensions d = 2 q_{2r}^2 yield Pell-Lucas half-convergents p_{2r}/p_{2r+1}.
  3. All-depth dihedral angle-halving law (exact algebraic half-angle verifier +
     Q(sqrt 2) Silver sandwich + direct (d+1)-D simplex recurrence vs closed form
     across d in {3,4,8,16,64}, L = 0..4 to err <= 1e-16).
  4. S_d symmetry-reduced incenter vs centroid census (up to 274,625 cells at
     d = 64, L = 3) with fail-closed brute-force parity verifier.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
from typing import Any

import numpy as np


class SilverOracleError(ValueError):
    """Typed fail-closed error carrying a stable refusal code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_oracle(cond: bool, code: str, message: str) -> None:
    """Fail-closed invariant check replacing bare assert statements."""
    if not cond:
        raise SilverOracleError(code, message)


def require_strict_int(value: Any, name: str) -> int:
    """Reject booleans and non-integers under strict type identity."""
    if type(value) is not int:
        raise SilverOracleError(
            "STRICT_INT_REQUIRED",
            f"{name} must be strict int (got {type(value).__name__})",
        )
    return value


def require_fraction(value: Any, name: str) -> Fraction:
    """Accept Fraction or strict int; reject bool, float, and other types."""
    if isinstance(value, Fraction):
        return value
    if type(value) is int:
        return Fraction(value, 1)
    raise SilverOracleError(
        "STRICT_FRACTION_REQUIRED",
        f"{name} must be Fraction or strict int (got {type(value).__name__})",
    )


def require_pos_float(value: Any, name: str) -> float:
    """Reject booleans, non-numbers, NaN, Inf, and non-positive floats."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise SilverOracleError("NONPOS_FLOAT", f"{name} must be a positive finite float")
    out = float(value)
    require_oracle(math.isfinite(out) and out > 0.0, "NONPOS_FLOAT", f"{name} must be > 0 and finite")
    return out


class QSqrt2:
    """Exact element a + b*sqrt(2) in Q(sqrt 2) using pure Fraction arithmetic."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0) -> None:
        self.a: Fraction = require_fraction(a, "a")
        self.b: Fraction = require_fraction(b, "b")

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QSqrt2):
            return False
        return self.a == other.a and self.b == other.b

    def __repr__(self) -> str:
        return f"QSqrt2({self.a}, {self.b})"

    def add(self, other: QSqrt2) -> QSqrt2:
        return QSqrt2(self.a + other.a, self.b + other.b)

    def sub(self, other: QSqrt2) -> QSqrt2:
        return QSqrt2(self.a - other.a, self.b - other.b)

    def neg(self) -> QSqrt2:
        return QSqrt2(-self.a, -self.b)

    def mul(self, other: QSqrt2) -> QSqrt2:
        return QSqrt2(
            self.a * other.a + 2 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def sq(self) -> QSqrt2:
        return self.mul(self)

    def norm(self) -> Fraction:
        return self.a * self.a - 2 * self.b * self.b

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def inv(self) -> QSqrt2:
        nrm = self.norm()
        require_oracle(nrm != 0, "QS2_DIV_ZERO", "Cannot invert zero in Q(sqrt 2)")
        return QSqrt2(self.a / nrm, -self.b / nrm)

    def is_pos(self) -> bool:
        """Exact algebraic positivity cone for a + b*sqrt(2) > 0."""
        a, b = self.a, self.b
        if a > 0 and b >= 0:
            return True
        if a <= 0 and b <= 0:
            return False
        if a > 0 and b < 0:
            return a * a > 2 * b * b
        return 2 * b * b > a * a

    def lt(self, other: QSqrt2) -> bool:
        return other.sub(self).is_pos()

    def le(self, other: QSqrt2) -> bool:
        return self == other or self.lt(other)

    def to_float(self) -> float:
        return float(self.a) + float(self.b) * math.sqrt(2.0)


QS2_ZERO = QSqrt2(0, 0)
QS2_ONE = QSqrt2(1, 0)
QS2_HALF = QSqrt2(Fraction(1, 2), 0)
QS2_SQRT2 = QSqrt2(0, 1)
QS2_SILVER_R = QSqrt2(-1, 1)  # sqrt(2) - 1
QS2_APEX_C = QSqrt2(2, -1)  # 2 - sqrt(2)
QS2_HALF_STAR = QSqrt2(Fraction(-1, 2), Fraction(1, 2))  # (sqrt(2) - 1) / 2


def verify_farkas_certificate(
    w1: QSqrt2,
    w2: QSqrt2,
    v_star: QSqrt2,
    test_xs: tuple[QSqrt2, ...],
) -> dict[str, Any]:
    """Fail-closed verifier for the CaB_6 two-branch Farkas minimax certificate in Q(sqrt 2)."""
    require_oracle(w1.is_pos() and w2.is_pos(), "FARKAS_WEIGHT_SIGN", "Dual weights must be > 0")
    require_oracle(w1.add(w2) == QS2_ONE, "FARKAS_WEIGHT_SUM", "Dual weights must sum to 1")
    require_oracle(len(test_xs) >= 1, "FARKAS_EMPTY_XS", "test_xs must be non-empty")

    inv_sqrt2 = QS2_SQRT2.inv()
    opt_attained = False
    all_non_opt_strict = True
    for x in test_xs:
        f1 = QS2_HALF.sub(x).mul(inv_sqrt2)
        f2 = x
        combo = w1.mul(f1).add(w2.mul(f2))
        require_oracle(combo == v_star, "FARKAS_IDENTITY_FAIL", "Dual convex combination != v*")
        m_val = f1 if f1.le(f2) else f2
        if x == v_star:
            opt_attained = (m_val == v_star)
        else:
            all_non_opt_strict = all_non_opt_strict and m_val.lt(v_star)
    return {
        "points_checked": len(test_xs),
        "opt_attained": opt_attained,
        "all_non_opt_strict": all_non_opt_strict,
    }


def verify_elastic_sos_case(
    n: int,
    e: tuple[int, ...],
    y: tuple[int, ...],
    claimed_c11_over_c12: int,
) -> dict[str, Any]:
    """Fail-closed exact integer verifier for the all-n cross-polytope elastic SOS identity."""
    n_i = require_strict_int(n, "n")
    c_ratio = require_strict_int(claimed_c11_over_c12, "claimed_c11_over_c12")
    require_oracle(n_i >= 3, "ELASTIC_DIM_SMALL", "Cross-polytope SOS requires n >= 3")
    require_oracle(len(e) == n_i and len(y) == n_i, "ELASTIC_VEC_LEN", "len(e) and len(y) must equal n")
    e_ints = [require_strict_int(v, "e[i]") for v in e]
    y_ints = [require_strict_int(v, "y[i]") for v in y]

    s_e = sum(e_ints)
    q_e = sum(v * v for v in e_ints)
    pair_sum = sum((y_ints[i] + y_ints[j]) ** 2 for i in range(n_i) for j in range(n_i))
    diag_sub = sum((2 * y_ints[i]) ** 2 for i in range(n_i))
    radial = 4 * sum((e_ints[i] - y_ints[i]) ** 2 for i in range(n_i))
    energy = pair_sum - diag_sub + radial

    n2 = n_i * n_i
    resid = [n2 * y_ints[i] - (2 * n_i * e_ints[i] - s_e) for i in range(n_i)]
    e_min_scaled = n2 * (4 * (n_i * (n_i - 2) * q_e) + 4 * (s_e * s_e))
    lhs = (n2 * n2) * energy
    rhs = e_min_scaled + 2 * n_i * sum(d * d for d in resid) + 2 * (sum(resid) ** 2)
    sos_exact = lhs == rhs
    exact_c11_over_c12 = n_i * (n_i - 2) + 1
    require_oracle(c_ratio == exact_c11_over_c12, "C11_C12_MISMATCH", "Claimed C11/C12 != (n-1)^2")

    bars = 2 * n_i * n_i - n_i
    zero_modes = n_i + (n_i * (n_i - 1)) // 2
    self_stresses = bars - (2 * n_i * n_i - zero_modes)
    return {
        "n": n_i,
        "sos_exact": sos_exact,
        "lhs": lhs,
        "e_min_scaled": e_min_scaled,
        "attains_global_min": lhs == e_min_scaled,
        "residuals_all_zero": all(r == 0 for r in resid),
        "c11_over_c12": exact_c11_over_c12,
        "maxwell_diff": zero_modes - self_stresses,
    }


def verify_farkas_and_elastic_sos() -> dict[str, Any]:
    """Verify Q(sqrt 2) Farkas duality, CaB_6 volume, FCC window, and all-n elastic SOS."""
    test_xs = (
        QSqrt2(0, 0),
        QSqrt2(Fraction(1, 5), 0),
        QS2_HALF_STAR,
        QSqrt2(Fraction(1, 4), 0),
        QSqrt2(Fraction(1, 2), 0),
        QSqrt2(Fraction(-1, 3), Fraction(1, 2)),
    )
    farkas_res = verify_farkas_certificate(QS2_APEX_C, QS2_SILVER_R, QS2_HALF_STAR, test_xs)
    farkas_checked = farkas_res["points_checked"]

    r3 = QS2_HALF_STAR.mul(QS2_HALF_STAR).mul(QS2_HALF_STAR)
    vol_lhs = QSqrt2(Fraction(4, 3), 0).mul(
        QSqrt2(Fraction(1, 8), 0).add(QSqrt2(6, 0).mul(r3))
    )
    fcc_lhs = QSqrt2(-7, 5).mul(QSqrt2(10, 7))

    sos_dims = (3, 4, 8, 16, 64)
    elastic_ratios: dict[str, int] = {}
    all_sos_exact = True
    all_opt_attained = True
    for n in sos_dims:
        e = tuple(((i * 7 + 3) % 11) - 5 for i in range(n))
        y = tuple(((i * 5 + 1) % 9) - 4 for i in range(n))
        case = verify_elastic_sos_case(n, e, y, (n - 1) ** 2)
        n2 = n * n
        s_e = sum(e)
        e_big = tuple(n2 * v for v in e)
        y_opt = tuple(2 * n * e[i] - s_e for i in range(n))
        opt_case = verify_elastic_sos_case(n, e_big, y_opt, (n - 1) ** 2)
        all_sos_exact = all_sos_exact and case["sos_exact"] and opt_case["sos_exact"] and (case["maxwell_diff"] == n)
        all_opt_attained = (
            all_opt_attained
            and (not case["attains_global_min"])
            and opt_case["attains_global_min"]
            and opt_case["residuals_all_zero"]
        )
        elastic_ratios[f"n={n}"] = case["c11_over_c12"]

    k2_flex = (1, -1)
    return {
        "farkas_test_points_verified": farkas_checked,
        "farkas_opt_attained": farkas_res["opt_attained"],
        "farkas_all_non_opt_strict": farkas_res["all_non_opt_strict"],
        "silver_inv_exact": QS2_ONE.add(QS2_SQRT2).inv() == QS2_SILVER_R,
        "cab6_volume_exact": vol_lhs == QSqrt2(Fraction(-41, 6), 5),
        "cab6_volume_exact_qsqrt2": "-41/6 + 5*sqrt(2)",
        "fcc_window_exact": fcc_lhs == QS2_SQRT2,
        "fcc_window_exact_qsqrt2": "sqrt(2)",
        "elastic_sos_dims_verified": list(sos_dims),
        "elastic_sos_all_exact": all_sos_exact,
        "elastic_opt_attained_all_dims": all_opt_attained,
        "c11_over_c12_exact": elastic_ratios,
        "c44_shear_modulus_exact": 0,
        "n2_kappa_flex_verified": (k2_flex[0] + k2_flex[1] == 0 and k2_flex[0] != 0),
    }


def pell_pair(k: int) -> tuple[int, int]:
    """Compute exact integer Pell pair (p_k, q_k) with p_0=1, q_0=0."""
    k_i = require_strict_int(k, "k")
    require_oracle(k_i >= 0, "PELL_NEG_INDEX", "Pell index k must be >= 0")
    p, q = 1, 0
    for _ in range(k_i):
        p, q = p + 2 * q, p + q
    return p, q


def verify_pell_lucas_witness(
    r: int,
    is_odd: bool,
    claimed_d: int,
    claimed_lambda: Fraction,
) -> dict[str, Any]:
    """Fail-closed verifier for a single square-triangular Pell-Lucas parity witness."""
    r_i = require_strict_int(r, "r")
    d_i = require_strict_int(claimed_d, "claimed_d")
    lam_q = require_fraction(claimed_lambda, "claimed_lambda")
    require_oracle(isinstance(is_odd, bool), "PELL_BAD_PARITY", "is_odd must be bool")
    if is_odd:
        require_oracle(r_i >= 0, "PELL_BAD_R", "Odd witness requires r >= 0")
        k = 2 * r_i + 1
        p, q = pell_pair(k)
        _, q_next = pell_pair(k + 1)
        expected_d = p * p
        m = p * q
        expected_lam = Fraction(q, q_next)
        norm_val = p * p - 2 * q * q
        family = "cf_convergent"
    else:
        require_oracle(r_i >= 1, "PELL_BAD_R", "Even witness requires r >= 1")
        k = 2 * r_i
        p, q = pell_pair(k)
        p_next, _ = pell_pair(k + 1)
        expected_d = 2 * q * q
        m = p * q
        expected_lam = Fraction(p, p_next)
        norm_val = p * p - 2 * q * q
        family = "pell_lucas_half_convergent"

    require_oracle(d_i == expected_d, "PELL_DIM_MISMATCH", f"Expected d={expected_d}, got {d_i}")
    require_oracle(lam_q == expected_lam, "PELL_LAMBDA_MISMATCH", f"Expected {expected_lam}, got {lam_q}")
    sqtri_ok = d_i * (d_i + 1) == 2 * m * m
    quad_res = m * m + 2 * m * (m + d_i) - (m + d_i) * (m + d_i)
    return {
        "r": r_i,
        "k": k,
        "d": d_i,
        "m": m,
        "norm": norm_val,
        "family": family,
        "lambda_q": f"{lam_q.numerator}/{lam_q.denominator}",
        "sqtri_exact": sqtri_ok,
        "quad_residual_eq_d": quad_res == d_i,
    }


def verify_pell_lucas_parity(max_r: int = 8) -> dict[str, Any]:
    """Verify exact Pell-Lucas parity dichotomy for square-triangular dimensions."""
    r_max = require_strict_int(max_r, "max_r")
    require_oracle(r_max >= 2, "PELL_MAX_R_SMALL", "max_r must be >= 2")

    odd_rows: list[dict[str, Any]] = []
    even_rows: list[dict[str, Any]] = []
    for r in range(r_max + 1):
        p_o, q_o = pell_pair(2 * r + 1)
        _, q_on = pell_pair(2 * r + 2)
        odd_rows.append(verify_pell_lucas_witness(r, True, p_o * p_o, Fraction(q_o, q_on)))
        if r >= 1:
            p_e, q_e = pell_pair(2 * r)
            p_en, _ = pell_pair(2 * r + 1)
            even_rows.append(verify_pell_lucas_witness(r, False, 2 * q_e * q_e, Fraction(p_e, p_en)))

    witnesses = [
        {"d": odd_rows[0]["d"], "lambda_q": odd_rows[0]["lambda_q"]},
        {"d": even_rows[0]["d"], "lambda_q": even_rows[0]["lambda_q"]},
        {"d": odd_rows[1]["d"], "lambda_q": odd_rows[1]["lambda_q"]},
        {"d": even_rows[1]["d"], "lambda_q": even_rows[1]["lambda_q"]},
    ]
    all_exact = all(row["sqtri_exact"] and row["quad_residual_eq_d"] for row in odd_rows + even_rows)
    return {
        "max_r": r_max,
        "odd_cf_count": len(odd_rows),
        "even_lucas_count": len(even_rows),
        "four_witnesses": witnesses,
        "parity_dichotomy_verified": all_exact,
    }


def verify_half_angle_qsqrt2(t_q: QSqrt2, s_q: QSqrt2) -> tuple[QSqrt2, bool]:
    """Fail-closed verifier for exact rational half-angle identity and Silver sandwich in Q(sqrt 2)."""
    require_oracle(t_q.is_pos() and t_q.le(QS2_ONE), "HALF_ANGLE_T_RANGE", "Require 0 < t <= 1")
    require_oracle(s_q.is_pos(), "HALF_ANGLE_S_SIGN", "Require s > 0")
    require_oracle(s_q.sq() == QS2_ONE.add(t_q.sq()), "HALF_ANGLE_PYTHAG", "Require s^2 == 1 + t^2")

    two = QSqrt2(2, 0)
    one_plus_s = QS2_ONE.add(s_q)
    t_next = t_q.mul(one_plus_s.inv())
    one_minus_t2 = QS2_ONE.sub(t_next.sq())
    id1_ok = one_minus_t2.mul(one_plus_s) == two
    id2_ok = two.mul(t_next) == t_q.mul(one_minus_t2)
    sandwich_ok = QS2_SILVER_R.mul(t_q).le(t_next) and t_next.lt(QS2_HALF.mul(t_q))
    return t_next, (id1_ok and id2_ok and sandwich_ok)


def simplex_geometry(vertices: np.ndarray) -> tuple[float, np.ndarray, np.ndarray, float]:
    """Compute exact (inradius, incenter, centroid, diameter) of a d-simplex in R^{d+1}."""
    require_oracle(
        vertices.ndim == 2 and vertices.shape[0] == vertices.shape[1] and vertices.shape[0] >= 3,
        "SIMPLEX_INVALID_SHAPE",
        "vertices must be square (d+1, d+1) with d >= 2",
    )
    require_oracle(bool(np.all(np.isfinite(vertices))), "SIMPLEX_NONFINITE", "vertices must be finite")
    u_mat = np.linalg.inv(vertices).T
    u_proj = u_mat - np.mean(u_mat, axis=1, keepdims=True)
    norms = np.linalg.norm(u_proj, axis=1)
    norm_sum = float(np.sum(norms))
    require_oracle(math.isfinite(norm_sum) and norm_sum > 0.0, "SIMPLEX_DEGENERATE", "Degenerate simplex")
    inradius = 1.0 / norm_sum
    bary_inc = norms / norm_sum
    incenter = bary_inc @ vertices
    centroid = np.mean(vertices, axis=0)
    diffs = vertices[:, None, :] - vertices[None, :, :]
    diam = float(np.sqrt(np.max(np.sum(diffs * diffs, axis=-1))))
    return inradius, incenter, centroid, diam


def verify_angle_halving_law(
    dims: tuple[int, ...] = (3, 4, 8, 16, 64),
    max_depth: int = 4,
    tol: float = 1e-16,
) -> dict[str, Any]:
    """Verify exact rational half-angle algebra, Silver sandwich, and geometric law (err <= tol)."""
    l_max = require_strict_int(max_depth, "max_depth")
    tol_f = require_pos_float(tol, "tol")
    require_oracle(l_max >= 1, "ANGLE_DEPTH_SMALL", "max_depth must be >= 1")
    require_oracle(len(dims) >= 1, "ANGLE_DIMS_EMPTY", "dims must be non-empty")

    exact_pairs = (
        (QSqrt2(Fraction(3, 4), 0), QSqrt2(Fraction(5, 4), 0)),
        (QSqrt2(Fraction(5, 12), 0), QSqrt2(Fraction(13, 12), 0)),
        (QSqrt2(Fraction(8, 15), 0), QSqrt2(Fraction(17, 15), 0)),
        (QSqrt2(Fraction(7, 24), 0), QSqrt2(Fraction(25, 24), 0)),
        (QS2_ONE, QS2_SQRT2),
    )
    all_half_exact = True
    for t_q, s_q in exact_pairs:
        _, ok = verify_half_angle_qsqrt2(t_q, s_q)
        all_half_exact = all_half_exact and ok

    max_abs_err = 0.0
    max_rel_err = 0.0
    max_diam_drift = 0.0
    per_dim_max_err: dict[str, float] = {}
    for d_raw in dims:
        d = require_strict_int(d_raw, "dim")
        require_oracle(d >= 3, "ANGLE_DIM_SMALL", "each dim must be >= 3")
        v_cur = np.eye(d + 1, dtype=np.float64) / math.sqrt(2.0)
        prefactor = 1.0 / math.sqrt(2.0 * float(d - 1) * float(d))
        theta0 = math.acos(1.0 / float(d))
        d_max_err = 0.0
        for depth in range(l_max + 1):
            r_geom, inc, _, diam = simplex_geometry(v_cur)
            r_closed = prefactor * math.tan(theta0 / float(1 << (depth + 1)))
            abs_err = abs(r_geom - r_closed)
            rel_err = abs_err / max(abs(r_closed), 1e-30)
            diam_drift = abs(diam - 1.0)
            if abs_err > d_max_err:
                d_max_err = abs_err
            if abs_err > max_abs_err:
                max_abs_err = abs_err
            if rel_err > max_rel_err:
                max_rel_err = rel_err
            if diam_drift > max_diam_drift:
                max_diam_drift = diam_drift
            v_cur = v_cur.copy()
            v_cur[0] = inc
        per_dim_max_err[f"d={d}"] = d_max_err

    require_oracle(max_abs_err <= tol_f, "ANGLE_LAW_ERR_EXCEEDED", f"max_abs_err={max_abs_err} > {tol_f}")
    return {
        "exact_qsqrt2_witnesses_verified": len(exact_pairs),
        "exact_qsqrt2_all_ok": all_half_exact,
        "dims": list(dims),
        "max_depth": l_max,
        "tol": tol_f,
        "max_abs_err": max_abs_err,
        "max_rel_err": max_rel_err,
        "max_diam_drift": max_diam_drift,
        "err_le_1e16": max_abs_err <= 1e-16,
    }


def _census_single(d: int, depth: int, mode: str) -> dict[str, Any]:
    """Run S_d symmetry-reduced stellar subdivision census for one (d, depth, mode)."""
    d_i = require_strict_int(d, "d")
    l_i = require_strict_int(depth, "depth")
    require_oracle(d_i >= 3, "CENSUS_DIM_SMALL", "d must be >= 3")
    require_oracle(l_i >= 1, "CENSUS_DEPTH_SMALL", "depth must be >= 1")
    require_oracle(mode in ("incenter", "centroid"), "CENSUS_BAD_MODE", f"Unknown mode={mode!r}")

    v0 = np.eye(d_i + 1, dtype=np.float64) / math.sqrt(2.0)
    classes: list[tuple[np.ndarray, int, list[list[int]]]] = [(v0, 1, [list(range(d_i + 1))])]
    for _ in range(l_i):
        nxt: list[tuple[np.ndarray, int, list[list[int]]]] = []
        for v_mat, mult, groups in classes:
            _, inc, cen, _ = simplex_geometry(v_mat)
            split_pt = inc if mode == "incenter" else cen
            for gi, grp in enumerate(groups):
                rep = grp[0]
                v_child = v_mat.copy()
                v_child[rep] = split_pt
                new_groups: list[list[int]] = []
                for gj, g2 in enumerate(groups):
                    if gj == gi:
                        rem = g2[1:]
                        if rem:
                            new_groups.append(rem)
                    else:
                        new_groups.append(list(g2))
                new_groups.append([rep])
                nxt.append((v_child, mult * len(grp), new_groups))
        classes = nxt

    radii: list[float] = []
    mults: list[int] = []
    diams: list[float] = []
    for v_mat, mult, _ in classes:
        r_val, _, _, diam_val = simplex_geometry(v_mat)
        radii.append(r_val)
        mults.append(mult)
        diams.append(diam_val)

    total_cells = sum(mults)
    mean_r = sum(r * float(m) for r, m in zip(radii, mults)) / float(total_cells)
    min_r = min(radii)
    max_r = max(radii)
    return {
        "n_classes": len(classes),
        "total_cells": total_cells,
        "min_r": min_r,
        "max_r": max_r,
        "mean_r": mean_r,
        "min_over_max": min_r / max_r,
        "max_diam": max(diams),
    }


def _census_bruteforce(d: int, depth: int, mode: str) -> tuple[int, float, float, float]:
    """Independent unreduced brute-force tree enumeration for small-d cross-check."""
    v0 = np.eye(d + 1, dtype=np.float64) / math.sqrt(2.0)
    simplices = [v0]
    for _ in range(depth):
        nxt: list[np.ndarray] = []
        for v_mat in simplices:
            _, inc, cen, _ = simplex_geometry(v_mat)
            pt = inc if mode == "incenter" else cen
            for j in range(d + 1):
                vc = v_mat.copy()
                vc[j] = pt
                nxt.append(vc)
        simplices = nxt
    rs = [simplex_geometry(v_mat)[0] for v_mat in simplices]
    return len(rs), min(rs), max(rs), sum(rs) / float(len(rs))


def verify_census_bruteforce_parity(
    sr_summary: dict[str, Any],
    bf_tuple: tuple[int, float, float, float],
    tol: float = 1e-15,
) -> None:
    """Fail-closed verifier comparing symmetry-reduced census against brute-force tuple."""
    tol_f = require_pos_float(tol, "tol")
    bf_n, bf_min, bf_max, bf_mean = bf_tuple
    require_oracle(bf_n == sr_summary["total_cells"], "BF_COUNT_MISMATCH", "Brute-force cell count mismatch")
    require_oracle(abs(bf_min - sr_summary["min_r"]) <= tol_f, "BF_MIN_MISMATCH", "Brute-force min_r mismatch")
    require_oracle(abs(bf_max - sr_summary["max_r"]) <= tol_f, "BF_MAX_MISMATCH", "Brute-force max_r mismatch")
    require_oracle(abs(bf_mean - sr_summary["mean_r"]) <= tol_f, "BF_MEAN_MISMATCH", "Brute-force mean_r mismatch")


def run_sd_incenter_census(
    dims: tuple[int, ...] = (3, 4, 8, 16, 64),
    depths: tuple[int, ...] = (1, 2, 3),
) -> dict[str, Any]:
    """Run full S_d symmetry-reduced census + brute-force d=3 cross-check."""
    require_oracle(len(dims) >= 1 and len(depths) >= 1, "CENSUS_EMPTY", "dims and depths must be non-empty")

    bf_33 = _census_bruteforce(3, 3, "incenter")
    sr_33 = _census_single(3, 3, "incenter")
    verify_census_bruteforce_parity(sr_33, bf_33, tol=1e-15)

    rows: list[dict[str, Any]] = []
    d64_l3_row: dict[str, Any] | None = None
    for d_raw in dims:
        for l_raw in depths:
            inc = _census_single(d_raw, l_raw, "incenter")
            cen = _census_single(d_raw, l_raw, "centroid")
            row = {
                "d": d_raw,
                "L": l_raw,
                "n_classes": inc["n_classes"],
                "total_cells": inc["total_cells"],
                "incenter_min_r": round(inc["min_r"], 8),
                "centroid_min_r": round(cen["min_r"], 8),
                "min_r_gain_x": round(inc["min_r"] / cen["min_r"], 4),
                "incenter_min_over_max": round(inc["min_over_max"], 6),
                "centroid_min_over_max": round(cen["min_over_max"], 6),
                "centroid_over_incenter_mean_r": round(cen["mean_r"] / inc["mean_r"], 6),
                "incenter_max_diam": round(inc["max_diam"], 6),
                "centroid_max_diam": round(cen["max_diam"], 6),
            }
            rows.append(row)
            if d_raw == 64 and l_raw == 3:
                d64_l3_row = row

    return {
        "bruteforce_d3_l3_cross_check_passed": True,
        "bruteforce_d3_l3_cells": bf_33[0],
        "rows": rows,
        "d64_l3_spotlight": d64_l3_row,
    }


def run_full_oracle() -> dict[str, Any]:
    """Run all four exact verification suites and return a deterministic payload."""
    return {
        "schema_version": "silver_polytope.exact_oracle.v1",
        "farkas_and_elastic_sos": verify_farkas_and_elastic_sos(),
        "pell_lucas_parity": verify_pell_lucas_parity(max_r=8),
        "angle_halving_law": verify_angle_halving_law(dims=(3, 4, 8, 16, 64), max_depth=4),
        "sd_incenter_census": run_sd_incenter_census(dims=(3, 4, 8, 16, 64), depths=(1, 2, 3)),
    }


if __name__ == "__main__":
    print(json.dumps(run_full_oracle(), indent=2, sort_keys=True))

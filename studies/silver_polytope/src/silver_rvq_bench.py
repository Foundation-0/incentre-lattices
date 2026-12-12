"""Rate-normalized proxy benchmark: d=64 Silver-Polytope Incenter RVQ
vs U_64 (NVFP4_g16), BW_16^int (4-bit lattice), and Id across calibrated
synthetic 14B/26B/31B linear-projection distribution regimes.

All bit-rates include EVERY payload, micro-scale, index, selector, global-scale,
and column-scaling (`d_star`, FP32 per column when used) bit. Both raw SQNR and
a rate-normalized SQNR proxy (`net_sqnr_db`, assuming a 6.0206 dB/bit slope) are
reported, alongside a rule-bound PROMOTE / PARTIAL / FALSIFIED verdict scoped to
that rate-normalized proxy assumption.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import sys
from typing import Any

import numpy as np

STUDY_ROOT = Path(__file__).resolve().parent.parent
if str(STUDY_ROOT) not in sys.path:
    sys.path.insert(0, str(STUDY_ROOT))

from src.exact_qsqrt2_oracle import simplex_geometry

# Canonical Sloane Class-III Had.16.3 row negative-entry bitmasks.
HAD163_ROW_NEG_MASKS: tuple[int, ...] = (
    0x0000, 0xAAAA, 0xCCCC, 0x6666, 0xF0F0, 0x5A5A, 0x3C3C, 0x9696,
    0xFF00, 0x17E8, 0x8B74, 0x639C, 0x2DD2, 0xC53A, 0x59A6, 0xB14E,
)

RATE_SLOPE_DB_PER_BIT: float = 20.0 * math.log10(2.0)
REGIME_NAMES: tuple[str, ...] = (
    "bulk_gaussian",
    "dual_outlier",
    "l2_gate_proj_heavy_spike",
)


class SilverBenchError(ValueError):
    """Typed fail-closed error carrying a stable refusal code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_bench(cond: bool, code: str, message: str) -> None:
    """Fail-closed invariant check replacing bare assert statements."""
    if not cond:
        raise SilverBenchError(code, message)


def require_strict_int(value: Any, name: str) -> int:
    """Reject booleans and non-integers under strict type identity."""
    if type(value) is not int:
        raise SilverBenchError(
            "STRICT_INT_REQUIRED",
            f"{name} must be strict int (got {type(value).__name__})",
        )
    return value


def require_finite_float(value: Any, name: str) -> float:
    """Reject booleans, non-numbers, NaN, and Inf."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise SilverBenchError("NONFINITE_FLOAT", f"{name} must be a real number")
    out = float(value)
    if not math.isfinite(out):
        raise SilverBenchError("NONFINITE_FLOAT", f"{name} must be finite")
    return out


def _build_e4m3_positive_table() -> np.ndarray:
    vals: list[float] = [float(m) * (2.0 ** -9) for m in range(1, 8)]
    for e in range(1, 16):
        for m in range(8):
            if e == 15 and m == 7:
                continue
            vals.append((2.0 ** (e - 7)) * (1.0 + float(m) / 8.0))
    return np.array(sorted(vals), dtype=np.float64)


E4M3_POS: np.ndarray = _build_e4m3_positive_table()


def e4m3_round_nearest(x: np.ndarray) -> np.ndarray:
    """Round nonnegative values onto the FP8 E4M3FN positive grid."""
    idx = np.searchsorted(E4M3_POS, x, side="left")
    hi = np.clip(idx, 0, len(E4M3_POS) - 1)
    lo = np.clip(idx - 1, 0, len(E4M3_POS) - 1)
    v_lo = E4M3_POS[lo]
    v_hi = E4M3_POS[hi]
    return np.where(np.abs(x - v_lo) <= np.abs(v_hi - x), v_lo, v_hi)


def _quantize_fp8_tensor(vals: np.ndarray) -> np.ndarray:
    """Quantize a 1D/2D array to signed FP8 E4M3 with a single FP32 tensor scale."""
    abs_v = np.abs(vals)
    v_max = max(float(np.max(abs_v)), 1e-12)
    g_scale = v_max / 448.0
    scaled = np.clip(abs_v / g_scale, 0.0, 448.0)
    q_mag = np.where(scaled > 0.0, e4m3_round_nearest(scaled), 0.0)
    return np.where(vals < 0.0, -q_mag, q_mag) * g_scale


def build_u64() -> np.ndarray:
    """Build exact orthogonal U_64 = H_4 kron Had.16.3."""
    h4 = np.array(
        [
            [1.0, 1.0, 1.0, 1.0],
            [1.0, -1.0, 1.0, -1.0],
            [1.0, 1.0, -1.0, -1.0],
            [1.0, -1.0, -1.0, 1.0],
        ],
        dtype=np.float64,
    ) * 0.5
    had163 = np.empty((16, 16), dtype=np.float64)
    for r, mask in enumerate(HAD163_ROW_NEG_MASKS):
        for c in range(16):
            had163[r, c] = -0.25 if ((mask >> c) & 1) else 0.25
    return np.kron(h4, had163)


def _rot_64(w: np.ndarray, u64: np.ndarray) -> np.ndarray:
    return (w.reshape(-1, 64) @ u64.T).reshape(w.shape)


def _unrot_64(w: np.ndarray, u64: np.ndarray, wrong_inv: bool = False) -> np.ndarray:
    inv_op = u64.T if wrong_inv else u64
    return (w.reshape(-1, 64) @ inv_op).reshape(w.shape)


def _geomean_norm(v: np.ndarray) -> np.ndarray:
    clamped = np.maximum(v, 1e-30)
    return clamped / math.exp(float(np.mean(np.log(clamped))))


def quantize_nvfp4_g16(x: np.ndarray) -> np.ndarray:
    """Two-level NVFP4 (FP4 E2M1 + FP8 E4M3 group-16 scale + FP32 row scale)."""
    require_bench(x.ndim == 2 and x.shape[1] % 16 == 0, "INVALID_SHAPE", "x must be 2D with K % 16 == 0")
    m, k = x.shape
    row_amax = np.max(np.abs(x), axis=-1, keepdims=True)
    g_scale = np.maximum(row_amax / (6.0 * 448.0), 1e-12)
    xb = x.reshape(m, k // 16, 16)
    s_raw = np.clip(np.max(np.abs(xb), axis=-1, keepdims=True) / (6.0 * g_scale[:, :, None]), 0.0, 448.0)
    s_fp8 = np.where(s_raw > 0.0, e4m3_round_nearest(s_raw), 0.0)
    eff_s = np.maximum(s_fp8 * g_scale[:, :, None], 1e-12)
    y = xb / eff_s
    ay = np.abs(y)
    q = np.zeros_like(ay)
    for thr, val in ((0.25, 0.5), (0.75, 1.0), (1.25, 1.5), (1.75, 2.0), (2.5, 3.0), (3.5, 4.0), (5.0, 6.0)):
        q = np.where(ay >= thr, val, q)
    q_signed = np.where(y < 0.0, -q, q)
    return (q_signed * eff_s).reshape(m, k)


def _build_rm14_codewords() -> np.ndarray:
    gens = (
        [1] * 16,
        [(j >> 0) & 1 for j in range(16)],
        [(j >> 1) & 1 for j in range(16)],
        [(j >> 2) & 1 for j in range(16)],
        [(j >> 3) & 1 for j in range(16)],
    )
    rows: list[list[int]] = []
    for mask in range(32):
        cw = [0] * 16
        for bit in range(5):
            if (mask >> bit) & 1:
                for j in range(16):
                    cw[j] ^= gens[bit][j]
        rows.append(cw)
    return np.array(rows, dtype=np.float64)


RM14_CODEWORDS: np.ndarray = _build_rm14_codewords()


def _cvp_dn(u: np.ndarray) -> np.ndarray:
    """Exact Conway-Sloane closest point in D_n (even coordinate sum)."""
    z = np.round(u)
    parity = (np.sum(z.astype(np.int64), axis=-1) & 1) != 0
    if not bool(np.any(parity)):
        return z
    err = u - z
    flat_z = z.reshape(-1, u.shape[-1])
    flat_err = err.reshape(-1, u.shape[-1])
    bad = np.nonzero(parity.reshape(-1))[0]
    sel_j = np.argmax(np.abs(flat_err[bad]), axis=-1)
    flat_z[bad, sel_j] += np.where(flat_err[bad, sel_j] >= 0.0, 1.0, -1.0)
    return flat_z.reshape(u.shape)


def quantize_bw16_g16(x: np.ndarray) -> np.ndarray:
    """Clipped 4-bit BW_16^int = 2*D_16 + RM(1,4) lattice quantizer with FP8 group-16 scale."""
    require_bench(x.ndim == 2 and x.shape[1] % 16 == 0, "INVALID_SHAPE", "x must be 2D with K % 16 == 0")
    m, k = x.shape
    r_lat = 7.0 * (2.0 ** (12.0 / 16.0))
    row_amax = np.max(np.abs(x), axis=-1, keepdims=True)
    g_scale = np.maximum(row_amax / (r_lat * 448.0), 1e-12)
    xb = x.reshape(m, k // 16, 16)
    s_raw = np.clip(np.max(np.abs(xb), axis=-1, keepdims=True) / (r_lat * g_scale[:, :, None]), 0.0, 448.0)
    s_fp8 = np.where(s_raw > 0.0, e4m3_round_nearest(s_raw), 0.0)
    eff_s = np.maximum(s_fp8 * g_scale[:, :, None], 1e-12)
    y = np.clip(xb / eff_s, -r_lat, r_lat).reshape(-1, 16)
    u = (y[:, None, :] - RM14_CODEWORDS[None, :, :]) * 0.5
    cand = 2.0 * _cvp_dn(u) + RM14_CODEWORDS[None, :, :]
    best = np.argmin(np.sum((y[:, None, :] - cand) ** 2, axis=-1), axis=-1)
    z16 = cand[np.arange(y.shape[0]), best, :]
    return (z16.reshape(m, k // 16, 16) * eff_s).reshape(m, k)


def quantize_ternary_g64(x: np.ndarray) -> np.ndarray:
    """Thresholded 1.585-bit ternary {-1, 0, +1} quantizer with FP8 per-64 scale."""
    require_bench(x.ndim == 2 and x.shape[1] % 64 == 0, "INVALID_SHAPE", "x must be 2D with K % 64 == 0")
    m, k = x.shape
    xb = x.reshape(-1, 64)
    # Optimal Gaussian threshold delta ~= 0.7 * mean(|x|)
    thresh = 0.7 * np.mean(np.abs(xb), axis=1, keepdims=True)
    q = np.where(xb > thresh, 1.0, np.where(xb < -thresh, -1.0, 0.0))
    denom = np.sum(q * q, axis=1, keepdims=True)
    gain = np.sum(xb * q, axis=1, keepdims=True) / np.maximum(denom, 1.0)
    gain_q = _quantize_fp8_tensor(gain)
    return (q * gain_q).reshape(m, k)


def _simplex_bary_and_point(v_mat: np.ndarray, mode: str) -> tuple[np.ndarray, np.ndarray]:
    if mode == "centroid":
        d = v_mat.shape[0]
        return np.full(d, 1.0 / float(d), dtype=np.float64), np.mean(v_mat, axis=0)
    _, inc, _, _ = simplex_geometry(v_mat)
    bary = np.linalg.solve(v_mat.T, inc)
    bary = np.maximum(bary, 1e-30)
    return bary / float(np.sum(bary)), inc


def quantize_silver_polytope_rvq(
    x: np.ndarray,
    block_dim: int = 64,
    stages: int = 3,
    depth: int = 4,
    mode: str = "incenter",
    allow_axis_vertex: bool = False,
) -> np.ndarray:
    """Multi-stage d-dim Silver-Polytope Incenter (or Centroid) RVQ.

    Each residual stage encodes:
      - `block_dim` orthant sign bits,
      - `depth * log2(block_dim)` exact stellar sub-simplex index bits,
      - `8` FP8 E4M3 optimal L2 gain bits (+ 1 FP32 tensor scale per stage),
      - optionally `1` bit selecting nearest cross-polytope axis vertex vs leaf center.
    """
    d = require_strict_int(block_dim, "block_dim")
    s_cnt = require_strict_int(stages, "stages")
    l_cnt = require_strict_int(depth, "depth")
    require_bench(d in (16, 64), "INVALID_BLOCK_DIM", "block_dim must be 16 or 64")
    require_bench(1 <= s_cnt <= 4, "INVALID_STAGES", "stages must be in [1, 4]")
    require_bench(0 <= l_cnt <= 4, "INVALID_DEPTH", "depth must be in [0, 4]")
    require_bench(mode in ("incenter", "centroid"), "INVALID_MODE", "mode must be incenter or centroid")
    require_bench(x.ndim == 2 and x.shape[1] % d == 0, "INVALID_SHAPE", "x must be 2D with K % block_dim == 0")

    m, k = x.shape
    blocks = x.reshape(-1, d)
    n_blk = blocks.shape[0]
    cache: dict[tuple[int, ...], tuple[np.ndarray, np.ndarray]] = {}

    def _get_alpha_center(pat: tuple[int, ...]) -> tuple[np.ndarray, np.ndarray]:
        if pat in cache:
            return cache[pat]
        v_mat = np.eye(d, dtype=np.float64)
        for slot in pat:
            _, pt = _simplex_bary_and_point(v_mat, mode)
            v_mat[slot] = pt
        res_pair = _simplex_bary_and_point(v_mat, mode)
        cache[pat] = res_pair
        return res_pair

    acc = np.zeros_like(blocks)
    res = blocks.copy()
    for _ in range(s_cnt):
        signs = np.where(res >= 0.0, 1.0, -1.0)
        abs_r = np.abs(res)
        l1 = np.sum(abs_r, axis=1, keepdims=True)
        beta = np.where(l1 > 1e-30, abs_r / np.maximum(l1, 1e-30), 1.0 / float(d))
        perm = np.broadcast_to(np.arange(d, dtype=np.int32), (n_blk, d)).copy()
        groups: dict[tuple[int, ...], np.ndarray] = {(): np.arange(n_blk, dtype=np.int32)}

        for _step in range(l_cnt):
            nxt_groups: dict[tuple[int, ...], list[int]] = {}
            for pat, rows in groups.items():
                alpha, _ = _get_alpha_center(pat)
                ratios = beta[rows] / alpha[None, :]
                j_star = np.argmin(ratios, axis=1)
                t_val = ratios[np.arange(len(rows)), j_star]
                b_new = beta[rows] - t_val[:, None] * alpha[None, :]
                b_new[np.arange(len(rows)), j_star] = t_val
                beta[rows] = b_new
                used = set(pat)
                first_unused = next(idx for idx in range(d) if idx not in used)
                for loc_i, r_id in enumerate(rows):
                    js = int(j_star[loc_i])
                    if js not in used:
                        if js != first_unused:
                            beta[r_id, js], beta[r_id, first_unused] = beta[r_id, first_unused], beta[r_id, js]
                            perm[r_id, js], perm[r_id, first_unused] = perm[r_id, first_unused], perm[r_id, js]
                        canon_slot = first_unused
                    else:
                        canon_slot = js
                    nxt_groups.setdefault(pat + (canon_slot,), []).append(int(r_id))
            groups = {key: np.array(val, dtype=np.int32) for key, val in nxt_groups.items()}

        code_dir = np.empty((n_blk, d), dtype=np.float64)
        for pat, rows in groups.items():
            _, p_canon = _get_alpha_center(pat)
            code_dir[rows[:, None], perm[rows]] = p_canon[None, :]

        signed_dir = signs * code_dir
        gain = np.sum(res * signed_dir, axis=1, keepdims=True) / np.maximum(
            np.sum(signed_dir * signed_dir, axis=1, keepdims=True), 1e-30
        )
        cand_poly = signed_dir * _quantize_fp8_tensor(gain)

        if allow_axis_vertex:
            imax = np.argmax(abs_r, axis=1)
            v_vals = res[np.arange(n_blk), imax]
            v_q = _quantize_fp8_tensor(v_vals)
            cand_vtx = np.zeros_like(res)
            cand_vtx[np.arange(n_blk), imax] = v_q
            err_poly = np.sum((res - cand_poly) ** 2, axis=1, keepdims=True)
            err_vtx = np.sum((res - cand_vtx) ** 2, axis=1, keepdims=True)
            step_q = np.where(err_vtx < err_poly, cand_vtx, cand_poly)
        else:
            step_q = cand_poly

        acc += step_q
        res = blocks - acc

    return acc.reshape(m, k)


def compute_quantizer_bpw(
    kind: str,
    n_rows: int,
    n_cols: int,
    block_dim: int = 64,
    stages: int = 3,
    depth: int = 4,
    allow_axis_vertex: bool = False,
    uses_d_star: bool = False,
) -> dict[str, float]:
    """Compute exact bits-per-weight including payload, scales, indices, and d_star column factors."""
    m = require_strict_int(n_rows, "n_rows")
    k = require_strict_int(n_cols, "n_cols")
    d = require_strict_int(block_dim, "block_dim")
    s_cnt = require_strict_int(stages, "stages")
    l_cnt = require_strict_int(depth, "depth")
    require_bench(type(uses_d_star) is bool, "STRICT_BOOL_REQUIRED", "uses_d_star must be bool")
    require_bench(m >= 16 and k >= 64 and k % 64 == 0, "INVALID_SHAPE", "require m>=16, k>=64, k%64==0")
    total_w = float(m * k)

    if kind in ("nvfp4_g16", "bw16_g16"):
        payload_bpw = 4.0
        micro_scale_bpw = 8.0 / 16.0
        index_bpw = 0.0
        global_scale_bpw = 32.0 / float(k)  # 1 FP32 scale per row
    elif kind == "silver_rvq":
        require_bench(d in (16, 64), "INVALID_BLOCK_DIM", "block_dim must be 16 or 64")
        require_bench(1 <= s_cnt <= 4 and 0 <= l_cnt <= 4, "INVALID_RVQ_CFG", "bad stages/depth")
        idx_bits_per_level = int(round(math.log2(d)))
        sel_bits = 1 if allow_axis_vertex else 0
        payload_bpw = float(s_cnt * d) / float(d)
        micro_scale_bpw = float(s_cnt * 8) / float(d)
        index_bpw = float(s_cnt * (l_cnt * idx_bits_per_level + sel_bits)) / float(d)
        global_scale_bpw = float(s_cnt * 32 * (2 if allow_axis_vertex else 1)) / total_w
    elif kind == "ternary_g64":
        payload_bpw = math.log2(3.0)
        micro_scale_bpw = 8.0 / 64.0
        index_bpw = 0.0
        global_scale_bpw = 32.0 / total_w
    else:
        raise SilverBenchError("UNKNOWN_QUANTIZER_KIND", f"Unknown kind={kind!r}")

    # Standalone single-matrix accounting: storing n_cols FP32 column factors d_star adds 32 / n_rows bpw.
    column_scale_bpw = (32.0 / float(m)) if uses_d_star else 0.0
    total_bpw = payload_bpw + micro_scale_bpw + index_bpw + global_scale_bpw + column_scale_bpw
    return {
        "payload_bpw": round(payload_bpw, 6),
        "micro_scale_bpw": round(micro_scale_bpw, 6),
        "index_bpw": round(index_bpw, 6),
        "global_scale_bpw": round(global_scale_bpw, 6),
        "column_scale_bpw": round(column_scale_bpw, 6),
        "total_bpw": round(total_bpw, 6),
    }


def rate_adjusted_sqnr_db(raw_sqnr_db: float, bpw: float, ref_bpw: float) -> float:
    """Rate-normalized SQNR proxy assuming a 20*log10(2) dB/bit linear rate-distortion slope."""
    raw_f = require_finite_float(raw_sqnr_db, "raw_sqnr_db")
    bpw_f = require_finite_float(bpw, "bpw")
    ref_f = require_finite_float(ref_bpw, "ref_bpw")
    require_bench(bpw_f > 0.0 and ref_f > 0.0, "INVALID_BPW", "bpw and ref_bpw must be > 0")
    return raw_f - RATE_SLOPE_DB_PER_BIT * (bpw_f - ref_f)


def build_calibrated_regime(
    regime: str,
    seed: int = 20261203,
    n_rows: int = 128,
    n_cols: int = 512,
    t_tokens: int = 256,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Generate synthetic (W, X_cal, X_eval) calibrated to 14B/26B/31B linear-projection stats."""
    require_bench(regime in REGIME_NAMES, "INVALID_REGIME", f"Unknown regime={regime!r}")
    s_i = require_strict_int(seed, "seed")
    m_i = require_strict_int(n_rows, "n_rows")
    k_i = require_strict_int(n_cols, "n_cols")
    t_i = require_strict_int(t_tokens, "t_tokens")
    require_bench(m_i >= 16 and k_i >= 64 and k_i % 64 == 0 and t_i >= 32, "INVALID_SHAPE", "Invalid dims")

    rng = np.random.default_rng(s_i)
    if regime == "bulk_gaussian":
        # Calibrated to Qwen3-14B L2_o_proj & Gemma-4-31B L57_gate_proj (sigma_cv ~ 1.1-1.8, w_rms_cv ~ 0.05-0.06)
        sig = np.exp(rng.normal(0.0, 0.75, size=k_i))
        w_scale = np.exp(rng.normal(0.0, 0.06, size=k_i))
        w = rng.standard_normal((m_i, k_i)) * w_scale[None, :]
    elif regime == "dual_outlier":
        # Calibrated to Gemma-4-26B-A4B L27_gate_proj & Gemma-4-31B L30_down_proj (sigma_cv ~ 20-35, neg corr)
        sig = np.exp(rng.normal(0.0, 1.10, size=k_i))
        sig[7] *= 650.0
        sig[min(211, k_i - 5)] *= 520.0
        ls = np.log(sig)
        ls_n = (ls - float(np.mean(ls))) / float(np.std(ls))
        lw = -0.55 * ls_n + math.sqrt(1.0 - 0.55 ** 2) * rng.standard_normal(k_i)
        w_scale = np.exp(0.14 * lw)
        w = (rng.standard_t(df=5.0, size=(m_i, k_i)) / math.sqrt(5.0 / 3.0)) * w_scale[None, :]
    else:
        # Calibrated to Qwen3-14B L2_gate_proj (sigma_cv ~ 24.3, w_rms_cv ~ 0.18, kappa ~ 8.19e6, corr ~ +0.917)
        sig = np.exp(rng.normal(0.0, 0.90, size=k_i))
        sig[17] = 3.16 * float(np.sum(sig))
        sig[k_i - 25] = sig[17] / 8.19e6
        ls = np.log(sig)
        ls_n = (ls - float(np.mean(ls))) / float(np.std(ls))
        lw = 0.917 * ls_n + math.sqrt(1.0 - 0.917 ** 2) * rng.standard_normal(k_i)
        w_scale = np.exp(0.175 * lw)
        w = rng.standard_normal((m_i, k_i)) * w_scale[None, :]

    x_cal = rng.standard_normal((t_i, k_i)) * np.sqrt(sig)[None, :]
    x_eval = rng.standard_normal((t_i, k_i)) * np.sqrt(sig)[None, :]
    return w, x_cal, x_eval


def classify_silver_rvq_verdict(regime_reports: dict[str, dict[str, Any]]) -> str:
    """Rule-bound honest verdict: PROMOTE, PARTIAL, or FALSIFIED (zero cheerleading)."""
    require_bench(len(regime_reports) == len(REGIME_NAMES), "INCOMPLETE_REGIMES", "All 3 regimes required")
    wins_vs_u64_nvfp4 = 0
    wins_vs_bw16 = 0
    low_rate_wins = 0
    for rname in REGIME_NAMES:
        rep = regime_reports[rname]
        best_sil = max(
            rep["arms_4p5_bpw"]["d_star_u64_silver_incenter_rvq_s3l4"]["net_sqnr_db"],
            rep["arms_4p5_bpw"]["d_star_id_silver_incenter_rvq_s3l4"]["net_sqnr_db"],
            rep["arms_4p5_bpw"]["d_star_id_silver_vtxinc_rvq_s3l4"]["net_sqnr_db"],
            rep["arms_4p5_bpw"]["d_star_u64_silver_incenter_d16x4_s2l2"]["net_sqnr_db"],
        )
        u64_nv = rep["arms_4p5_bpw"]["d_star_u64_nvfp4_g16"]["net_sqnr_db"]
        bw16 = rep["arms_4p5_bpw"]["d_star_u64_bw16_g16"]["net_sqnr_db"]
        if best_sil >= u64_nv:
            wins_vs_u64_nvfp4 += 1
        if best_sil >= bw16:
            wins_vs_bw16 += 1
        if (
            rep["arms_low_bpw"]["d_star_u64_silver_incenter_s1l3"]["net_sqnr_db"]
            >= rep["arms_low_bpw"]["d_star_u64_sign1bit_s1l0"]["net_sqnr_db"]
        ):
            low_rate_wins += 1

    if wins_vs_u64_nvfp4 == len(REGIME_NAMES) and wins_vs_bw16 == len(REGIME_NAMES):
        return "PROMOTE"
    if wins_vs_u64_nvfp4 > 0 or wins_vs_bw16 > 0 or low_rate_wins > 0:
        return "PARTIAL"
    return "FALSIFIED"


def evaluate_regime(
    regime: str,
    seed: int = 20261203,
    n_rows: int = 128,
    n_cols: int = 512,
    t_tokens: int = 256,
) -> dict[str, Any]:
    """Run all matched-bpw arms + wrong-inverse negative control on one calibrated regime."""
    u64 = build_u64()
    w, x_cal, x_eval = build_calibrated_regime(regime, seed=seed, n_rows=n_rows, n_cols=n_cols, t_tokens=t_tokens)

    x_sq = np.mean(x_cal ** 2, axis=0)
    sigma = x_sq + 1e-4 * float(np.mean(x_sq))
    w_sq = np.mean(w ** 2, axis=0)
    w_rms = np.sqrt(w_sq + 1e-4 * float(np.mean(w_sq)))
    d_star = _geomean_norm((sigma ** 0.25) * (w_rms ** -0.5))

    y_eval = x_eval @ w.T
    y_pow = float(np.sum(y_eval ** 2))
    ws = w * d_star
    ws_u64 = _rot_64(ws, u64)

    def _score(w_eff: np.ndarray, bpw_info: dict[str, float], ref_bpw: float) -> dict[str, Any]:
        err = float(np.sum((x_eval @ (w_eff - w).T) ** 2))
        rel_l2 = math.sqrt(err / max(y_pow, 1e-30))
        raw_sqnr = 10.0 * math.log10(y_pow / max(err, 1e-30))
        net_sqnr = rate_adjusted_sqnr_db(raw_sqnr, bpw_info["total_bpw"], ref_bpw)
        return {
            "bpw": bpw_info["total_bpw"],
            "bpw_breakdown": bpw_info,
            "rel_out_l2": round(rel_l2, 6),
            "raw_sqnr_db": round(raw_sqnr, 4),
            "net_sqnr_db": round(net_sqnr, 4),
        }

    ref_hi = 4.50
    bpw_nv = compute_quantizer_bpw("nvfp4_g16", n_rows, n_cols, uses_d_star=False)
    bpw_nv_ds = compute_quantizer_bpw("nvfp4_g16", n_rows, n_cols, uses_d_star=True)
    bpw_bw_ds = compute_quantizer_bpw("bw16_g16", n_rows, n_cols, uses_d_star=True)
    bpw_s3l4_ds = compute_quantizer_bpw(
        "silver_rvq", n_rows, n_cols, block_dim=64, stages=3, depth=4, uses_d_star=True
    )
    bpw_vtx_ds = compute_quantizer_bpw(
        "silver_rvq", n_rows, n_cols, block_dim=64, stages=3, depth=4, allow_axis_vertex=True, uses_d_star=True
    )
    bpw_d16_ds = compute_quantizer_bpw(
        "silver_rvq", n_rows, n_cols, block_dim=16, stages=2, depth=2, uses_d_star=True
    )

    arms_4p5: dict[str, Any] = {
        "id_nvfp4_g16": _score(quantize_nvfp4_g16(w), bpw_nv, ref_hi),
        "u64_nvfp4_g16": _score(_unrot_64(quantize_nvfp4_g16(_rot_64(w, u64)), u64), bpw_nv, ref_hi),
        "d_star_id_nvfp4_g16": _score(quantize_nvfp4_g16(ws) / d_star, bpw_nv_ds, ref_hi),
        "d_star_u64_nvfp4_g16": _score(_unrot_64(quantize_nvfp4_g16(ws_u64), u64) / d_star, bpw_nv_ds, ref_hi),
        "d_star_id_bw16_g16": _score(quantize_bw16_g16(ws) / d_star, bpw_bw_ds, ref_hi),
        "d_star_u64_bw16_g16": _score(_unrot_64(quantize_bw16_g16(ws_u64), u64) / d_star, bpw_bw_ds, ref_hi),
        "d_star_id_silver_incenter_rvq_s3l4": _score(
            quantize_silver_polytope_rvq(ws, 64, 3, 4, "incenter") / d_star, bpw_s3l4_ds, ref_hi
        ),
        "d_star_u64_silver_incenter_rvq_s3l4": _score(
            _unrot_64(quantize_silver_polytope_rvq(ws_u64, 64, 3, 4, "incenter"), u64) / d_star, bpw_s3l4_ds, ref_hi
        ),
        "d_star_u64_silver_centroid_rvq_s3l4": _score(
            _unrot_64(quantize_silver_polytope_rvq(ws_u64, 64, 3, 4, "centroid"), u64) / d_star, bpw_s3l4_ds, ref_hi
        ),
        "d_star_id_silver_vtxinc_rvq_s3l4": _score(
            quantize_silver_polytope_rvq(ws, 64, 3, 4, "incenter", allow_axis_vertex=True) / d_star,
            bpw_vtx_ds,
            ref_hi,
        ),
        "d_star_u64_silver_incenter_d16x4_s2l2": _score(
            _unrot_64(quantize_silver_polytope_rvq(ws_u64, 16, 2, 2, "incenter"), u64) / d_star,
            bpw_d16_ds,
            ref_hi,
        ),
        "ctrl_d_star_u64_wrong_inv": _score(
            _unrot_64(quantize_nvfp4_g16(ws_u64), u64, wrong_inv=True) / d_star, bpw_nv_ds, ref_hi
        ),
    }

    ref_lo = 1.40625
    bpw_s1l0 = compute_quantizer_bpw(
        "silver_rvq", n_rows, n_cols, block_dim=64, stages=1, depth=0, uses_d_star=True
    )
    bpw_s1l3 = compute_quantizer_bpw(
        "silver_rvq", n_rows, n_cols, block_dim=64, stages=1, depth=3, uses_d_star=True
    )
    bpw_tern = compute_quantizer_bpw("ternary_g64", n_rows, n_cols, uses_d_star=True)

    arms_low: dict[str, Any] = {
        "d_star_u64_sign1bit_s1l0": _score(
            _unrot_64(quantize_silver_polytope_rvq(ws_u64, 64, 1, 0, "incenter"), u64) / d_star, bpw_s1l0, ref_lo
        ),
        "d_star_u64_silver_incenter_s1l3": _score(
            _unrot_64(quantize_silver_polytope_rvq(ws_u64, 64, 1, 3, "incenter"), u64) / d_star, bpw_s1l3, ref_lo
        ),
        "d_star_u64_silver_centroid_s1l3": _score(
            _unrot_64(quantize_silver_polytope_rvq(ws_u64, 64, 1, 3, "centroid"), u64) / d_star, bpw_s1l3, ref_lo
        ),
        "d_star_u64_ternary_g64": _score(
            _unrot_64(quantize_ternary_g64(ws_u64), u64) / d_star, bpw_tern, ref_lo
        ),
    }

    corr = float(np.corrcoef(np.log(sigma), np.log(w_sq + 1e-4 * float(np.mean(w_sq))))[0, 1])
    return {
        "regime": regime,
        "stats": {
            "shape": [n_rows, n_cols],
            "sigma_cv": round(float(np.std(sigma) / np.mean(sigma)), 4),
            "w_rms_cv": round(float(np.std(w_rms) / np.mean(w_rms)), 4),
            "kappa_sigma": round(float(np.max(sigma) / np.min(sigma)), 2),
            "corr_log_sigma_log_wsq": round(corr, 4),
        },
        "ref_bpw_primary": ref_hi,
        "ref_bpw_low": ref_lo,
        "arms_4p5_bpw": arms_4p5,
        "arms_low_bpw": arms_low,
    }


def run_silver_rvq_benchmark(
    seed: int = 20261203,
    n_rows: int = 128,
    n_cols: int = 512,
    t_tokens: int = 256,
) -> dict[str, Any]:
    """Run full 3-regime matched-bpw benchmark and emit rule-bound verdict."""
    s_i = require_strict_int(seed, "seed")
    regimes: dict[str, dict[str, Any]] = {}
    for idx, rname in enumerate(REGIME_NAMES):
        regimes[rname] = evaluate_regime(
            rname, seed=s_i + idx * 101, n_rows=n_rows, n_cols=n_cols, t_tokens=t_tokens
        )
    verdict = classify_silver_rvq_verdict(regimes)

    summary_deltas: dict[str, dict[str, float]] = {}
    for rname in REGIME_NAMES:
        a45 = regimes[rname]["arms_4p5_bpw"]
        alo = regimes[rname]["arms_low_bpw"]
        sil = a45["d_star_u64_silver_incenter_rvq_s3l4"]["net_sqnr_db"]
        cen = a45["d_star_u64_silver_centroid_rvq_s3l4"]["net_sqnr_db"]
        u64_nv = a45["d_star_u64_nvfp4_g16"]["net_sqnr_db"]
        bw16 = a45["d_star_u64_bw16_g16"]["net_sqnr_db"]
        id_nv = a45["d_star_id_nvfp4_g16"]["net_sqnr_db"]
        summary_deltas[rname] = {
            "silver_inc_minus_bw16_net_db": round(sil - bw16, 4),
            "silver_inc_minus_u64_nvfp4_net_db": round(sil - u64_nv, 4),
            "silver_inc_minus_dstar_id_net_db": round(sil - id_nv, 4),
            "silver_inc_minus_centroid_net_db": round(sil - cen, 4),
            "low_silver_inc_minus_sign1bit_net_db": round(
                alo["d_star_u64_silver_incenter_s1l3"]["net_sqnr_db"]
                - alo["d_star_u64_sign1bit_s1l0"]["net_sqnr_db"],
                4,
            ),
            "low_silver_inc_minus_ternary_net_db": round(
                alo["d_star_u64_silver_incenter_s1l3"]["net_sqnr_db"]
                - alo["d_star_u64_ternary_g64"]["net_sqnr_db"],
                4,
            ),
        }

    return {
        "schema_version": "silver_polytope.rvq_bench.v1",
        "seed": s_i,
        "accounting_notes": {
            "d_star_column_factors": "32 bits per column (32 / n_rows bpw) charged to every D* arm",
            "net_sqnr_proxy": "rate-normalized SQNR proxy using linear 20*log10(2) dB/bit slope",
        },
        "verdict": verdict,
        "summary_deltas_db": summary_deltas,
        "regimes": regimes,
    }


if __name__ == "__main__":
    print(json.dumps(run_silver_rvq_benchmark(), indent=2, sort_keys=True))

#!/usr/bin/env python3
"""IEEE-754 binary64 Wilkinson-tube diagnostic against exact Q(sqrt(d)) oracles.

This module intentionally isolates all IEEE-754 binary64 evaluation away from the
exact zero-float verifier (`qsqrt_packing_audit.py`). It demonstrates two
complementary failure modes of floating-point geometry on optimal quadratic-field
packings (s(5), s(10), n=17 Gobel cavity, s(18) 6-tilt, and s(18) 8-tilt):

  1. Zero-tolerance binary64 SAT evaluation suffers silent false rejections
     (negative rounding gaps of -2.22e-16 to -4.44e-16 on exact zero-gap contacts).
  2. Positive-tolerance binary64 SAT evaluation (e.g., tol = 1e-12) suffers silent
     false acceptances of genuinely overlapping packings contracted by 5e-13.

Zero bare `assert` statements; runs identically across `-I -B`, `-I -O -B`, and
`-I -B -W error`.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import sys
from typing import Dict, List, Sequence, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import qsqrt_packing_audit as exact_audit  # noqa: E402


def _to_f64(q: exact_audit.QSqrt) -> float:
    return float(q.a) + float(q.b) * math.sqrt(q.d)


def evaluate_packing_binary64(
    side: exact_audit.QSqrt,
    tiles: Sequence[exact_audit.TileSpec],
    tol: float = 0.0,
) -> Dict[str, object]:
    """Naive IEEE-754 binary64 evaluation of wall containment and pairwise SAT."""
    side_f = _to_f64(side)
    f_tiles: List[Tuple[Tuple[float, float], Tuple[float, float]]] = [
        ((_to_f64(c[0]), _to_f64(c[1])), (_to_f64(u[0]), _to_f64(u[1])))
        for c, u in tiles
    ]

    wall_fails = 0
    worst_wall_gap = float("inf")
    for (cx, cy), (ux, uy) in f_tiles:
        vx, vy = -uy, ux
        rx = 0.5 * (abs(ux) + abs(vx))
        ry = 0.5 * (abs(uy) + abs(vy))
        for gap in (cx - rx, side_f - cx - rx, cy - ry, side_f - cy - ry):
            if gap < worst_wall_gap:
                worst_wall_gap = gap
            if gap < -tol:
                wall_fails += 1

    pair_fails = 0
    worst_pair_gap = float("inf")
    n = len(f_tiles)
    for i in range(n):
        (xi, yi), (uix, uiy) = f_tiles[i]
        vix, viy = -uiy, uix
        for j in range(i + 1, n):
            (xj, yj), (ujx, ujy) = f_tiles[j]
            vjx, vjy = -ujy, ujx
            dx, dy = xj - xi, yj - yi
            best_gap = -float("inf")
            for ax, ay in ((uix, uiy), (vix, viy), (ujx, ujy), (vjx, vjy)):
                proj = abs(dx * ax + dy * ay)
                ri = 0.5 * (abs(uix * ax + uiy * ay) + abs(vix * ax + viy * ay))
                rj = 0.5 * (abs(ujx * ax + ujy * ay) + abs(vjx * ax + vjy * ay))
                gap = proj - (ri + rj)
                if gap > best_gap:
                    best_gap = gap
            if best_gap < worst_pair_gap:
                worst_pair_gap = best_gap
            if best_gap < -tol:
                pair_fails += 1

    return {
        "valid_f64": (wall_fails == 0) and (pair_fails == 0),
        "wall_fails_f64": wall_fails,
        "pair_fails_f64": pair_fails,
        "worst_wall_gap": worst_wall_gap,
        "worst_pair_gap": worst_pair_gap,
    }


def run_wilkinson_probe() -> Dict[str, object]:
    """Compare exact Q(sqrt(d)) verdict against zero-tol and 1e-12-tol binary64."""
    cases = [
        ("s5", *exact_audit.build_gobel_cavity_packing(2)),
        ("s10", *exact_audit.build_gobel_cavity_packing(3)),
        ("gobel17", *exact_audit.build_gobel_cavity_packing(4)),
        ("s18_6tilt", *exact_audit.build_s18_six_tilt_packing()),
        ("s18_8tilt", *exact_audit.build_s18_eight_tilt_packing()),
    ]
    exact_false_rejections: Dict[str, Dict[str, object]] = {}
    for name, side, tiles in cases:
        ex = exact_audit.verify_packing_exact(side, tiles)
        f0 = evaluate_packing_binary64(side, tiles, tol=0.0)
        exact_audit.require(bool(ex["valid"]), f"Exact packing {name} must pass")
        exact_audit.require(
            not bool(f0["valid_f64"]) and int(f0["pair_fails_f64"]) > 0,
            f"Expected silent binary64 false rejection on exact {name}",
        )
        exact_false_rejections[name] = {
            "exact_valid": bool(ex["valid"]),
            "exact_tight_pairs": int(ex["tight_pairs"]),
            "f64_zero_tol_valid": bool(f0["valid_f64"]),
            "f64_zero_tol_pair_fails": int(f0["pair_fails_f64"]),
            "f64_worst_pair_gap": float(f0["worst_pair_gap"]),
        }

    # Complementary defect: shrinking valid s(18) by 5e-13 causes genuine overlap in Q(sqrt(7)),
    # yet binary64 with a standard positive tolerance tol = 1e-12 falsely accepts it!
    s18_side, s18_tiles = exact_audit.build_s18_six_tilt_packing()
    shrunk_side, shrunk_tiles = exact_audit.scale_packing_uniform(
        s18_side, s18_tiles, Fraction(5, 10 ** 13)
    )
    shrunk_exact = exact_audit.verify_packing_exact(shrunk_side, shrunk_tiles)
    shrunk_f64_tol = evaluate_packing_binary64(shrunk_side, shrunk_tiles, tol=1e-12)
    exact_audit.require(
        not bool(shrunk_exact["valid"]) and int(shrunk_exact["pair_fails"]) > 0,
        "5e-13 contracted s(18) must fail exact Q(sqrt(7)) oracle",
    )
    exact_audit.require(
        bool(shrunk_f64_tol["valid_f64"]),
        "5e-13 contracted s(18) should be falsely accepted by 1e-12 binary64 tolerance",
    )

    return {
        "false_rejections_at_zero_tol": exact_false_rejections,
        "false_acceptance_at_1e12_tol": {
            "delta": "5e-13",
            "exact_valid": bool(shrunk_exact["valid"]),
            "exact_wall_fails": int(shrunk_exact["wall_fails"]),
            "exact_pair_fails": int(shrunk_exact["pair_fails"]),
            "f64_tol_1e12_valid": bool(shrunk_f64_tol["valid_f64"]),
        },
    }


def main() -> int:
    report = run_wilkinson_probe()
    sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

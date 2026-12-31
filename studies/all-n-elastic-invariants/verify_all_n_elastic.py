#!/usr/bin/env python3
"""
Exact Q(sqrt 2) closed-form generator for the n-dimensional bridged cross-polytope
multi-stiffness elasticity, geometric t-invariance, Cauchy anomaly, and shear dichotomy theorem.

Zero IEEE-754 floats, zero bare asserts, Python 3 stdlib only (`fractions.Fraction`).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def qsqrt2_mul(a1: Fraction, b1: Fraction, a2: Fraction, b2: Fraction) -> tuple[Fraction, Fraction]:
    return (a1 * a2 + 2 * b1 * b2, a1 * b2 + b1 * a2)


def qsqrt2_dict(a: Fraction, b: Fraction) -> dict[str, str]:
    return {"a": frac_str(a), "b": frac_str(b)}


def closed_form_record(n: int, t_label: str, t_a: Fraction, t_b: Fraction, k1: Fraction, k2: Fraction) -> dict:
    require(n >= 2 and k1 > 0 and k2 > 0, "Invalid (n, k1, k2)")
    t_sq_a, t_sq_b = qsqrt2_mul(t_a, t_b, t_a, t_b)
    om_a, om_b = Fraction(1) - t_a, -t_b
    om_sq_a, om_sq_b = qsqrt2_mul(om_a, om_b, om_a, om_b)

    inv_vol = Fraction(1, 2**n)
    two_inv_vol = Fraction(2, 2**n)
    four_inv_vol = Fraction(4, 2**n)

    c11_aff_a = inv_vol * (2 * (n - 1) * k1 * t_sq_a + 4 * k2 * om_sq_a)
    c11_aff_b = inv_vol * (2 * (n - 1) * k1 * t_sq_b + 4 * k2 * om_sq_b)
    c12_aff_a = two_inv_vol * k1 * t_sq_a
    c12_aff_b = two_inv_vol * k1 * t_sq_b

    alpha = (n - 2) * k1 + 2 * k2
    beta = (n - 1) * k1 + k2
    c12_rel = four_inv_vol * k1 * (k2 * k2) / (alpha * beta)
    anisotropy_ratio = Fraction(n - 1) * (Fraction(1) + Fraction((n - 2) * k1, k2))
    c11_rel = c12_rel * anisotropy_ratio
    c_prime = (c11_rel - c12_rel) / 2
    nu_100 = k2 / ((2 * n - 3) * k2 + (n - 1) * (n - 2) * k1)

    q0_zero_modes = 3 if n == 2 else (n * (n + 1)) // 2
    q0_self_stresses = 1 if n == 2 else (n * (n - 1)) // 2

    return {
        "n": n,
        "t_label": t_label,
        "t": qsqrt2_dict(t_a, t_b),
        "k_intra": frac_str(k1),
        "k_cross": frac_str(k2),
        "q0_zero_modes": q0_zero_modes,
        "q0_self_stresses": q0_self_stresses,
        "C11_affine": qsqrt2_dict(c11_aff_a, c11_aff_b),
        "C12_affine": qsqrt2_dict(c12_aff_a, c12_aff_b),
        "C44_affine": qsqrt2_dict(c12_aff_a, c12_aff_b),
        "affine_cauchy_holds": True,
        "C11_relaxed": frac_str(c11_rel),
        "C12_relaxed": frac_str(c12_rel),
        "C44_relaxed": "0",
        "C_prime_tetragonal_shear": frac_str(c_prime),
        "C11_over_C12": frac_str(anisotropy_ratio),
        "nu_100": frac_str(nu_100),
        "all_shear_moduli_zero": (n == 2),
        "relaxed_cauchy_violated": True,
    }


def build_certificate() -> dict:
    t_specs = [
        ("incentre_2_minus_sqrt2", Fraction(2), Fraction(-1)),
        ("borcea_streinu_sqrt2_minus_1", Fraction(-1), Fraction(1)),
        ("rational_1_4", Fraction(1, 4), Fraction(0)),
        ("rational_3_7", Fraction(3, 7), Fraction(0)),
    ]
    k_specs = [
        (Fraction(1), Fraction(1)),
        (Fraction(3), Fraction(1)),
        (Fraction(1), Fraction(4)),
        (Fraction(7), Fraction(2)),
    ]
    records = []
    for n in range(2, 9):
        for t_label, ta, tb in t_specs:
            for k1, k2 in k_specs:
                records.append(closed_form_record(n, t_label, ta, tb, k1, k2))
    return {
        "schema_version": "incentre-all-n-elastic-invariants-v1",
        "dimensions_covered": list(range(2, 9)),
        "configurations_count": len(records),
        "master_laws": {
            "C11_over_C12": "(n - 1) * (1 + (n - 2) * k_intra / k_cross)",
            "nu_100": "k_cross / ((2*n - 3)*k_cross + (n - 1)*(n - 2)*k_intra)",
            "C44_relaxed": "0",
            "C_prime_relaxed": "2^(1 - n) * (n - 2) * k_intra * k_cross / ((n - 2)*k_intra + 2*k_cross)",
            "affine_cauchy": "C12_aff = C44_aff = 2^(1 - n) * k_intra * t^2",
            "full_shear_vanishing_iff": "n == 2",
        },
        "records": records,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Emit exact Q(sqrt 2) all-n elastic invariant certificate.")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON output path.")
    args = parser.parse_args(argv)
    cert = build_certificate()
    payload = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(payload, encoding="utf-8")
    else:
        sys.stdout.write(payload)
    return 0


if __name__ == "__main__":
    sys.exit(main())

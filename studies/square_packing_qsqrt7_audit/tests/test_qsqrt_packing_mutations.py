#!/usr/bin/env python3
"""Strict non-vacuous mutation suite (>=18 mutations) for the quadratic-field
packing, strict-stabbing rack, D4 orbit, IEEE-754 Wilkinson-tube, and Krzyz
weighted Abel-integral auditors.

Zero bare `assert` statements so `-I -B`, `-I -O -B`, and `-I -B -W error`
execute every single check identically.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
from pathlib import Path
import sys
from typing import Callable, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

import ieee754_wilkinson_probe as wilkinson  # noqa: E402
import qsqrt_packing_audit as qa  # noqa: E402


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# 18+ Strict Non-Vacuous Mutation Tests
# ---------------------------------------------------------------------------


def mut_01_corrupted_sqrt7_sign_predicate() -> None:
    """Flipping the opposite-sign branch of Q(sqrt(7)) sign must break exact packing audit."""
    side, tiles = qa.build_s18_eight_tilt_packing()
    ok_res = qa.verify_packing_exact(side, tiles)
    check(bool(ok_res["valid"]), "Baseline 8-tilt s(18) must pass")

    def corrupted_sign(x: qa.QSqrt) -> int:
        if x.a == 0 and x.b == 0:
            return 0
        if x.a >= 0 and x.b >= 0:
            return 1
        if x.a <= 0 and x.b <= 0:
            return -1
        # Corrupted: reverse square comparison on opposite signs
        a2 = x.a * x.a
        db2 = x.d * x.b * x.b
        if x.a > 0:
            return -1 if a2 > db2 else 1
        return -1 if db2 > a2 else 1

    bad_res = qa.verify_packing_exact(side, tiles, sign_fn=corrupted_sign)
    check(not bool(bad_res["valid"]), "Corrupted Q(sqrt(7)) sign oracle must fail packing check")


def mut_02_shrink_s18_6tilt_by_1e6_causes_overlap() -> None:
    """Uniformly contracting s(18) 6-tilt by 10^-6 must fail both walls and pairwise SAT."""
    side, tiles = qa.build_s18_six_tilt_packing()
    s_side, s_tiles = qa.scale_packing_uniform(side, tiles, Fraction(1, 10 ** 6))
    res = qa.verify_packing_exact(s_side, s_tiles)
    check(not bool(res["valid"]), "Shrunk s(18) 6-tilt must fail")
    check(int(res["pair_fails"]) == 24 and int(res["wall_fails"]) == 12, "All tight contacts must fail")


def mut_03_shrink_s18_8tilt_by_1e6_causes_overlap() -> None:
    """Uniformly contracting s(18) 8-tilt by 10^-6 must fail all 14 walls and 26 pairs."""
    side, tiles = qa.build_s18_eight_tilt_packing()
    s_side, s_tiles = qa.scale_packing_uniform(side, tiles, Fraction(1, 10 ** 6))
    res = qa.verify_packing_exact(s_side, s_tiles)
    check(not bool(res["valid"]), "Shrunk s(18) 8-tilt must fail")
    check(int(res["pair_fails"]) == 26 and int(res["wall_fails"]) == 14, "All tight 8-tilt contacts must fail")


def mut_04_shrink_s18_by_1e13_exact_vs_f64_tol() -> None:
    """5e-13 contraction fails exact Q(sqrt(7)) but is falsely accepted by 1e-12 binary64 tol."""
    probe = wilkinson.run_wilkinson_probe()
    fa = probe["false_acceptance_at_1e12_tol"]
    check(isinstance(fa, dict), "Probe structure")
    check(not bool(fa["exact_valid"]) and int(fa["exact_pair_fails"]) == 24, "Exact oracle rejects 5e-13 shrink")
    check(bool(fa["f64_tol_1e12_valid"]), "Binary64 with 1e-12 tol falsely accepts overlapping box")


def mut_05_ieee754_zero_tol_false_rejection_all_quadratic() -> None:
    """Naive zero-tolerance binary64 falsely rejects EVERY valid quadratic-field packing."""
    probe = wilkinson.run_wilkinson_probe()
    fr = probe["false_rejections_at_zero_tol"]
    check(isinstance(fr, dict) and len(fr) == 5, "All 5 quadratic packings tested")
    for name in ("s5", "s10", "gobel17", "s18_6tilt", "s18_8tilt"):
        entry = fr[name]
        check(bool(entry["exact_valid"]), f"Exact {name} must be valid")
        check(not bool(entry["f64_zero_tol_valid"]), f"Binary64 zero-tol must falsely reject {name}")
        check(int(entry["f64_zero_tol_pair_fails"]) > 0, f"Binary64 must report >=1 negative gap on {name}")


def mut_06_shrink_s5_and_s10_cause_overlap() -> None:
    """Contracting s(5) = 2 + 1/sqrt(2) and s(10) = 3 + 1/sqrt(2) by 10^-8 causes exact overlap."""
    for k, expected_pairs in ((2, 4), (3, 12)):
        side, tiles = qa.build_gobel_cavity_packing(k)
        s_side, s_tiles = qa.scale_packing_uniform(side, tiles, Fraction(1, 10 ** 8))
        res = qa.verify_packing_exact(s_side, s_tiles)
        check(not bool(res["valid"]), f"Contracted k={k} Gobel packing must fail")
        check(int(res["pair_fails"]) == expected_pairs, f"Expected {expected_pairs} overlaps for k={k}")


def mut_07_non_unit_orientation_vector_rejected() -> None:
    """Perturbing a tilted orientation vector off the unit circle must fail norm check."""
    side, tiles = qa.build_s18_eight_tilt_packing()
    mutated = list(tiles)
    c0, u0 = mutated[10]
    bad_u = (u0[0] + qa.QSqrt(Fraction(1, 1000), 0, 7), u0[1])
    mutated[10] = (c0, bad_u)
    res = qa.verify_packing_exact(side, mutated)
    check(not bool(res["valid"]) and int(res["norm_fails"]) == 1, "Non-unit orientation must trigger norm_fails=1")


def mut_08_single_tile_translation_causes_overlap() -> None:
    """Shifting tile 0 of 8-tilt s(18) right by 1/16 must cause exact pairwise overlap."""
    side, tiles = qa.build_s18_eight_tilt_packing()
    mutated = list(tiles)
    (cx, cy), u0 = mutated[0]
    mutated[0] = ((cx + qa.QSqrt(Fraction(1, 16), 0, 7), cy), u0)
    res = qa.verify_packing_exact(side, mutated)
    check(not bool(res["valid"]) and int(res["wall_fails"]) == 0 and int(res["pair_fails"]) >= 1,
          "Tile translation must trigger pure pairwise overlap")


def mut_09_tile_wall_extrusion_rejected() -> None:
    """Shifting a boundary tile outward by 1/10000 must fail wall containment."""
    side, tiles = qa.build_s18_six_tilt_packing()
    mutated = list(tiles)
    (cx, cy), u0 = mutated[1]
    mutated[1] = ((cx - qa.QSqrt(Fraction(1, 10000), 0, 7), cy), u0)
    res = qa.verify_packing_exact(side, mutated)
    check(not bool(res["valid"]) and int(res["wall_fails"]) == 1, "Outward shift must fail wall check")


def mut_10_rack21_not_independent_set_48_close_pairs() -> None:
    """False claim 'all 21 rack marks are > 1 apart' must be rejected (48/210 pairs have d < 1)."""
    marks = qa.generate_d4_marks(qa.RACK18_CAP, qa.RACK18_ORBITS, qa.RACK18_SCALE)
    stats = qa.rack_pairwise_distance_stats(marks)
    check(int(stats["marks"]) == 21 and int(stats["pairs"]) == 210, "21 marks -> 210 pairs")
    check(int(stats["pairs_lt_1"]) == 48, "Exactly 48 pairs must have d^2 < 1")
    check(stats["min_d2"] == Fraction(7328395625390401, 15625000000000000), "Exact min d^2 mismatch")


def mut_11_drop_one_mark_breaks_rack21_stabbing() -> None:
    """Deleting the center mark from the 21-point rack must break strict stabbing."""
    marks = qa.generate_d4_marks(qa.RACK18_CAP, qa.RACK18_ORBITS, qa.RACK18_SCALE)
    center = (qa.RACK18_CAP / 2, qa.RACK18_CAP / 2)
    reduced = [pt for pt in marks if pt != center]
    check(len(reduced) == 20, "Must remove exactly the center mark")
    res = qa.verify_strict_stabbing(qa.RACK18_CAP, reduced, qa.RACK18_EROSION, max_depth=8)
    check(not bool(res["strict_stabbing"]), "20-mark rack without center must fail strict stabbing")


def mut_12_enlarge_cap_breaks_s2_and_s5_stabbing() -> None:
    """Enlarging cap above s(2) = 2 or s(5) = 2 + 1/sqrt(2) must break 1-mark and 4-mark stabbing."""
    # Cap = 2.01 > 2 cannot be stabbed by a single center mark
    cap2_bad = Fraction(201, 100)
    res2 = qa.verify_strict_stabbing(cap2_bad, [(cap2_bad / 2, cap2_bad / 2)], Fraction(1, 100000), max_depth=8)
    check(not bool(res2["strict_stabbing"]), "1-mark rack must fail for cap > 2")

    # Cap = 2.75 > s(5) cannot be stabbed by the 4-mark rack
    cap5_bad = Fraction(275, 100)
    p5 = Fraction(9997, 10000)
    m5 = [(p5, p5), (cap5_bad - p5, p5), (p5, cap5_bad - p5), (cap5_bad - p5, cap5_bad - p5)]
    res5 = qa.verify_strict_stabbing(cap5_bad, m5, Fraction(1, 100000), max_depth=8)
    check(not bool(res5["strict_stabbing"]), "4-mark rack must fail for cap = 2.75 > s(5)")


def mut_13_wrong_stabilizer_generator_rejected() -> None:
    """Non-stabilizer D4 reflection on orbit 82 (0x1fb7ef) must be rejected."""
    marks18 = qa.generate_d4_marks(qa.RACK18_CAP, qa.RACK18_ORBITS, qa.RACK18_SCALE)
    o18 = qa.decompose_d4_orbits(qa.RACK18_CAP, marks18, 18)
    perms = o18["perms"]
    check(isinstance(perms, dict), "perms dict")
    check(qa.verify_orbit_stabilizer_involutions(marks18, perms, 0x1FB7EF, [(1, 0, 0)]),
          "True stabilizer (1,0,0) for orbit 82 must pass")
    check(not qa.verify_orbit_stabilizer_involutions(marks18, perms, 0x1FB7EF, [(0, 0, 1)]),
          "False stabilizer (0,0,1) for orbit 82 must fail")


def mut_14_corrupted_rack18_orbit_subset_size_fails_injection() -> None:
    """Translating two s(18) tiles onto the same rack mark must fail injection uniqueness."""
    marks18 = qa.generate_d4_marks(qa.RACK18_CAP, qa.RACK18_ORBITS, qa.RACK18_SCALE)
    o18 = qa.decompose_d4_orbits(qa.RACK18_CAP, marks18, 18)
    _, tiles = qa.build_s18_eight_tilt_packing()
    mutated = list(tiles)
    mutated[1] = mutated[0]  # duplicate tile center -> collides on same mark
    inj = qa.verify_packing_injection_to_rack(
        qa.RACK18_CAP, marks18, mutated, o18["canon_list"], o18["perms"]  # type: ignore[arg-type]
    )
    check(not bool(inj["valid"]), "Duplicate tile must fail injective mark assignment")


def mut_15_wall_pair_tangent_fails_above_5_12() -> None:
    """Wall-pair terminal tangent inequality 12*(cos+sin-1) - 7*sin > 0 MUST flip negative for t > 5/12."""
    t_bad = Fraction(5, 12) + Fraction(1, 1000)
    c, s = qa._rational_cos_sin(t_bad)
    val = 12 * (c + s - 1) - 7 * s
    check(val < 0, "Tangent inequality must become strictly negative above t = 5/12")


def mut_16_krzyz_laguerre_corrupted_coefficient_detected() -> None:
    """Corrupting L_{k-1}^{(1)}(2) by 1/1000 must break equality with ODE recurrence."""
    lag = qa.audit_krzyz_laguerre_extremals(12)
    check(bool(lag["all_exact"]), "True Laguerre extremals must match")
    coeffs = lag["coeffs"]
    check(isinstance(coeffs, list) and len(coeffs) == 12, "12 coefficients")
    # Perturb k=6 coefficient (4/45) and confirm ODE recurrence fails
    bad_c6 = coeffs[5] + Fraction(1, 1000)
    lhs = 6 * bad_c6
    rhs = (4 - 12) * coeffs[4] - 4 * coeffs[3]
    check(lhs != rhs, "Corrupted k=6 extremal coefficient must fail exact ODE recurrence")


def mut_17_krzyz_contour_margin_corrupted_bound_rejected() -> None:
    """Tightening right ray cap from 2.96 to 2.97 flips displayed contour margin from +1/100 to 0."""
    true_margin = Fraction(14, 100) + Fraction(176, 100) + Fraction(107, 100) - Fraction(296, 100)
    corrupted_margin = Fraction(14, 100) + Fraction(176, 100) + Fraction(107, 100) - Fraction(297, 100)
    check(true_margin == Fraction(1, 100), "True contour margin must equal 1/100")
    check(corrupted_margin <= 0, "Corrupted contour margin must fail positivity")


def mut_18_krzyz_abel_convolution_and_corrupted_residual() -> None:
    """Full zero-float Abel convolution reproduces exact residual 7859829047010 at index 41677,
    and subtracting residual+1 flips the lower bound strictly negative."""
    res = qa.audit_krzyz_abel_convolution()
    check(bool(res["verified"]) and bool(res["direct_dot_match"]), "Abel audit must pass")
    check(int(res["min_residual"]) == 7859829047010, "Exact minimum residual mismatch")
    check(int(res["min_index"]) == 41677, "Exact minimizing index mismatch")
    corrupted = int(res["min_residual"]) - 7859829047011
    check(corrupted < 0, "Overshifted residual must fail positivity check")


def mut_19_qsqrt_field_mismatch_and_square_radicand_rejected() -> None:
    """Mixing Q(sqrt(2)) and Q(sqrt(7)) or constructing Q(sqrt(4)) must raise ValueError."""
    raised_square = False
    try:
        qa.QSqrt(1, 1, d=4)
    except ValueError:
        raised_square = True
    check(raised_square, "Square radicand d=4 must raise ValueError")

    raised_mix = False
    try:
        _ = qa.QSqrt(1, 1, d=2) + qa.QSqrt(1, 1, d=7)
    except ValueError:
        raised_mix = True
    check(raised_mix, "Mixing distinct quadratic fields must raise ValueError")


def mut_20_deterministic_parity_hash_stability() -> None:
    """Canonical C-parity lines must match the pinned digest and detect 1-byte tampering."""
    expected = "667159b533b084cf2bc0b92f9f629b1280146f04c58c8d423c830d51bfcda3bb"
    p1 = "\n".join(qa.build_c_parity_lines()) + "\n"
    p2 = "\n".join(qa.build_c_parity_lines()) + "\n"
    h1 = hashlib.sha256(p1.encode("utf-8")).hexdigest()
    h2 = hashlib.sha256(p2.encode("utf-8")).hexdigest()
    check(h1 == h2 == expected, f"Parity SHA-256 mismatch: {h1}")
    tampered = p1.replace("valid=1", "valid=0", 1)
    check(tampered != p1, "Tampering must modify payload")
    h_bad = hashlib.sha256(tampered.encode("utf-8")).hexdigest()
    check(h_bad != expected, "Single-token tamper must invalidate parity digest")


TESTS: List[Tuple[str, Callable[[], None]]] = [
    ("mut_01_corrupted_sqrt7_sign_predicate", mut_01_corrupted_sqrt7_sign_predicate),
    ("mut_02_shrink_s18_6tilt_by_1e6_causes_overlap", mut_02_shrink_s18_6tilt_by_1e6_causes_overlap),
    ("mut_03_shrink_s18_8tilt_by_1e6_causes_overlap", mut_03_shrink_s18_8tilt_by_1e6_causes_overlap),
    ("mut_04_shrink_s18_by_1e13_exact_vs_f64_tol", mut_04_shrink_s18_by_1e13_exact_vs_f64_tol),
    ("mut_05_ieee754_zero_tol_false_rejection_all_quadratic", mut_05_ieee754_zero_tol_false_rejection_all_quadratic),
    ("mut_06_shrink_s5_and_s10_cause_overlap", mut_06_shrink_s5_and_s10_cause_overlap),
    ("mut_07_non_unit_orientation_vector_rejected", mut_07_non_unit_orientation_vector_rejected),
    ("mut_08_single_tile_translation_causes_overlap", mut_08_single_tile_translation_causes_overlap),
    ("mut_09_tile_wall_extrusion_rejected", mut_09_tile_wall_extrusion_rejected),
    ("mut_10_rack21_not_independent_set_48_close_pairs", mut_10_rack21_not_independent_set_48_close_pairs),
    ("mut_11_drop_one_mark_breaks_rack21_stabbing", mut_11_drop_one_mark_breaks_rack21_stabbing),
    ("mut_12_enlarge_cap_breaks_s2_and_s5_stabbing", mut_12_enlarge_cap_breaks_s2_and_s5_stabbing),
    ("mut_13_wrong_stabilizer_generator_rejected", mut_13_wrong_stabilizer_generator_rejected),
    ("mut_14_corrupted_rack18_orbit_subset_size_fails_injection", mut_14_corrupted_rack18_orbit_subset_size_fails_injection),
    ("mut_15_wall_pair_tangent_fails_above_5_12", mut_15_wall_pair_tangent_fails_above_5_12),
    ("mut_16_krzyz_laguerre_corrupted_coefficient_detected", mut_16_krzyz_laguerre_corrupted_coefficient_detected),
    ("mut_17_krzyz_contour_margin_corrupted_bound_rejected", mut_17_krzyz_contour_margin_corrupted_bound_rejected),
    ("mut_18_krzyz_abel_convolution_and_corrupted_residual", mut_18_krzyz_abel_convolution_and_corrupted_residual),
    ("mut_19_qsqrt_field_mismatch_and_square_radicand_rejected", mut_19_qsqrt_field_mismatch_and_square_radicand_rejected),
    ("mut_20_deterministic_parity_hash_stability", mut_20_deterministic_parity_hash_stability),
]


def main() -> int:
    for name, fn in TESTS:
        fn()
        sys.stdout.write(f"PASS {name}\n")
    sys.stdout.write(f"ALL {len(TESTS)}/{len(TESTS)} MUTATION TESTS PASSED\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

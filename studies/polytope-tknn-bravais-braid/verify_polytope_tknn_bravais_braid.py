#!/usr/bin/env python3
r"""
Exact Rational & Integer Certificate Verifier for `PolytopeTknnBravaisBraid`.

Verifies across exact `int` and `fractions.Fraction` arithmetic (zero floats,
zero bare asserts, zero true-division operators):
  1. Pick-Ehrhart Count Identities & Reeve Tetrahedron Obstruction:
     algebraic 2D Pick count functional `2 I + B - 2` on supplied rectangle counts
     and shared-edge count updates (not a geometric polygon area-to-count proof),
     3D Macdonald-Ehrhart reciprocity even-part identity
     `6 (L(t) - L^circ(t)) = 12 (c_2 t^2 + 1)`, direct integer lattice-point
     enumeration of Reeve tetrahedra `T_r = conv{(0,0,0),(1,0,0),(0,1,0),(1,1,r)}`
     confirming constant `(I, B) = (0, 4)` at `t = 1` with `Vol(T_r) = r/6` and
     Stanley `h*(T_r) = (1, 0, r - 1, 0)`, and strict negativity of the linear
     Ehrhart coefficient `c_1(r) = (12 - r)/6 < 0 <-> r >= 13`.
  2. TKNN / Hofstadter Diophantine Relations & Tensor-Inversion Paradox:
     exact 2D Hall matrix inversion `rho * sigma = I_2` proving simultaneous
     `sigma_xx = 0 /\ rho_xx = 0` whenever `sigma_xy != 0`, TKNN Diophantine
     uniqueness `r = s_r q + t_r p` inside `2 |t_r| < q`, particle-hole
     antisymmetry `t_{q-r} = -t_r`, telescoping zero-sum conservation
     `\sum_{k=1}^q C_k = 0`, and even-`q` half-filling `r = q/2` arithmetic
     open-window exclusion and opposite-sign boundary pairing.
  3. Bravais Reciprocal Metric & Unimodular Basis-Change Invariance:
     `3 x 3` Cauchy-Binet determinant multiplicativity, unimodular Gram
     invariance `det(U^T G U) = det(G)` for `det(U) = +-1`, exact rational
     reciprocal dual pairing `A B^T = I_3` and metric inversion `G_A G_B = I_3`,
     FCC <-> BCC unimodular reciprocal duality, brute-force `[-4, 4]^3 \ {0}`
     shortest-vector and kissing-number verification on SC/BCC/FCC lattices, and
     strict packing dominance `(eta_SC / pi)^2 = 1/36 < (eta_BCC / pi)^2 = 3/64 < (eta_FCC / pi)^2 = 1/18`
     with `(eta_FCC / eta_SC)^2 = 2`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import sys


class VerificationError(RuntimeError):
    """Raised whenever a lattice-polytope / TKNN / Bravais certificate check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def inv_q(q: Fraction) -> Fraction:
    require(q != 0, "Zero reciprocal")
    return Fraction(q.denominator, q.numerator) if q > 0 else Fraction(-q.denominator, -q.numerator)


def det3_int(m: tuple[tuple[int, int, int], tuple[int, int, int], tuple[int, int, int]]) -> int:
    r0, r1, r2 = m
    return (
        r0[0] * (r1[1] * r2[2] - r1[2] * r2[1])
        + r0[1] * (r1[2] * r2[0] - r1[0] * r2[2])
        + r0[2] * (r1[0] * r2[1] - r1[1] * r2[0])
    )


def transpose3(m: tuple[tuple[int, int, int], ...]) -> tuple[tuple[int, int, int], ...]:
    return (
        (m[0][0], m[1][0], m[2][0]),
        (m[0][1], m[1][1], m[2][1]),
        (m[0][2], m[1][2], m[2][2]),
    )


def mul3_int(
    a: tuple[tuple[int, int, int], ...],
    b: tuple[tuple[int, int, int], ...],
) -> tuple[tuple[int, int, int], ...]:
    bt = transpose3(b)
    return tuple(
        tuple(sum(ai * bj for ai, bj in zip(row, col)) for col in bt)
        for row in a
    )


def quad3_int(g: tuple[tuple[int, int, int], ...], v: tuple[int, int, int]) -> int:
    return sum(v[i] * sum(g[i][j] * v[j] for j in range(3)) for i in range(3))


def cross3_int(u: tuple[int, int, int], v: tuple[int, int, int]) -> tuple[int, int, int]:
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def reeve_bruteforce_counts(r: int, t: int) -> tuple[int, int]:
    """Count closed and strictly interior integer points of `t * T_r` by barycentric inequalities.

    A point `(x, y, z) in Z^3` lies in `t * conv{(0,0,0), (1,0,0), (0,1,0), (1,1,r)}`
    iff there exist rational barycentric weights `(l0, l1, l2, l3) >= 0` summing to `t`
    with `x = l1 + l3`, `y = l2 + l3`, `z = r * l3`.
    Equivalently: `z` is divisible by `1`? Wait: `l3 = z / r` in `Q`, so in `R^3`:
    `0 <= l3 = z / r`, `l1 = x - z/r >= 0 <-> z <= r * x`,
    `l2 = y - z/r >= 0 <-> z <= r * y`, and
    `l0 = t - l1 - l2 - l3 = t - x - y + z/r >= 0 <-> r * (x + y - t) <= z`!
    Strict interior replaces every `<=` by `<`!
    """
    closed = 0
    interior = 0
    for x in range(0, t + 1):
        for y in range(0, t + 1):
            for z in range(0, r * t + 1):
                lo_c = r * (x + y - t) <= z
                hi_c = z <= r * x and z <= r * y
                if lo_c and hi_c:
                    closed += 1
                    if 0 < z and r * (x + y - t) < z and z < r * x and z < r * y:
                        interior += 1
    return closed, interior


def build_pick_ehrhart_reeve_certificate() -> dict[str, object]:
    def pick_2a(i_cnt: int, b_cnt: int) -> int:
        return 2 * i_cnt + b_cnt - 2

    require(pick_2a(0, 3) == 1 and pick_2a(0, 4) == 2, "Primitive/unit Pick check failed")

    rect_rows = []
    for w, h in ((2, 3), (5, 7), (11, 13)):
        i_cnt = (w - 1) * (h - 1)
        b_cnt = 2 * (w + h)
        two_a = pick_2a(i_cnt, b_cnt)
        require(two_a == 2 * w * h, "Pick rectangle identity failed")
        rect_rows.append({"w": w, "h": h, "I": i_cnt, "B": b_cnt, "double_area": two_a})

    for i1, b1, i2, b2, e_int in ((1, 6, 2, 8, 0), (3, 10, 4, 12, 2), (0, 3, 0, 3, 1)):
        glued = pick_2a(i1 + i2 + e_int, b1 + b2 - 2 * e_int - 2)
        require(glued == pick_2a(i1, b1) + pick_2a(i2, b2), "Pick gluing additivity failed")

    # 3D Macdonald-Ehrhart reciprocity even/odd decomposition
    for v6, c2, c1_6 in ((1, 1, 11), (13, 1, -1), (24, 3, -5)):
        for t in (1, 2, 3, 4):
            l6 = v6 * (t ** 3) + 6 * c2 * (t ** 2) + c1_6 * t + 6
            l6_int = -(v6 * ((-t) ** 3) + 6 * c2 * ((-t) ** 2) + c1_6 * (-t) + 6)
            require(l6 - l6_int == 12 * (c2 * t * t + 1), "3D Ehrhart reciprocity even-part failed")
            require(l6 + l6_int == 2 * t * (v6 * t * t + c1_6), "3D Ehrhart reciprocity odd-part failed")

    # Reeve tetrahedron enumeration + h* + c1 negativity threshold r >= 13
    reeve_rows = []
    for r in (1, 2, 6, 12, 13, 19):
        vol = Fraction(r, 6)
        c1 = Fraction(12 - r, 6)
        h_star = [1, 0, r - 1, 0]
        require(sum(h_star) == r and all(h >= 0 for h in h_star), "Reeve Stanley h* failed")
        require((c1 < 0) == (r >= 13), "Reeve c1 negativity threshold mismatch")

        counts_by_t = {}
        for t in (1, 2, 3):
            closed_bf, interior_bf = reeve_bruteforce_counts(r, t)
            poly6 = r * (t ** 3) + 6 * (t ** 2) + (12 - r) * t + 6
            int_poly6 = r * (t ** 3) - 6 * (t ** 2) + (12 - r) * t - 6
            hstar6 = (t + 3) * (t + 2) * (t + 1) + (r - 1) * ((t + 1) * t * (t - 1))
            require(poly6 == hstar6, "Reeve h* binomial expansion mismatch")
            require(6 * closed_bf == poly6, f"Reeve closed lattice count mismatch at r={r}, t={t}")
            require(6 * interior_bf == int_poly6, f"Reeve interior lattice count mismatch at r={r}, t={t}")
            counts_by_t[str(t)] = {
                "closed": closed_bf,
                "interior": interior_bf,
                "boundary": closed_bf - interior_bf,
            }
        require(
            counts_by_t["1"]["interior"] == 0 and counts_by_t["1"]["boundary"] == 4,
            "Reeve t=1 constant (I, B) = (0, 4) failed",
        )
        reeve_rows.append(
            {
                "r": r,
                "volume": frac_str(vol),
                "c1": frac_str(c1),
                "c1_negative": c1 < 0,
                "h_star": h_star,
                "dilations": counts_by_t,
            }
        )

    return {
        "negative_c1_threshold_r": 13,
        "rectangles": rect_rows,
        "reeve_constant_t1_IB": [0, 4],
        "reeve_profiles": reeve_rows,
    }


def build_tknn_hall_certificate() -> dict[str, object]:
    # 2D Hall matrix inversion & simultaneous zero longitudinal paradox
    hall_rows = []
    for label, sxx, sxy in (
        ("dissipative_metal", Fraction(2, 3), Fraction(1, 2)),
        ("nu_1_plateau", Fraction(0), Fraction(1)),
        ("nu_minus2_plateau", Fraction(0), Fraction(-2)),
        ("fractional_3_5_witness", Fraction(0), Fraction(3, 5)),
    ):
        det_sig = sxx * sxx + sxy * sxy
        require(det_sig > 0, "Hall determinant non-positive")
        inv_det = inv_q(det_sig)
        rxx = sxx * inv_det
        rxy = -sxy * inv_det
        # Check rho * sigma == I_2
        p00 = rxx * sxx + rxy * (-sxy)
        p01 = rxx * sxy + rxy * sxx
        p10 = (-rxy) * sxx + rxx * (-sxy)
        p11 = (-rxy) * sxy + rxx * sxx
        require((p00, p01, p10, p11) == (1, 0, 0, 1), "Hall rho * sigma != I_2")
        if sxx == 0:
            require(rxx == 0, "Plateau rho_xx must vanish simultaneously with sigma_xx")
        hall_rows.append(
            {
                "label": label,
                "sigma_xx": frac_str(sxx),
                "sigma_xy": frac_str(sxy),
                "rho_xx": frac_str(rxx),
                "rho_xy": frac_str(rxy),
                "det_sigma": frac_str(det_sig),
                "simultaneous_zero_longitudinal": (sxx == 0 and rxx == 0),
            }
        )

    # Odd-q Hofstadter / TKNN spectra: unique window solutions, particle-hole, zero total Chern
    odd_spectra = []
    for p, q in ((1, 3), (2, 5), (3, 7)):
        gap_t = [0]
        gap_s = [0]
        for r in range(1, q):
            sols = []
            for t in range(-q, q + 1):
                if 2 * abs(t) < q:
                    rem = r - t * p
                    if rem % q == 0:
                        s = rem // q
                        sols.append((s, t))
            require(len(sols) == 1, f"TKNN uniqueness failed for p={p}, q={q}, r={r}")
            gap_s.append(sols[0][0])
            gap_t.append(sols[0][1])
        gap_s.append(1)
        gap_t.append(0)

        for r in range(1, q):
            require(gap_t[q - r] == -gap_t[r], "TKNN particle-hole t_{q-r} = -t_r failed")
            require(gap_s[q - r] == 1 - gap_s[r], "TKNN particle-hole s_{q-r} = 1 - s_r failed")

        band_cherns = [gap_t[k + 1] - gap_t[k] for k in range(q)]
        require(sum(band_cherns) == 0, "Total Hofstadter Chern conservation failed")
        odd_spectra.append(
            {
                "p": p,
                "q": q,
                "gap_hall_t": gap_t,
                "band_cherns": band_cherns,
                "total_chern": sum(band_cherns),
            }
        )

    # Even-q half-filling Dirac-point sign-ambiguity obstruction
    dirac_rows = []
    for p, m in ((1, 1), (1, 2), (3, 2), (5, 3)):
        q = 2 * m
        r = m
        interior_sols = [
            t for t in range(-(m - 1), m) if (r - t * p) % q == 0
        ]
        require(len(interior_sols) == 0, "Even-q half-filling had unexpected interior solution")
        # Check boundary +-m partner solutions (since p is odd, m*(1 - p) is divisible by 2m)
        rem_pos = r - m * p
        require(rem_pos % q == 0, "Boundary +m remainder not divisible by 2m for odd p")
        s_pos = rem_pos // q
        s_neg = 1 - s_pos
        require(s_pos * q + m * p == r, "Boundary +m TKNN check failed")
        require(s_neg * q + (-m) * p == r and (-m != m), "Boundary -m partner TKNN check failed")
        dirac_rows.append(
            {
                "p": p,
                "q": q,
                "half_filling_r": r,
                "open_window_solutions": len(interior_sols),
                "plus_boundary_st": [s_pos, m],
                "minus_boundary_st": [s_neg, -m],
            }
        )

    return {
        "even_q_dirac_obstructions": dirac_rows,
        "hall_tensors": hall_rows,
        "odd_q_spectra": odd_spectra,
    }


def build_bravais_packing_certificate() -> dict[str, object]:
    sc_a = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    bcc_a = ((2, 0, 0), (0, 2, 0), (1, 1, 1))
    fcc_a = ((0, 1, 1), (1, 0, 1), (1, 1, 0))
    tric_a = ((1, 1, 0), (0, 1, 2), (1, 0, -1))

    # Unimodular Gram invariance tests
    u_plus = ((-1, 0, 1), (0, -1, 1), (1, 1, -1))  # det = +1
    u_minus = ((0, 1, 0), (1, 0, 0), (1, 2, 1))    # det = -1
    require(det3_int(u_plus) == 1 and det3_int(u_minus) == -1, "Unimodular witness det mismatch")

    fcc_g = mul3_int(fcc_a, transpose3(fcc_a))
    bcc_g = mul3_int(bcc_a, transpose3(bcc_a))
    sc_g = mul3_int(sc_a, transpose3(sc_a))
    require(det3_int(sc_g) == 1 and det3_int(bcc_g) == 16 and det3_int(fcc_g) == 4, "Cubic Gram det mismatch")

    for u in (u_plus, u_minus):
        for g in (sc_g, bcc_g, fcc_g):
            g_cong = mul3_int(transpose3(u), mul3_int(g, u))
            require(det3_int(g_cong) == det3_int(g), "Unimodular Gram det invariance failed")
            require(transpose3(g_cong) == g_cong, "Unimodular Gram symmetry failed")
            for w in ((1, -2, 1), (2, 1, -1)):
                uw = tuple(sum(u[i][j] * w[j] for j in range(3)) for i in range(3))
                require(quad3_int(g_cong, w) == quad3_int(g, uw), "Quadratic-form congruence failed")

    # Exact reciprocal dual pairing A B^T = I_3 and G_A G_B = I_3
    recip_rows = []
    for name, a_mat in (("SC", sc_a), ("BCC_scaled", bcc_a), ("FCC_scaled", fcc_a), ("triclinic", tric_a)):
        d = det3_int(a_mat)
        require(d != 0, "Singular basis")
        b_scaled = (
            cross3_int(a_mat[1], a_mat[2]),
            cross3_int(a_mat[2], a_mat[0]),
            cross3_int(a_mat[0], a_mat[1]),
        )
        require(det3_int(b_scaled) == d * d, "Scaled reciprocal det != det(A)^2")
        prod_scaled = mul3_int(a_mat, transpose3(b_scaled))
        require(
            prod_scaled == ((d, 0, 0), (0, d, 0), (0, 0, d)),
            f"Scaled reciprocal pairing A B_s^T != det(A) I_3 for {name}",
        )
        # Rational B = (1 / det(A)) * B_scaled: check A B^T = I_3 and G_A G_B = I_3
        inv_d = inv_q(Fraction(d))
        b_q = tuple(tuple(Fraction(x) * inv_d for x in row) for row in b_scaled)
        for i in range(3):
            for j in range(3):
                entry = sum((Fraction(a_mat[i][k]) * b_q[j][k] for k in range(3)), Fraction(0))
                require(entry == (1 if i == j else 0), "Rational A B^T != I_3")
        g_a = mul3_int(a_mat, transpose3(a_mat))
        g_b = tuple(
            tuple(sum((b_q[i][k] * b_q[j][k] for k in range(3)), Fraction(0)) for j in range(3))
            for i in range(3)
        )
        for i in range(3):
            for j in range(3):
                g_prod = sum((Fraction(g_a[i][k]) * g_b[k][j] for k in range(3)), Fraction(0))
                require(g_prod == (1 if i == j else 0), "Metric inverse G_A G_B != I_3")
        recip_rows.append({"name": name, "det_A": d, "det_G": det3_int(g_a)})

    # FCC <-> BCC unimodular reciprocal duality
    fcc_recip_scaled = (
        cross3_int(fcc_a[1], fcc_a[2]),
        cross3_int(fcc_a[2], fcc_a[0]),
        cross3_int(fcc_a[0], fcc_a[1]),
    )
    require(mul3_int(u_plus, bcc_a) == fcc_recip_scaled, "U * A_BCC != B_scaled(A_FCC)")
    v_dual = transpose3(u_plus)
    require(
        mul3_int(transpose3(v_dual), mul3_int(bcc_g, v_dual))
        == mul3_int(fcc_recip_scaled, transpose3(fcc_recip_scaled)),
        "V^T G_BCC V != G(B_scaled(A_FCC))",
    )

    # Brute-force [-4, 4]^3 \ {0} shortest-vector & kissing-number check + packing ratios
    lattice_grid = [
        (x, y, z)
        for x in range(-4, 5)
        for y in range(-4, 5)
        for z in range(-4, 5)
        if (x, y, z) != (0, 0, 0)
    ]
    require(len(lattice_grid) == 728, "Unexpected [-4,4]^3 \\ {0} size")

    cubic_rows = []
    expected_cubic = [
        ("SC", sc_g, 1, 6, Fraction(1, 36)),
        ("BCC", bcc_g, 3, 8, Fraction(3, 64)),
        ("FCC", fcc_g, 2, 12, Fraction(1, 18)),
    ]
    packing_map: dict[str, Fraction] = {}
    for name, g_mat, exp_dmin2, exp_kissing, exp_pack in expected_cubic:
        norms = [quad3_int(g_mat, v) for v in lattice_grid]
        dmin2 = min(norms)
        kissing = sum(1 for qv in norms if qv == dmin2)
        det_g = det3_int(g_mat)
        pack_over_pi_sq = Fraction(dmin2 ** 3, 36 * det_g)
        require(dmin2 == exp_dmin2, f"{name} d_min^2 mismatch")
        require(kissing == exp_kissing, f"{name} kissing number mismatch")
        require(pack_over_pi_sq == exp_pack, f"{name} (eta/pi)^2 mismatch")
        packing_map[name] = pack_over_pi_sq
        cubic_rows.append(
            {
                "lattice": name,
                "det_G": det_g,
                "d_min_sq": dmin2,
                "kissing_number": kissing,
                "packing_over_pi_sq": frac_str(pack_over_pi_sq),
            }
        )

    require(
        packing_map["SC"] < packing_map["BCC"] < packing_map["FCC"],
        "Strict cubic packing hierarchy SC < BCC < FCC failed",
    )
    require(
        packing_map["FCC"] * inv_q(packing_map["SC"]) == 2,
        "(eta_FCC / eta_SC)^2 != 2",
    )
    require(
        packing_map["FCC"] * inv_q(packing_map["BCC"]) == Fraction(32, 27),
        "(eta_FCC / eta_BCC)^2 != 32/27",
    )

    return {
        "cubic_packings": cubic_rows,
        "fcc_bcc_reciprocal_unimodular_det": det3_int(v_dual),
        "fcc_over_bcc_packing_sq": "32/27",
        "fcc_over_sc_packing_sq": "2",
        "grid_vectors_checked": len(lattice_grid),
        "reciprocal_pairings": recip_rows,
    }


def generate_certificate() -> dict[str, object]:
    p1 = build_pick_ehrhart_reeve_certificate()
    p2 = build_tknn_hall_certificate()
    p3 = build_bravais_packing_certificate()

    payload: dict[str, object] = {
        "module": "PolytopeTknnBravaisBraid",
        "pillars": {
            "bravais_reciprocal_packing": p3,
            "pick_ehrhart_reeve": p1,
            "tknn_hofstadter_hall": p2,
        },
        "schema": "polytope-tknn-bravais-braid-cert-v1",
        "status": "PASS",
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["certificate_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify exact rational/integer certificates for PolytopeTknnBravaisBraid."
    )
    parser.add_argument("--check", action="store_true", help="Run full exact verification and emit JSON.")
    args = parser.parse_args(argv)
    _ = args.check
    cert = generate_certificate()
    sys.stdout.write(json.dumps(cert, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

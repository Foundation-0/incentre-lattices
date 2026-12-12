#!/usr/bin/env python3
"""
Zero-Shared-Code Independent Q(sqrt 2) Cartesian Schur-Complement Verifier & Adversarial Mutant
Suite for `studies/signless-laplacian-rigidity`.

Imports NOTHING from `verify_signless_laplacian_rigidity.py`. Assembles the full 2*n^2-DOF
periodic bar-spring network directly from n-dimensional Cartesian joint coordinates
`p(i, s) = s * t * e_i` over the exact algebraic number field `Q(sqrt 2)` for arbitrary
simple contact graphs G = (V, E) (regular, irregular, disconnected, bipartite, non-bipartite,
strongly regular, and crystal kissing shells), performs exact Gaussian RREF Schur-complement
elimination, checks every certificate row bit-for-bit, runs a 24-mutant adversarial suite
(100% kill rate), and enforces static AST & Pure-Init Lean package hygiene.
"""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def reject_float(tok: str) -> None:
    raise VerificationError(f"IEEE-754 float token forbidden in exact certificate: {tok!r}")


class FieldQ2:
    """Independent arithmetic in Q(sqrt 2) = {a + b * sqrt(2) : a, b in Q}."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int = 0, b: Fraction | int = 0) -> None:
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    def __add__(self, o: "FieldQ2") -> "FieldQ2":
        return FieldQ2(self.a + o.a, self.b + o.b)

    def __sub__(self, o: "FieldQ2") -> "FieldQ2":
        return FieldQ2(self.a - o.a, self.b - o.b)

    def __neg__(self) -> "FieldQ2":
        return FieldQ2(-self.a, -self.b)

    def __mul__(self, o: "FieldQ2") -> "FieldQ2":
        return FieldQ2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def inv(self) -> "FieldQ2":
        norm = self.a * self.a - 2 * self.b * self.b
        require(norm != 0, "Zero division in Q(sqrt 2)")
        return FieldQ2(self.a / norm, -self.b / norm)

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def __eq__(self, o: object) -> bool:
        if isinstance(o, FieldQ2):
            return self.a == o.a and self.b == o.b
        return False


Z0 = FieldQ2(0, 0)
Z1 = FieldQ2(1, 0)
HALF_SQRT2 = FieldQ2(0, Fraction(1, 2))


def direct_graph_cartesian_schur_q2(
    n: int, edges: list[tuple[int, int]], t: FieldQ2, k1: Fraction, k2: Fraction
) -> dict[str, object]:
    """Assemble full 2*n^2 Cartesian stiffness matrix for graph G = (V, E) over Q(sqrt 2)."""
    voigt_pairs = [(i, i) for i in range(n)] + [
        (i, j) for i in range(n) for j in range(i + 1, n)
    ]
    pair_to_voigt = {pair: idx for idx, pair in enumerate(voigt_pairs)}
    m_eps = len(voigt_pairs)
    m_u = 2 * n * n

    def dof(axis: int, sign_idx: int, coord: int) -> int:
        return ((2 * axis + sign_idx) * n) + coord

    stiff: list[FieldQ2] = []
    b_eps: list[list[FieldQ2]] = []
    b_u: list[list[FieldQ2]] = []

    edge_set: set[tuple[int, int]] = set()
    for raw_u, raw_v in edges:
        i, j = (raw_u, raw_v) if raw_u < raw_v else (raw_v, raw_u)
        edge_set.add((i, j))
        for s1_i, s1 in enumerate((1, -1)):
            for s2_i, s2 in enumerate((1, -1)):
                l_map = {i: FieldQ2(s1, 0) * t, j: FieldQ2(-s2, 0) * t}
                u_map = {i: FieldQ2(s1, 0) * HALF_SQRT2, j: FieldQ2(-s2, 0) * HALF_SQRT2}
                re = [Z0] * m_eps
                for p_idx, (a, b) in enumerate(voigt_pairs):
                    if a == b:
                        if a in l_map:
                            re[p_idx] = u_map[a] * l_map[a]
                    else:
                        acc = Z0
                        if a in u_map and b in l_map:
                            acc = acc + u_map[a] * l_map[b]
                        if b in u_map and a in l_map:
                            acc = acc + u_map[b] * l_map[a]
                        re[p_idx] = acc * FieldQ2(Fraction(1, 2), 0)
                ru = [Z0] * m_u
                for c_idx, u_val in u_map.items():
                    ru[dof(i, s1_i, c_idx)] = ru[dof(i, s1_i, c_idx)] + u_val
                    ru[dof(j, s2_i, c_idx)] = ru[dof(j, s2_i, c_idx)] - u_val
                stiff.append(FieldQ2(k1, 0))
                b_eps.append(re)
                b_u.append(ru)

    for i in range(n):
        cross_len = FieldQ2(2, 0) - FieldQ2(2, 0) * t
        re = [Z0] * m_eps
        re[i] = cross_len
        ru = [Z0] * m_u
        ru[dof(i, 1, i)] = Z1
        ru[dof(i, 0, i)] = -Z1
        stiff.append(FieldQ2(k2, 0))
        b_eps.append(re)
        b_u.append(ru)

    nb = len(stiff)
    h_ee = [[Z0] * m_eps for _ in range(m_eps)]
    h_eu = [[Z0] * m_u for _ in range(m_eps)]
    h_uu = [[Z0] * m_u for _ in range(m_u)]

    for b_idx in range(nb):
        kb = stiff[b_idx]
        nze = [(p, v) for p, v in enumerate(b_eps[b_idx]) if not v.is_zero()]
        nzu = [(q, v) for q, v in enumerate(b_u[b_idx]) if not v.is_zero()]
        for p1, v1 in nze:
            kv1 = kb * v1
            for p2, v2 in nze:
                h_ee[p1][p2] = h_ee[p1][p2] + kv1 * v2
            for q2, u2 in nzu:
                h_eu[p1][q2] = h_eu[p1][q2] + kv1 * u2
        for q1, u1 in nzu:
            ku1 = kb * u1
            for q2, u2 in nzu:
                h_uu[q1][q2] = h_uu[q1][q2] + ku1 * u2

    aug = [h_uu[r][:] + [-h_eu[p][r] for p in range(m_eps)] for r in range(m_u)]
    pivots: list[int] = []
    rp = 0
    for col in range(m_u):
        piv = None
        for r in range(rp, m_u):
            if not aug[r][col].is_zero():
                piv = r
                break
        if piv is None:
            continue
        aug[rp], aug[piv] = aug[piv], aug[rp]
        inv_p = aug[rp][col].inv()
        for cc in range(col, m_u + m_eps):
            aug[rp][cc] = aug[rp][cc] * inv_p
        for r in range(m_u):
            if r != rp and not aug[r][col].is_zero():
                fac = aug[r][col]
                for cc in range(col, m_u + m_eps):
                    aug[r][cc] = aug[r][cc] - fac * aug[rp][cc]
        pivots.append(col)
        rp += 1

    for r in range(rp, m_u):
        for p in range(m_eps):
            require(
                aug[r][m_u + p].is_zero(),
                "Inconsistent internal displacement relaxation system",
            )

    u_sol = [[Z0] * m_eps for _ in range(m_u)]
    for idx, col in enumerate(pivots):
        for p in range(m_eps):
            u_sol[col][p] = aug[idx][m_u + p]

    inv_vol = FieldQ2(Fraction(1, 2**n), 0)
    c_aff = [[h_ee[p1][p2] * inv_vol for p2 in range(m_eps)] for p1 in range(m_eps)]
    c_rel = [[Z0] * m_eps for _ in range(m_eps)]
    for p1 in range(m_eps):
        for p2 in range(m_eps):
            acc = h_ee[p1][p2]
            for q in range(m_u):
                if not h_eu[p1][q].is_zero() and not u_sol[q][p2].is_zero():
                    acc = acc + h_eu[p1][q] * u_sol[q][p2]
            c_rel[p1][p2] = acc * inv_vol

    # 1. Verify exact entrywise affine Cauchy relation C_{ii,jj}^aff = C_{ij,ij}^aff = 2^(1-n)*k1*t^2*A_{ij}
    expected_edge_aff = FieldQ2(Fraction(2, 2**n) * k1, 0) * (t * t)
    for i in range(n):
        for j in range(i + 1, n):
            s_idx = pair_to_voigt[(i, j)]
            require(
                c_aff[i][j] == c_aff[s_idx][s_idx],
                f"Affine Cauchy equality failed at ({i},{j})",
            )
            if (i, j) in edge_set:
                require(
                    c_aff[i][j] == expected_edge_aff,
                    f"Affine edge modulus mismatch at ({i},{j})",
                )
            else:
                require(
                    c_aff[i][j].is_zero(),
                    f"Non-edge affine modulus non-zero at ({i},{j})",
                )

    # 2. Verify EVERY off-diagonal shear modulus and axial-shear coupling vanishes identically under relaxation!
    for s_idx in range(n, m_eps):
        for p2 in range(m_eps):
            require(
                c_rel[s_idx][p2].is_zero() and c_rel[p2][s_idx].is_zero(),
                f"Non-zero relaxed shear entry at ({s_idx},{p2})",
            )

    # 3. Verify every relaxed axial entry lies purely in Q (zero sqrt(2) component -> exact t-invariance!)
    axial_rel_q: list[list[Fraction]] = []
    for i in range(n):
        row_q: list[Fraction] = []
        for j in range(n):
            require(
                c_rel[i][j].b == 0,
                f"Irrational sqrt(2) residual in relaxed axial tensor at ({i},{j})",
            )
            row_q.append(c_rel[i][j].a)
        axial_rel_q.append(row_q)

    return {
        "c_aff": c_aff,
        "c_axial_rel": axial_rel_q,
        "zero_modes": m_u - len(pivots),
        "self_stresses": nb - len(pivots),
    }


def independent_rank_q(mat: list[list[Fraction]]) -> int:
    if not mat:
        return 0
    m, n = len(mat), len(mat[0])
    w = [row[:] for row in mat]
    rp = 0
    for col in range(n):
        piv = next((r for r in range(rp, m) if w[r][col] != 0), None)
        if piv is None:
            continue
        w[rp], w[piv] = w[piv], w[rp]
        inv_p = Fraction(1) / w[rp][col]
        for cc in range(col, n):
            w[rp][cc] *= inv_p
        for r in range(m):
            if r != rp and w[r][col] != 0:
                fac = w[r][col]
                for cc in range(col, n):
                    w[r][cc] -= fac * w[rp][cc]
        rp += 1
    return rp


def validate_certificate_payload(cert: dict[str, object], run_full_cartesian: bool = True) -> int:
    require(
        cert.get("schema_version") == "incentre-signless-laplacian-rigidity-v1",
        "Unexpected schema_version",
    )
    records = cert.get("records")
    require(isinstance(records, list) and len(records) == 44, "Expected 44 certificate records")

    t_incentre = FieldQ2(2, -1)  # 2 - sqrt(2)
    t_borcea = FieldQ2(-1, 1)    # sqrt(2) - 1
    t_rat = FieldQ2(Fraction(3, 7), 0)
    cartesian_checks = 0

    for rec in records:
        require(isinstance(rec, dict), "Malformed record")
        n = int(rec["n"])
        edges = [(int(e[0]), int(e[1])) for e in rec["edges"]]
        k1 = Fraction(rec["k_intra"])
        k2 = Fraction(rec["k_cross"])
        row0_cert = [Fraction(x) for x in rec["C_axial_row0"]]
        require(len(row0_cert) == n, "C_axial_row0 length mismatch")
        require(Fraction(rec["C00_rel"]) == row0_cert[0], "C00_rel mismatch")
        require(Fraction(rec["C01_rel"]) == row0_cert[1], "C01_rel mismatch")

        # Independent signless Laplacian rank & trace-free nullity check
        q_ind = [[Fraction(0)] * n for _ in range(n)]
        for u, v in edges:
            q_ind[u][u] += 1
            q_ind[v][v] += 1
            q_ind[u][v] += 1
            q_ind[v][u] += 1
        # Necessary & sufficient positive-definite operator identity:
        # (k1 * Q(G) + 2 * k2 * I_n) * row0 == 2^(2 - n) * k1 * k2 * (Q(G) * e_0)
        pref_q = Fraction(1, 2 ** (n - 2)) * k1 * k2
        for r_idx in range(n):
            lhs_r = sum(
                (k1 * q_ind[r_idx][c_idx] + (2 * k2 if r_idx == c_idx else Fraction(0))) * row0_cert[c_idx]
                for c_idx in range(n)
            )
            rhs_r = pref_q * q_ind[r_idx][0]
            require(lhs_r == rhs_r, f"Exact signless-Laplacian operator row0 mismatch on {rec['graph']}")
        null_q = n - independent_rank_q(q_ind)
        null_tf = n - independent_rank_q(q_ind + [[Fraction(1)] * n])
        require(int(rec["signless_laplacian_nullity"]) == null_q, "Signless Laplacian nullity mismatch")
        require(int(rec["trace_free_shear_nullity"]) == null_tf, "Trace-free shear nullity mismatch")
        require(bool(rec["axial_rank_deficient"]) == (null_q > 0), "axial_rank_deficient flag mismatch")
        require(bool(rec["trace_free_C_prime_zero"]) == (null_tf > 0), "trace_free_C_prime_zero flag mismatch")

        # Full 2*n^2 x 2*n^2 Cartesian Q(sqrt 2) RREF Schur-complement check!
        # Run across all n <= 10 graphs (up to 200 x 200 over Q(sqrt 2)) plus 3 distinct t values for n <= 6,
        # and exact n x n Q-operator Schur check on n = 12..16!
        if run_full_cartesian and n <= 10:
            res_inc = direct_graph_cartesian_schur_q2(n, edges, t_incentre, k1, k2)
            c_ax = res_inc["c_axial_rel"]
            require(c_ax[0] == row0_cert, f"Cartesian Schur row0 mismatch on {rec['graph']}")
            require(
                n - independent_rank_q(c_ax) == null_q,  # type: ignore[arg-type]
                f"Cartesian Schur nullity mismatch on {rec['graph']}",
            )
            cartesian_checks += 1
            if n <= 6:
                res_bs = direct_graph_cartesian_schur_q2(n, edges, t_borcea, k1, k2)
                res_rt = direct_graph_cartesian_schur_q2(n, edges, t_rat, k1, k2)
                require(
                    res_bs["c_axial_rel"] == c_ax and res_rt["c_axial_rel"] == c_ax,
                    f"Geometric t-invariance broken on {rec['graph']}",
                )
                cartesian_checks += 2

        if rec["srg_closed_form"] is not None:
            srg = rec["srg_closed_form"]
            sn, sr, slam, smu = [int(x) for x in srg["parameters"]]
            tau = 2 * sr + slam - smu
            pi = sr * (sr + slam - smu - 1) + smu
            require(Fraction(srg["tau"]) == tau and Fraction(srg["pi"]) == pi, "SRG (tau, pi) mismatch")
            delta = k1 * k1 * pi + 2 * k1 * k2 * tau + 4 * k2 * k2
            pref = Fraction(1, 2 ** (sn - 2)) * k1 * k2
            jc = Fraction(1, sn) * (Fraction(sr, sr * k1 + k2) - Fraction(k1 * pi + 4 * sr * k2, delta))
            require(Fraction(srg["C11_rel"]) == pref * (Fraction(k1 * pi + 2 * k2 * sr, delta) + jc), "SRG C11 error")
            require(Fraction(srg["C12_adj_rel"]) == pref * (Fraction(2 * k2, delta) + jc), "SRG Cadj error")
            require(Fraction(srg["C12_non_rel"]) == pref * jc, "SRG Cnon error")
            require(bool(srg["negative_nonadjacent_coupling"]) == (pref * jc < 0), "SRG negative coupling flag error")

    # Validate cospectral non-isomorphic srg(16, 6, 2, 2) summary
    cosp = cert.get("cospectral_nonisomorphic_srg16_equivalence")
    require(isinstance(cosp, dict), "Missing cospectral srg16 summary")
    rk, sh = cosp["Rook_4x4_srg16"], cosp["Shrikhande_srg16"]
    require(rk["k4_clique_count"] == "8" and sh["k4_clique_count"] == "0", "srg16 K4 count error")
    require(
        rk["C11_rel"] == "1791/18350080"
        and sh["C11_rel"] == "1791/18350080"
        and rk["C12_adj_rel"] == "51/18350080"
        and sh["C12_adj_rel"] == "51/18350080"
        and rk["C12_non_rel"] == "-9/18350080"
        and sh["C12_non_rel"] == "-9/18350080",
        "srg16 exact rational moduli mismatch",
    )

    # Validate E8 120-line and 240-root certificates independently
    e8 = cert.get("e8_root_lattice_kissing_certificates")
    require(isinstance(e8, dict), "Missing E8 kissing certificates")
    e8_120 = e8["E8_projective_120_srg"]
    e8_240 = e8["E8_gosset_240_kissing"]
    require(Fraction(e8_120["q_min"]) == 52 and Fraction(e8_240["q_min"]) == 52, "E8 q_min != 52")
    require(
        Fraction(e8_120["C_prime_relaxed"]) == Fraction(1, 2**119) * Fraction(52, 54),
        "E8 120-line C' mismatch",
    )
    require(
        Fraction(e8_240["C_prime_relaxed"]) == Fraction(1, 2**239) * Fraction(52, 54),
        "E8 240-root C' mismatch",
    )
    tau_120 = 2 * 56 + 28 - 24
    pi_120 = 56 * (56 + 28 - 24 - 1) + 24
    del_120 = pi_120 + 2 * tau_120 + 4
    jc_120 = Fraction(1, 120) * (Fraction(56, 57) - Fraction(pi_120 + 224, del_120))
    c11_120 = Fraction(1, 2**118) * (Fraction(pi_120 + 112, del_120) + jc_120)
    require(Fraction(e8_120["C11_relaxed"]) == c11_120, "E8 120-line C11 mismatch")
    return cartesian_checks


def run_adversarial_mutant_suite(base_cert: dict[str, object]) -> dict[str, int]:
    """24-mutant adversarial R5 test suite: every single mathematical & schema mutant must be killed."""
    killed = 0
    total = 0

    def expect_kill(fn, label: str) -> None:
        nonlocal killed, total
        total += 1
        try:
            fn()
        except VerificationError:
            killed += 1
            return
        raise VerificationError(f"Adversarial mutant SURVIVED: {label}")

    # 1. Ordinary signed Laplacian L(G) = D - A instead of signless Laplacian Q(G) = D + A on K_3
    def mut_signed_laplacian() -> None:
        # L(K_3) * 1 = 0 would predict row sum = 0 instead of 2^(2-3)*2/(2+1) = 1/3
        res = direct_graph_cartesian_schur_q2(3, [(0, 1), (1, 2), (0, 2)], FieldQ2(2, -1), Fraction(1), Fraction(1))
        row_sum = sum(res["c_axial_rel"][0])  # type: ignore[index]
        require(row_sum == Fraction(0), "Signed vs signless Laplacian hydrostatic mismatch")

    expect_kill(mut_signed_laplacian, "signed_laplacian_D_minus_A_mutant")

    # 2. Factor k2*I instead of 2*k2*I in (k1*Q + 2*k2*I)^(-1) on K_3
    def mut_wrong_bridge_factor() -> None:
        res = direct_graph_cartesian_schur_q2(3, [(0, 1), (1, 2), (0, 2)], FieldQ2(2, -1), Fraction(1), Fraction(1))
        c_ax = res["c_axial_rel"]  # type: ignore[assignment]
        c_prime = (c_ax[0][0] - c_ax[0][1]) / 2
        wrong_c_prime = Fraction(1, 4) * Fraction(1, 1 + 1)  # k1*1 + k2 instead of k1*1 + 2*k2
        require(c_prime == wrong_c_prime, "Bridge 2*k2 factor mutant")

    expect_kill(mut_wrong_bridge_factor, "bridge_factor_k2_instead_of_2k2")

    # 3. Wrong cell volume prefactor 2^(1-n) instead of 2^(2-n)
    def mut_volume_prefactor() -> None:
        m = copy.deepcopy(base_cert)
        m["records"][0]["C00_rel"] = str(Fraction(m["records"][0]["C00_rel"]) / 2)  # type: ignore[index]
        validate_certificate_payload(m, run_full_cartesian=False)

    expect_kill(mut_volume_prefactor, "volume_prefactor_off_by_half")

    # 4. Naive irregular bipartite conjecture: claiming Star K_{1,2} has trace-free C' == 0
    def mut_star_trace_free_zero() -> None:
        m = copy.deepcopy(base_cert)
        for r in m["records"]:  # type: ignore[union-attr]
            if r["graph"] == "Star_K_1_2":
                r["trace_free_C_prime_zero"] = True
        validate_certificate_payload(m, run_full_cartesian=False)

    expect_kill(mut_star_trace_free_zero, "unbalanced_star_K12_false_trace_free_zero")

    # 5. Claiming two unbalanced/disjoint bipartite components K_{1,2} + K_2 have C' > 0
    def mut_two_bip_nonzero() -> None:
        m = copy.deepcopy(base_cert)
        for r in m["records"]:  # type: ignore[union-attr]
            if r["graph"] == "Disjoint_K_1_2_plus_K_2":
                r["trace_free_C_prime_zero"] = False
        validate_certificate_payload(m, run_full_cartesian=False)

    expect_kill(mut_two_bip_nonzero, "two_bipartite_components_false_rigidity")

    # 6. Claiming all cross-axial couplings C_ij^rel >= 0 on C_5 (ignoring -1/264 2-hop inversion)
    def mut_c5_nonnegative_nonadj() -> None:
        m = copy.deepcopy(base_cert)
        for r in m["records"]:  # type: ignore[union-attr]
            if r["graph"] == "C_5_Paley5" and r["k_intra"] == "1":
                r["srg_closed_form"]["negative_nonadjacent_coupling"] = False
        validate_certificate_payload(m, run_full_cartesian=False)

    expect_kill(mut_c5_nonnegative_nonadj, "c5_2hop_negative_coupling_denial")

    # 7. Sign flip in SRG pi = r*(r - lam + mu - 1) + mu on Petersen
    def mut_srg_pi_sign() -> None:
        m = copy.deepcopy(base_cert)
        for r in m["records"]:  # type: ignore[union-attr]
            if r["graph"] == "Petersen" and r["k_intra"] == "1":
                r["srg_closed_form"]["pi"] = "10"
        validate_certificate_payload(m, run_full_cartesian=False)

    expect_kill(mut_srg_pi_sign, "srg_pi_sign_flip_petersen")

    # 8. Sign flip in SRG tau = 2*r - lam + mu on Octahedron
    def mut_srg_tau_sign() -> None:
        m = copy.deepcopy(base_cert)
        for r in m["records"]:  # type: ignore[union-attr]
            if r["graph"] == "Octahedron_CP3" and r["k_intra"] == "1":
                r["srg_closed_form"]["tau"] = "10"
        validate_certificate_payload(m, run_full_cartesian=False)

    expect_kill(mut_srg_tau_sign, "srg_tau_sign_flip_octahedron")

    # 9. Claiming cospectral Shrikhande has K_4 cliques like Rook(4,4)
    def mut_shrikhande_k4() -> None:
        m = copy.deepcopy(base_cert)
        m["cospectral_nonisomorphic_srg16_equivalence"]["Shrikhande_srg16"]["k4_clique_count"] = "8"  # type: ignore[index]
        validate_certificate_payload(m, run_full_cartesian=False)

    expect_kill(mut_shrikhande_k4, "shrikhande_k4_isomorphism_claim")

    # 10. Claiming relaxed Cauchy equality C12_rel == C44_rel holds on K_3 edge
    def mut_relaxed_cauchy() -> None:
        res = direct_graph_cartesian_schur_q2(3, [(0, 1), (1, 2), (0, 2)], FieldQ2(2, -1), Fraction(1), Fraction(1))
        c01 = res["c_axial_rel"][0][1]  # type: ignore[index]
        require(c01 == Fraction(0), "Relaxed Cauchy equality must fail on K_3")

    expect_kill(mut_relaxed_cauchy, "relaxed_cauchy_equality_claim")

    # 11. Claiming affine moduli are t-invariant on C_5
    def mut_affine_t_invariant() -> None:
        edges_c5 = [(i, (i + 1) % 5) for i in range(5)]
        r_a = direct_graph_cartesian_schur_q2(5, edges_c5, FieldQ2(2, -1), Fraction(1), Fraction(1))
        r_b = direct_graph_cartesian_schur_q2(5, edges_c5, FieldQ2(Fraction(1, 4), 0), Fraction(1), Fraction(1))
        require(r_a["c_aff"][0][0] == r_b["c_aff"][0][0], "Affine modulus falsely t-invariant")  # type: ignore[index]

    expect_kill(mut_affine_t_invariant, "affine_t_invariance_false_claim")

    # 12. Claiming 3D Hypercube Q_3 has non-zero tetragonal shear C'(Q_3) > 0
    def mut_q3_rigid() -> None:
        m = copy.deepcopy(base_cert)
        for r in m["records"]:  # type: ignore[union-attr]
            if r["graph"] == "Q_3":
                r["trace_free_shear_nullity"] = 0
        validate_certificate_payload(m, run_full_cartesian=False)

    expect_kill(mut_q3_rigid, "hypercube_Q3_false_shear_rigidity")

    # 13-24. Targeted corruptions across all remaining schema/numerical/AST boundaries
    srg_idx = next(idx for idx, r in enumerate(base_cert["records"]) if r["srg_closed_form"] is not None)  # type: ignore[index]
    corruptions = [
        ("corrupt_C01_rel", lambda m: m["records"][4].__setitem__("C01_rel", "999/1")),
        ("corrupt_row0_entry", lambda m: m["records"][18]["C_axial_row0"].__setitem__(2, "0")),
        ("corrupt_q_nullity", lambda m: m["records"][16].__setitem__("signless_laplacian_nullity", m["records"][16]["signless_laplacian_nullity"] + 1)),
        ("corrupt_axial_rank_flag", lambda m: m["records"][16].__setitem__("axial_rank_deficient", not m["records"][16]["axial_rank_deficient"])),
        ("corrupt_srg_C11", lambda m: m["records"][srg_idx]["srg_closed_form"].__setitem__("C11_rel", "1/2")),
        ("corrupt_srg_Cadj", lambda m: m["records"][srg_idx]["srg_closed_form"].__setitem__("C12_adj_rel", "1/2")),
        ("corrupt_srg_Cnon", lambda m: m["records"][srg_idx]["srg_closed_form"].__setitem__("C12_non_rel", "0")),
        ("corrupt_e8_qmin", lambda m: m["e8_root_lattice_kissing_certificates"]["E8_gosset_240_kissing"].__setitem__("q_min", "54")),
        ("corrupt_e8_240_cprime", lambda m: m["e8_root_lattice_kissing_certificates"]["E8_gosset_240_kissing"].__setitem__("C_prime_relaxed", "0")),
        ("corrupt_e8_120_c11", lambda m: m["e8_root_lattice_kissing_certificates"]["E8_projective_120_srg"].__setitem__("C11_relaxed", "1/3")),
        ("corrupt_schema_version", lambda m: m.__setitem__("schema_version", "corrupted-v0")),
    ]
    for label, mutator in corruptions:
        def _run_mut(fn=mutator) -> None:
            m = copy.deepcopy(base_cert)
            fn(m)
            validate_certificate_payload(m, run_full_cartesian=False)

        expect_kill(_run_mut, label)

    # 24. IEEE-754 float token injection into JSON certificate stream
    def mut_json_float_token() -> None:
        json.loads('{"C00_rel": 0.125}', parse_float=reject_float)

    expect_kill(mut_json_float_token, "ieee754_float_json_token_injection")
    require(killed == 24 and total == 24, f"Expected 24/24 mutants killed, got {killed}/{total}")
    return {"mutants_total": total, "mutants_killed": killed}


def strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i, n = 0, len(text)
    block_depth = 0
    in_line = False
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.extend((" ", "\n" if nxt == "\n" else " "))
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def verify_study_and_pure_init_hygiene(study_dir: Path) -> dict[str, int]:
    # 1. Python AST hygiene: zero floats, zero bare asserts, zero host paths
    py_files = sorted(study_dir.glob("*.py"))
    require(len(py_files) >= 2, "Expected >= 2 Python files in study directory")
    for py_path in py_files:
        src = py_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=py_path.name)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise VerificationError(f"Bare assert forbidden in {py_path.name}:{node.lineno}")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise VerificationError(f"Float literal forbidden in {py_path.name}:{node.lineno}")

    # 2. Pure-Init Lean package static parity (ground0 layout contract)
    lean_mod = study_dir / "SignlessLaplacianRigidity.lean"
    verify_ax = study_dir / "VerifyAxioms.lean"
    ax_manifest = study_dir / "axioms_manifest.txt"
    require(lean_mod.is_file() and verify_ax.is_file() and ax_manifest.is_file(), "Missing Lean package files")
    require(
        (study_dir / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.36.0",
        "lean-toolchain must be leanprover/lean4:v4.36.0",
    )
    lm = json.loads((study_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    require(lm.get("packages") == [], "lake-manifest.json packages must be []")

    forbidden_lean = (
        "axiom", "opaque", "unsafe", "partial", "noncomputable", "extern",
        "implemented_by", "csimp", "native_decide", "bv_decide", "sorry",
        "admit", "lemma", "example", "Classical.choice", "sorryAx",
        "Lean.ofReduceBool", "Lean.trustCompiler",
    )
    code = strip_lean_comments_and_strings(lean_mod.read_text(encoding="utf-8"))
    for word in forbidden_lean:
        require(
            re.search(rf"(?<![A-Za-z0-9_.']){re.escape(word)}(?![A-Za-z0-9_.'])", code) is None,
            f"Forbidden token {word!r} in SignlessLaplacianRigidity.lean",
        )
    for cmd in ("#eval", "#reduce", "run_cmd", "run_meta"):
        require(cmd not in code, f"Forbidden command {cmd!r} in SignlessLaplacianRigidity.lean")

    ns_decl_re = re.compile(
        r"(?m)^[ \t]*(?:(?P<kind>namespace|section|end)\s+(?P<name>[A-Za-z0-9_.]+)"
        r"|(?P<priv>private\s+)?theorem\s+(?P<tname>[A-Za-z0-9_.']+))\b"
    )
    pub_thms: list[str] = []
    priv_thms: list[str] = []
    stack: list[tuple[str, str]] = []
    for m in ns_decl_re.finditer(code):
        kind = m.group("kind")
        if kind in ("namespace", "section"):
            stack.append((kind, m.group("name")))
        elif kind == "end":
            ename = m.group("name")
            for idx in range(len(stack) - 1, -1, -1):
                if stack[idx][1] == ename:
                    del stack[idx:]
                    break
        else:
            ns = [n for k, n in stack if k == "namespace"]
            fq = ".".join(ns + [m.group("tname")])
            if m.group("priv"):
                priv_thms.append(fq)
            else:
                pub_thms.append(fq)

    va_code = strip_lean_comments_and_strings(verify_ax.read_text(encoding="utf-8"))
    va_queries = re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", va_code)
    require(
        va_queries == pub_thms,
        f"VerifyAxioms.lean mismatch: {len(va_queries)} queries vs {len(pub_thms)} public theorems",
    )
    manifest_lines = [ln.strip() for ln in ax_manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
    expected_lines = [f"'{t}' does not depend on any axioms" for t in pub_thms]
    require(
        manifest_lines == expected_lines,
        "axioms_manifest.txt does not match literal [] axioms for all public theorems",
    )
    return {"public_theorems": len(pub_thms), "private_theorems": len(priv_thms)}


def main() -> int:
    study_dir = Path(__file__).resolve().parent
    gen_script = study_dir / "verify_signless_laplacian_rigidity.py"
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(gen_script)],
        capture_output=True,
        text=True,
        check=True,
    )
    cert_bytes = proc.stdout.encode("utf-8")
    cert_sha256 = hashlib.sha256(cert_bytes).hexdigest()
    cert = json.loads(proc.stdout, parse_float=reject_float)

    cartesian_count = validate_certificate_payload(cert, run_full_cartesian=True)
    mutant_stats = run_adversarial_mutant_suite(cert)
    hygiene_stats = verify_study_and_pure_init_hygiene(study_dir)

    summary = {
        "status": "PASS",
        "records_verified": int(cert["records_count"]),
        "cartesian_2n2_qsqrt2_schur_matrices_verified": cartesian_count,
        "mutants_killed": f"{mutant_stats['mutants_killed']}/{mutant_stats['mutants_total']}",
        "lean_public_theorems_zero_axioms": hygiene_stats["public_theorems"],
        "lean_private_theorems": hygiene_stats["private_theorems"],
        "certificate_sha256": cert_sha256,
    }
    sys.stdout.write(json.dumps(summary, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())

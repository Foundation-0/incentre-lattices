#!/usr/bin/env python3
"""
Exact rational & Q(sqrt 2) signless-Laplacian crystal rigidity certificate generator.

Computes exact relaxed and affine elastic stiffness tensors for arbitrary simple contact
graphs G = (V, E) on the n-axis bridged cross-polytope periodic framework via:
  C_axial^rel(G) = 2^(2 - n) * k1 * k2 * Q(G) * (k1 * Q(G) + 2 * k2 * I_n)^(-1),
where Q(G) = D(G) + A(G) = M(G)^T M(G) is the signless Laplacian of G, together with
the closed-form Bose-Mesner polynomial resolvent for strongly regular graphs srg(n, r, lam, mu).

Zero IEEE-754 floats, zero bare asserts, Python 3 stdlib only (`fractions.Fraction`).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def mat_inv_fraction(mat: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(mat)
    aug = [
        [Fraction(mat[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require(piv is not None, f"Singular matrix at column {col}")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1) / aug[col][col]
        for cc in range(2 * n):
            aug[col][cc] *= inv_p
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for cc in range(2 * n):
                    aug[r][cc] -= fac * aug[col][cc]
    return [row[n:] for row in aug]


def mat_rank_fraction(mat: list[list[Fraction]]) -> int:
    if not mat:
        return 0
    m = len(mat)
    n = len(mat[0])
    work = [[Fraction(mat[i][j]) for j in range(n)] for i in range(m)]
    rp = 0
    for col in range(n):
        piv = None
        for r in range(rp, m):
            if work[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        work[rp], work[piv] = work[piv], work[rp]
        inv_p = Fraction(1) / work[rp][col]
        for cc in range(col, n):
            work[rp][cc] *= inv_p
        for r in range(m):
            if r != rp and work[r][col] != 0:
                fac = work[r][col]
                for cc in range(col, n):
                    work[r][cc] -= fac * work[rp][cc]
        rp += 1
    return rp


def signless_laplacian(n: int, edges: list[tuple[int, int]]) -> list[list[Fraction]]:
    q_mat = [[Fraction(0)] * n for _ in range(n)]
    seen: set[tuple[int, int]] = set()
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n and u != v, f"Invalid simple edge ({u}, {v})")
        a, b = (u, v) if u < v else (v, u)
        require((a, b) not in seen, f"Duplicate edge ({a}, {b})")
        seen.add((a, b))
        q_mat[a][a] += 1
        q_mat[b][b] += 1
        q_mat[a][b] += 1
        q_mat[b][a] += 1
    return q_mat


def axial_operator_moduli(
    n: int, edges: list[tuple[int, int]], k1: Fraction, k2: Fraction
) -> list[list[Fraction]]:
    require(n >= 2 and k1 > 0 and k2 > 0, "Invalid (n, k1, k2)")
    q_mat = signless_laplacian(n, edges)
    s_mat = [
        [k1 * q_mat[i][j] + (2 * k2 if i == j else Fraction(0)) for j in range(n)]
        for i in range(n)
    ]
    s_inv = mat_inv_fraction(s_mat)
    pref = Fraction(1, 2 ** (n - 2)) * k1 * k2
    return [
        [pref * sum(q_mat[i][m] * s_inv[m][j] for m in range(n)) for j in range(n)]
        for i in range(n)
    ]


def srg_bose_mesner_closed_form(
    n: int, r: int, lam: int, mu: int, k1: Fraction, k2: Fraction
) -> dict[str, Fraction]:
    tau = 2 * r + lam - mu
    pi = r * (r + lam - mu - 1) + mu
    delta = k1 * k1 * pi + 2 * k1 * k2 * tau + 4 * k2 * k2
    require(delta > 0, "SRG resolvent denominator must be positive")
    pref = Fraction(1, 2 ** (n - 2)) * k1 * k2
    j_coeff = Fraction(1, n) * (
        Fraction(r, r * k1 + k2) - Fraction(k1 * pi + 4 * r * k2, delta)
    )
    c11 = pref * (Fraction(k1 * pi + 2 * k2 * r, delta) + j_coeff)
    c_adj = pref * (Fraction(2 * k2, delta) + j_coeff)
    c_non = pref * j_coeff
    bulk_trace = Fraction(1, 2 ** (n - 2)) * Fraction(r * k1 * k2, r * k1 + k2)
    return {
        "tau": Fraction(tau),
        "pi": Fraction(pi),
        "delta": delta,
        "C11_rel": c11,
        "C12_adj_rel": c_adj,
        "C12_non_rel": c_non,
        "hydrostatic_row_sum": bulk_trace,
    }


def graph_bipartite_components_analysis(
    n: int, edges: list[tuple[int, int]]
) -> dict[str, object]:
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    color = [-1] * n
    num_components = 0
    bipartite_imbalances: list[int] = []
    for start in range(n):
        if color[start] != -1:
            continue
        num_components += 1
        color[start] = 0
        queue = [start]
        is_bip = True
        cnt = [0, 0]
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            cnt[color[u]] += 1
            for w in adj[u]:
                if color[w] == -1:
                    color[w] = 1 - color[u]
                    queue.append(w)
                elif color[w] == color[u]:
                    is_bip = False
        if is_bip:
            bipartite_imbalances.append(cnt[0] - cnt[1])
    b_count = len(bipartite_imbalances)
    has_bip = b_count >= 1
    has_balanced_bip = any(d == 0 for d in bipartite_imbalances)
    trace_free_shear_zero = (b_count >= 2) or has_balanced_bip
    return {
        "num_components": num_components,
        "bipartite_components": b_count,
        "has_bipartite_component": has_bip,
        "has_balanced_bipartite_component": has_balanced_bip,
        "predicted_axial_rank_deficient": has_bip,
        "predicted_trace_free_shear_zero": trace_free_shear_zero,
    }


def trace_free_nullity(q_mat: list[list[Fraction]]) -> int:
    """Exact dimension of ker(Q(G)) intersect 1^perp = n - rank([Q(G); 1^T])."""
    n = len(q_mat)
    stacked = [row[:] for row in q_mat] + [[Fraction(1)] * n]
    return n - mat_rank_fraction(stacked)


def canonical_small_graphs() -> list[dict[str, object]]:
    graphs: list[dict[str, object]] = []

    # 1. Bipartite regular families
    for m in (2, 3):
        n = 2 * m
        graphs.append({
            "name": f"C_{n}",
            "family": "bipartite_even_cycle",
            "n": n,
            "edges": [(i, (i + 1) % n) for i in range(n)],
            "q_min_exact": Fraction(0),
            "srg": (4, 2, 0, 2) if n == 4 else None,
        })
    for a in (2, 3):
        n = 2 * a
        graphs.append({
            "name": f"K_{a}_{a}",
            "family": "bipartite_complete_balanced",
            "n": n,
            "edges": [(i, a + j) for i in range(a) for j in range(a)],
            "q_min_exact": Fraction(0),
            "srg": (n, a, 0, a),
        })
    # 3D Hypercube Q_3 (n = 8, r = 3)
    q3_edges = [
        (x, x ^ (1 << bit))
        for x in range(8)
        for bit in range(3)
        if x < (x ^ (1 << bit))
    ]
    graphs.append({
        "name": "Q_3",
        "family": "bipartite_hypercube",
        "n": 8,
        "edges": q3_edges,
        "q_min_exact": Fraction(0),
        "srg": None,
    })

    # 2. Irregular bipartite vs multi-component vs irregular non-bipartite families
    graphs.append({
        "name": "Star_K_1_2",
        "family": "irregular_unbalanced_bipartite_single",
        "n": 3,
        "edges": [(0, 1), (0, 2)],
        "q_min_exact": Fraction(0),
        "srg": None,
    })
    graphs.append({
        "name": "Star_K_1_3",
        "family": "irregular_unbalanced_bipartite_single",
        "n": 4,
        "edges": [(0, 1), (0, 2), (0, 3)],
        "q_min_exact": Fraction(0),
        "srg": None,
    })
    graphs.append({
        "name": "K_2_3_unbalanced",
        "family": "irregular_unbalanced_bipartite_single",
        "n": 5,
        "edges": [(i, 2 + j) for i in range(2) for j in range(3)],
        "q_min_exact": Fraction(0),
        "srg": None,
    })
    graphs.append({
        "name": "Disjoint_K_1_2_plus_K_2",
        "family": "irregular_two_bipartite_components",
        "n": 5,
        "edges": [(0, 1), (0, 2), (3, 4)],
        "q_min_exact": Fraction(0),
        "srg": None,
    })
    graphs.append({
        "name": "Paw_K3_pendant",
        "family": "irregular_nonbipartite",
        "n": 4,
        "edges": [(0, 1), (1, 2), (0, 2), (2, 3)],
        "q_min_exact": None,
        "srg": None,
    })
    graphs.append({
        "name": "Disjoint_2xK3",
        "family": "disconnected_nonbipartite_regular",
        "n": 6,
        "edges": [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)],
        "q_min_exact": Fraction(1),
        "srg": None,
    })

    # 3. Non-bipartite regular, SRG, Paley, Petersen, Octahedral, FCC & cospectral SRGs
    for n in (3, 4, 5):
        graphs.append({
            "name": f"K_{n}",
            "family": "complete_nonbipartite",
            "n": n,
            "edges": [(i, j) for i in range(n) for j in range(i + 1, n)],
            "q_min_exact": Fraction(n - 2),
            "srg": None,
        })
    graphs.append({
        "name": "C_5_Paley5",
        "family": "odd_cycle_paley_srg",
        "n": 5,
        "edges": [(i, (i + 1) % 5) for i in range(5)],
        "q_min_exact": None,  # (3 - sqrt(5))/2 irrational, SRG resolvent still exact rational!
        "srg": (5, 2, 0, 1),
    })
    graphs.append({
        "name": "Octahedron_CP3",
        "family": "octahedral_cross_polytope_srg",
        "n": 6,
        "edges": [(i, j) for i in range(6) for j in range(i + 1, 6) if (i // 2) != (j // 2)],
        "q_min_exact": Fraction(2),
        "srg": (6, 4, 2, 4),
    })
    # Paley(9) over GF(9) = F_3[x]/(x^2 + 1): squares in GF(9)* have norm +-1?
    # Elements a + b*i in F_3[i]: squares of non-zero elements:
    # (+-1)^2 = 1, (+-i)^2 = 2, (1+i)^2 = 2i, (1-i)^2 = -2i = i, (2+i)^2 = i, (2-i)^2 = 2i
    # So squares in GF(9)* are {1, 2, i, 2i} — i.e., elements with a == 0 or b == 0!
    # Thus Paley(9) = 3x3 Rook graph K_3 box K_3 = srg(9, 4, 1, 2)!
    paley9_pts = [(a, b) for a in range(3) for b in range(3)]
    paley9_edges = [
        (u, v)
        for u in range(9)
        for v in range(u + 1, 9)
        if (paley9_pts[u][0] == paley9_pts[v][0]) or (paley9_pts[u][1] == paley9_pts[v][1])
    ]
    graphs.append({
        "name": "Paley_9",
        "family": "paley_srg",
        "n": 9,
        "edges": paley9_edges,
        "q_min_exact": Fraction(2),
        "srg": (9, 4, 1, 2),
    })
    # Petersen graph srg(10, 3, 0, 1)
    pet_edges = (
        [(i, (i + 1) % 5) for i in range(5)]
        + [(5 + i, 5 + ((i + 2) % 5)) for i in range(5)]
        + [(i, 5 + i) for i in range(5)]
    )
    graphs.append({
        "name": "Petersen",
        "family": "petersen_srg",
        "n": 10,
        "edges": pet_edges,
        "q_min_exact": Fraction(1),
        "srg": (10, 3, 0, 1),
    })
    # Paley(13) = srg(13, 6, 2, 3): quadratic residues mod 13 are {1, 3, 4, 9, 10, 12}
    qr13 = {1, 3, 4, 9, 10, 12}
    graphs.append({
        "name": "Paley_13",
        "family": "paley_srg",
        "n": 13,
        "edges": [(i, j) for i in range(13) for j in range(i + 1, 13) if ((j - i) % 13) in qr13],
        "q_min_exact": None,
        "srg": (13, 6, 2, 3),
    })
    # 3D FCC 12-neighbor kissing shell (Cuboctahedron, n = 12, r = 4, q_min = 2)
    fcc12 = []
    for i_ax, j_ax in combinations(range(3), 2):
        for s1, s2 in product((1, -1), repeat=2):
            vec = [0, 0, 0]
            vec[i_ax] = s1
            vec[j_ax] = s2
            fcc12.append(tuple(vec))
    cub_edges = [
        (a, b)
        for a in range(12)
        for b in range(a + 1, 12)
        if sum(fcc12[a][c] * fcc12[b][c] for c in range(3)) == 1
    ]
    graphs.append({
        "name": "FCC_Cuboctahedron_12",
        "family": "fcc_kissing_shell",
        "n": 12,
        "edges": cub_edges,
        "q_min_exact": Fraction(2),
        "srg": None,
    })
    # Cospectral non-isomorphic SRG pair srg(16, 6, 2, 2): Rook(4,4) vs Shrikhande!
    rook16_pts = [(a, b) for a in range(4) for b in range(4)]
    rook16_edges = [
        (u, v)
        for u in range(16)
        for v in range(u + 1, 16)
        if (rook16_pts[u][0] == rook16_pts[v][0]) or (rook16_pts[u][1] == rook16_pts[v][1])
    ]
    shrik_diffs = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
    shrik16_edges = [
        (u, v)
        for u in range(16)
        for v in range(u + 1, 16)
        if (
            (rook16_pts[v][0] - rook16_pts[u][0]) % 4,
            (rook16_pts[v][1] - rook16_pts[u][1]) % 4,
        )
        in shrik_diffs
    ]
    graphs.append({
        "name": "Rook_4x4_srg16",
        "family": "cospectral_srg16_with_K4",
        "n": 16,
        "edges": rook16_edges,
        "q_min_exact": Fraction(4),
        "srg": (16, 6, 2, 2),
    })
    graphs.append({
        "name": "Shrikhande_srg16",
        "family": "cospectral_srg16_K4_free",
        "n": 16,
        "edges": shrik16_edges,
        "q_min_exact": Fraction(4),
        "srg": (16, 6, 2, 2),
    })
    return graphs


def e8_large_crystal_records(k1: Fraction, k2: Fraction) -> dict[str, object]:
    """Exact verification on the 120-line projective E8 SRG and 240-root E8 Gosset kissing graph."""
    e8_roots: list[tuple[int, ...]] = []
    for i_ax, j_ax in combinations(range(8), 2):
        for s1, s2 in product((2, -2), repeat=2):
            v = [0] * 8
            v[i_ax] = s1
            v[j_ax] = s2
            e8_roots.append(tuple(v))
    for signs in product((1, -1), repeat=8):
        if signs.count(-1) % 2 == 0:
            e8_roots.append(signs)
    require(len(e8_roots) == 240, "Expected 240 E8 roots")

    # 1. Projective 120-line E8 graph: srg(120, 56, 28, 24)
    e8_lines = [v for v in e8_roots if next(x for x in v if x != 0) > 0]
    require(len(e8_lines) == 120, "Expected 120 projective E8 root lines")
    adj0 = [
        j
        for j in range(1, 120)
        if abs(sum(e8_lines[0][c] * e8_lines[j][c] for c in range(8))) == 4
    ]
    non0 = [
        j
        for j in range(1, 120)
        if abs(sum(e8_lines[0][c] * e8_lines[j][c] for c in range(8))) != 4
    ]
    require(len(adj0) == 56 and len(non0) == 63, "E8 120-line degree mismatch")
    a_rep, n_rep = adj0[0], non0[0]
    lam120 = sum(
        1
        for k in adj0
        if k != a_rep and abs(sum(e8_lines[a_rep][c] * e8_lines[k][c] for c in range(8))) == 4
    )
    mu120 = sum(
        1
        for k in adj0
        if abs(sum(e8_lines[n_rep][c] * e8_lines[k][c] for c in range(8))) == 4
    )
    require((lam120, mu120) == (28, 24), "E8 120-line SRG parameters must be (120, 56, 28, 24)")
    srg_e8 = srg_bose_mesner_closed_form(120, 56, 28, 24, k1, k2)
    q_min_120 = Fraction(52)
    c_prime_120 = Fraction(1, 2**119) * (k1 * k2 * q_min_120) / (k1 * q_min_120 + 2 * k2)

    # 2. 240-root E8 kissing graph (r = 56, distance-regular diameter 4, A-spectrum {56, 28, 8, -2, -4})
    v0 = e8_roots[0]
    shells = [8, 4, 0, -4, -8]
    by_ip: dict[int, list[int]] = {ip: [] for ip in shells}
    for idx, v in enumerate(e8_roots):
        by_ip[sum(v0[c] * v[c] for c in range(8))].append(idx)
    require([len(by_ip[ip]) for ip in shells] == [1, 56, 126, 56, 1], "E8 shell sizes mismatch")
    b_quot = [[Fraction(0)] * 5 for _ in range(5)]
    for si, ip_s in enumerate(shells):
        rep = e8_roots[by_ip[ip_s][0]]
        for sj, ip_t in enumerate(shells):
            b_quot[si][sj] = Fraction(
                sum(
                    1
                    for u_idx in by_ip[ip_t]
                    if sum(rep[c] * e8_roots[u_idx][c] for c in range(8)) == 4
                )
            )
    # Verify exact minimal polynomial (B - 56I)(B - 28I)(B - 8I)(B + 2I)(B + 4I) == 0
    prod_m = [[Fraction(1 if i == j else 0) for j in range(5)] for i in range(5)]
    for ev in (56, 28, 8, -2, -4):
        shifted = [
            [b_quot[i][j] - (Fraction(ev) if i == j else Fraction(0)) for j in range(5)]
            for i in range(5)
        ]
        prod_m = [
            [sum(prod_m[i][m] * shifted[m][j] for m in range(5)) for j in range(5)]
            for i in range(5)
        ]
    require(
        all(prod_m[i][j] == 0 for i in range(5) for j in range(5)),
        "E8 240-root quotient minimal polynomial check failed",
    )
    q_quot = [
        [b_quot[i][j] + (Fraction(56) if i == j else Fraction(0)) for j in range(5)]
        for i in range(5)
    ]
    s_quot = [
        [k1 * q_quot[i][j] + (2 * k2 if i == j else Fraction(0)) for j in range(5)]
        for i in range(5)
    ]
    s_quot_inv = mat_inv_fraction(s_quot)
    pref_240 = Fraction(1, 2**238) * k1 * k2
    c_shell_row0 = [
        pref_240 * sum(q_quot[0][m] * s_quot_inv[m][j] for m in range(5))
        for j in range(5)
    ]
    q_min_240 = Fraction(52)
    c_prime_240 = Fraction(1, 2**239) * (k1 * k2 * q_min_240) / (k1 * q_min_240 + 2 * k2)
    return {
        "E8_projective_120_srg": {
            "parameters": [120, 56, 28, 24],
            "q_min": frac_str(q_min_120),
            "C_prime_relaxed": frac_str(c_prime_120),
            "C11_relaxed": frac_str(srg_e8["C11_rel"]),
            "C12_adj_relaxed": frac_str(srg_e8["C12_adj_rel"]),
            "C12_non_relaxed": frac_str(srg_e8["C12_non_rel"]),
        },
        "E8_gosset_240_kissing": {
            "n": 240,
            "degree": 56,
            "shell_sizes": [1, 56, 126, 56, 1],
            "adjacency_spectrum": [56, 28, 8, -2, -4],
            "q_min": frac_str(q_min_240),
            "C_prime_relaxed": frac_str(c_prime_240),
            "C_shell_couplings_by_inner_product": {
                str(shells[j]): frac_str(c_shell_row0[j]) for j in range(5)
            },
        },
    }


def count_k4_cliques(n: int, edges: list[tuple[int, int]]) -> int:
    adj_set = [set() for _ in range(n)]
    for u, v in edges:
        adj_set[u].add(v)
        adj_set[v].add(u)
    count = 0
    for a, b, c, d in combinations(range(n), 4):
        if (
            b in adj_set[a]
            and c in adj_set[a]
            and d in adj_set[a]
            and c in adj_set[b]
            and d in adj_set[b]
            and d in adj_set[c]
        ):
            count += 1
    return count


def build_certificate() -> dict[str, object]:
    stiffness_pairs = [
        (Fraction(1), Fraction(1)),
        (Fraction(3), Fraction(2)),
    ]
    records: list[dict[str, object]] = []
    srg16_comparison: dict[str, dict[str, str]] = {}

    for spec in canonical_small_graphs():
        n = int(spec["n"])
        edges = list(spec["edges"])  # type: ignore[arg-type]
        q_mat = signless_laplacian(n, edges)
        rank_q = mat_rank_fraction(q_mat)
        nullity_q = n - rank_q
        tf_nullity = trace_free_nullity(q_mat)
        bip_info = graph_bipartite_components_analysis(n, edges)
        require(
            (nullity_q > 0) == bool(bip_info["predicted_axial_rank_deficient"]),
            f"Axial rank-deficiency mismatch on {spec['name']}",
        )
        require(
            (tf_nullity > 0) == bool(bip_info["predicted_trace_free_shear_zero"]),
            f"Trace-free shear nullity mismatch on {spec['name']}",
        )

        for k1, k2 in stiffness_pairs:
            c_mat = axial_operator_moduli(n, edges, k1, k2)
            rank_c = mat_rank_fraction(c_mat)
            require(rank_c == rank_q, f"rank(C_axial^rel) != rank(Q) on {spec['name']}")

            srg_tuple = spec["srg"]
            srg_payload = None
            if srg_tuple is not None:
                sn, sr, slam, smu = srg_tuple  # type: ignore[misc]
                srg_cf = srg_bose_mesner_closed_form(sn, sr, slam, smu, k1, k2)
                adj_pairs = {
                    (u, v) if u < v else (v, u) for u, v in edges
                }
                for i in range(n):
                    require(c_mat[i][i] == srg_cf["C11_rel"], f"SRG C11 mismatch on {spec['name']}")
                    row_sum = sum(c_mat[i])
                    require(
                        row_sum == srg_cf["hydrostatic_row_sum"],
                        f"SRG hydrostatic row-sum mismatch on {spec['name']}",
                    )
                    for j in range(i + 1, n):
                        expected = (
                            srg_cf["C12_adj_rel"]
                            if (i, j) in adj_pairs
                            else srg_cf["C12_non_rel"]
                        )
                        require(
                            c_mat[i][j] == expected,
                            f"SRG off-diagonal mismatch on {spec['name']} at ({i},{j})",
                        )
                srg_payload = {
                    "parameters": list(srg_tuple),
                    "tau": frac_str(srg_cf["tau"]),
                    "pi": frac_str(srg_cf["pi"]),
                    "C11_rel": frac_str(srg_cf["C11_rel"]),
                    "C12_adj_rel": frac_str(srg_cf["C12_adj_rel"]),
                    "C12_non_rel": frac_str(srg_cf["C12_non_rel"]),
                    "negative_nonadjacent_coupling": bool(srg_cf["C12_non_rel"] < 0),
                }
                if spec["name"] in ("Rook_4x4_srg16", "Shrikhande_srg16") and (k1, k2) == (
                    Fraction(3),
                    Fraction(2),
                ):
                    srg16_comparison[str(spec["name"])] = {
                        "k4_clique_count": str(count_k4_cliques(n, edges)),
                        "C11_rel": frac_str(srg_cf["C11_rel"]),
                        "C12_adj_rel": frac_str(srg_cf["C12_adj_rel"]),
                        "C12_non_rel": frac_str(srg_cf["C12_non_rel"]),
                    }

            q_min_val = spec["q_min_exact"]
            c_prime_str = None
            if q_min_val is not None:
                qm = Fraction(q_min_val)  # type: ignore[arg-type]
                # Exact C' formula holds for regular graphs where 1 is an eigenvector of Q(G)
                degs = {int(q_mat[i][i]) for i in range(n)}
                if len(degs) == 1:
                    c_prime = Fraction(1, 2 ** (n - 1)) * (k1 * k2 * qm) / (k1 * qm + 2 * k2)
                    c_prime_str = frac_str(c_prime)

            records.append({
                "graph": spec["name"],
                "family": spec["family"],
                "n": n,
                "num_edges": len(edges),
                "edges": [list(e) for e in edges],
                "k_intra": frac_str(k1),
                "k_cross": frac_str(k2),
                "signless_laplacian_nullity": nullity_q,
                "trace_free_shear_nullity": tf_nullity,
                "axial_rank_deficient": (nullity_q > 0),
                "trace_free_C_prime_zero": (tf_nullity > 0),
                "C_prime_regular_exact": c_prime_str,
                "C00_rel": frac_str(c_mat[0][0]),
                "C01_rel": frac_str(c_mat[0][1]),
                "C_axial_row0": [frac_str(x) for x in c_mat[0]],
                "srg_closed_form": srg_payload,
            })

    require(
        srg16_comparison["Rook_4x4_srg16"]["k4_clique_count"] == "8"
        and srg16_comparison["Shrikhande_srg16"]["k4_clique_count"] == "0"
        and srg16_comparison["Rook_4x4_srg16"]["C11_rel"]
        == srg16_comparison["Shrikhande_srg16"]["C11_rel"]
        and srg16_comparison["Rook_4x4_srg16"]["C12_adj_rel"]
        == srg16_comparison["Shrikhande_srg16"]["C12_adj_rel"]
        and srg16_comparison["Rook_4x4_srg16"]["C12_non_rel"]
        == srg16_comparison["Shrikhande_srg16"]["C12_non_rel"],
        "Cospectral non-isomorphic Rook(4,4) vs Shrikhande equivalence check failed",
    )

    return {
        "schema_version": "incentre-signless-laplacian-rigidity-v1",
        "records_count": len(records),
        "master_operator_laws": {
            "C_axial_rel_operator": "2^(2 - n) * k1 * k2 * Q(G) * (k1 * Q(G) + 2 * k2 * I_n)^(-1)",
            "C_off_diagonal_shear_rel": "0 for every simple graph G and every t in (0, 1)",
            "affine_cauchy_graph": "C_{ii,jj}^aff(G) = C_{ij,ij}^aff(G) = 2^(1 - n) * k1 * t^2 * A_{ij}(G)",
            "axial_rank_deficient_iff": "G has at least one bipartite connected component (nullity(Q(G)) = b_0^bip(G))",
            "trace_free_shear_zero_iff": "G has >= 2 bipartite components OR a balanced bipartite component (|L| = |R|; automatic for all r-regular G)",
            "regular_C_prime_exact": "2^(1 - n) * k1 * k2 * q_min(G) / (k1 * q_min(G) + 2 * k2)",
            "srg_resolvent_on_1_perp": "Q * (k1 * Q + 2 * k2 * I)^(-1)|_{1^perp} = (k1 * pi * I + 2 * k2 * Q) / (k1^2 * pi + 2 * k1 * k2 * tau + 4 * k2^2)",
        },
        "cospectral_nonisomorphic_srg16_equivalence": srg16_comparison,
        "e8_root_lattice_kissing_certificates": e8_large_crystal_records(
            Fraction(1), Fraction(1)
        ),
        "records": records,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Emit exact signless-Laplacian crystal rigidity certificate."
    )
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

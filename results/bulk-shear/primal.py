#!/usr/bin/env python3
"""Exact displacement minimization. Rebuild periodic cells from integer gains.

k = A/L in common units. Set E=1 and divide stiffness by E*rho.
Strain vector (xx,yy,zz,2yz,2xz,2xy). No data from the dual solver.
"""
from dataclasses import dataclass
from itertools import combinations, product
from math import prod
import json
import sys

import sympy as s

Q, M = s.Rational, s.Matrix
ZERO = (0, 0, 0)
AX = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
FCC = M([[0, 1, 1], [1, 0, 1], [1, 1, 0]])  # columns
HYDRO = M([1, 1, 1, 0, 0, 0])
DEV = M([[1, 0, -1, 0, 0, 0], [0, 1, -1, 0, 0, 0],
         [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]).T


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


@dataclass
class Cell:
    B: M
    sites: list
    edges: list   # (tail, head, integer gain, k) once per undirected orbit

    def vector(self, edge):
        i, j, g, _ = edge
        return M(self.sites[j]) - M(self.sites[i]) + self.B * M(g)

    def serialize(self):
        return {"period_columns": self.B.T.tolist(), "sites_cartesian": self.sites,
                "bars_tail_head_gain_k": self.edges}


def split_family(n):
    """Iterate a split inside nested simplices. n=1 is FCC. n=2 is 'nine'."""
    require(type(n) is int and n >= 1, "positive site count required")
    sites = [ZERO]
    # Physical vertex = (orbit, period gain), including copies of orbit zero.
    vertices = [(0, g) for g in [ZERO] + AX]
    bars = {(i, j): Q(1, 4) for i, j in combinations(range(4), 2)}
    simplex = list(range(4))

    def pos(v):
        orbit, g = vertices[v]
        return M(sites[orbit]) + FCC * M(g)

    for step in range(1, n):
        old = list(combinations(sorted(simplex), 2))
        # First split is fixed. Thereafter emphasize a cheapest edge.
        target = (2, 3) if step == 1 else min(old, key=bars.get)
        w = {v: Q(2 if v in target else 1, 6) for v in simplex}
        center = sum((w[v] * pos(v) for v in simplex), s.zeros(3, 1))
        H = bars[target] / prod(w[v] for v in target)
        for i, j in old:
            bars[i, j] -= H * w[i] * w[j]
            require(bars[i, j] == 0 if (i, j) == target else bars[i, j] > 0,
                    "split removed wrong number of edges")
        del bars[target]
        idx = len(vertices)
        sites.append(tuple(center))
        vertices.append((step, ZERO))
        for v in simplex:
            bars[v, idx] = H * w[v]
        simplex.remove(target[1])
        simplex.append(idx)

    edges = []
    for (i, j), k in bars.items():
        a, g = vertices[i]
        b, h = vertices[j]
        edges.append((a, b, tuple(M(h) - M(g)), k))
    return Cell(FCC, sites, edges)


def cube():
    bars = [(0, 0, e, 1) for e in AX]
    for sig in product((-1, 1), repeat=3):
        g = tuple((x+1)//2 for x in sig)
        bars.append((1, 0, g, 1 + Q(prod(sig), 2)))
    return Cell(s.eye(3), [ZERO, (Q(1, 2),)*3], bars)


def fcc_stars():
    cell = split_family(1)
    cell.edges = [(a, b, g, 2) for a, b, g, k in cell.edges]
    cell.sites.extend([AX[0], (Q(1, 2),)*3, (-Q(1, 2),)*3])
    for e in AX:
        for j in (-1, 1):
            g = FCC.inv() * (j*M(e) - M(AX[0]))
            cell.edges.append((0, 1, tuple(g), 1))
    for node, sign in [(2, 1), (3, -1)]:
        for e in [ZERO] + AX:
            cell.edges.append((node, 0, tuple(sign*M(e)), Q(5, 3)))
    return cell


def matrices(cell):
    """Rows measure length times extension. D = diag(k/L^2)."""
    n, m = len(cell.sites), len(cell.edges)
    require(cell.B.det() != 0, "degenerate periods")
    coords = [cell.B.inv()*M(x) for x in cell.sites]
    for x, y in combinations(coords, 2):
        require(not all(t.is_integer for t in x-y), "duplicate site orbit")
    U, F, D = s.zeros(m, 3*n), s.zeros(m, 6), s.zeros(m)
    fabric, seen = s.zeros(3), set()
    for row, edge in enumerate(cell.edges):
        i, j, g, k = edge
        require(0 <= i < n and 0 <= j < n and len(g) == 3, "invalid incidence")
        require(all(s.sympify(v).is_integer for v in g), "nonintegral gain")
        key = (i, j, tuple(g))
        reverse = (j, i, tuple(-v for v in g))
        require(key not in seen and reverse not in seen, "duplicate bar")
        seen.add(key)
        r = cell.vector(edge)
        l2 = r.dot(r)
        require(k > 0 and l2 > 0, "invalid spring or length")
        D[row, row] = k/l2
        fabric += k*r*r.T
        for site, sign in [(i, -1), (j, 1)]:
            for t in range(3):
                U[row, 3*site+t] += sign*r[t]
        x, y, z = r
        F[row, :] = M([[x*x, y*y, z*z, y*z, x*z, x*y]])
    return U, F, D, fabric


def analyze(cell):
    U, F, D, fabric = matrices(cell)
    total = s.trace(fabric)
    require(U.T*D*F*HYDRO == s.zeros(U.cols, 1), "affine dilation unbalanced")
    require(fabric == total*s.eye(3)/3, "hydrostatic coupling")
    # Fix ONLY translations. No pseudo-inverse, no hidden pinning of soft modes.
    R = U[:, 3:]
    require(R.rank() == U.cols-3, "extra Gamma mode")
    V = -(R.T*D*R).inv() * R.T*D*F
    relaxed = F + R*V
    require(R.T*D*relaxed == s.zeros(R.cols, 6), "nonstationary corrector")
    C = relaxed.T*D*relaxed/total
    require(C*HYDRO == HYDRO/3 and V*HYDRO == s.zeros(R.cols, 1), "bulk test")
    H = DEV.T*C*DEV
    minors = [H[:i, :i].det() for i in range(1, 6)]
    require(all(x > 0 for x in minors), "trace-free mechanism")
    require(R.row_join(F).rank() == R.cols+6, "full strain rank")
    Dkel = s.diag(1, 1, 1, *([s.sqrt(2)]*3))
    kelvin = Dkel*C*Dkel
    spectrum = kelvin.eigenvals()
    require(spectrum.get(Q(1, 3), 0) >= 1, "missing bulk eigenvalue")
    spectrum[Q(1, 3)] -= 1
    return C, {"V": abs(cell.B.det()), "sum_A_L": total,
               "Gamma_rank": R.cols, "Gamma_nullity": 3,
               "self_stresses": U.rows-R.cols,
               "bulk": (HYDRO.T*C*HYDRO)[0]/9, "deviatoric_minors": minors,
               "Kelvin_deviatoric_eigenvalues": {str(k): v for k, v in spectrum.items() if v},
               "C_normalized": C.tolist(), "relative_joint_corrector": V.tolist()}


def emit():
    cases = {"nine": split_family(2), "cube": cube(), "fcc_stars": fcc_stars(),
             "octet": split_family(1)}
    record = {}
    for name, cell in cases.items():
        C, info = analyze(cell)
        record[name] = {**cell.serialize(), **info}
        require(info["bulk"] == Q(1, 9), "unexpected bulk")
        if name == "nine":
            require(info["Gamma_rank"] == 3 and info["self_stresses"] == 6,
                    "minimum-count test")
            require(len(cell.edges) == 9 and info["sum_A_L"] == 3, "budget")
            require(M(info["relative_joint_corrector"]).rank() > 0, "affine-only")
        if name in ("cube", "fcc_stars"):
            g = Q(1, 18 if name == "cube" else 20)
            require(info["Kelvin_deviatoric_eigenvalues"] == {str(2*g): 5},
                    "unexpected shear spectrum")
        if name == "octet":
            require(C[3, 3] == Q(1, 12) and C[0, 0]-C[0, 1] == Q(1, 12),
                    "octet check")
    def encode(obj):
        return int(obj) if isinstance(obj, s.Integer) else str(obj)

    print(json.dumps(record, indent=2, default=encode, sort_keys=True))


if __name__ == "__main__":
    try:
        emit()
    except ValueError as exc:
        sys.exit(f"REJECT: {exc}")

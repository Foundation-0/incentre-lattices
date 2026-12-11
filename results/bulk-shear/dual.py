#!/usr/bin/env python3
"""Independent exact dual calculation for three fixed 3D periodic cells.

Only the Python standard library is needed. No imports from the primal checker,
no numerical tolerances, no fitted inputs and no assert-based validation.
Vectors of macroscopic strain use (xx, yy, zz, 2yz, 2xz, 2xy).
All checks here are at Gamma (one-cell-periodic displacements).
"""
import argparse
from fractions import Fraction as Q
from itertools import product
from math import prod
import sys


class Rejected(Exception):
    pass


def require(ok, message):
    if not ok:
        raise Rejected(message)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def transpose(a):
    return list(zip(*a, strict=True))


def multiply(a, b):
    cols = transpose(b)
    return [[dot(row, col) for col in cols] for row in a]


def rref(rows, width):
    """Exact row reduction with pivots restricted to the first width columns."""
    a = [list(map(Q, row)) for row in rows]
    pivots = []
    for j in range(width):
        r = len(pivots)
        p = next((k for k in range(r, len(a)) if a[k][j]), None)
        if p is None:
            continue
        a[p], a[r] = a[r], a[p]
        a[r] = [x / a[r][j] for x in a[r]]
        for i, row in enumerate(a):
            if i != r and row[j]:
                a[i] = [x - row[j] * y for x, y in zip(row, a[r], strict=True)]
        pivots.append(j)
    return a, pivots


def stresses(rt):
    m = len(rt[0])
    a, pivots = rref(rt, m)
    basis = []
    for j in range(m):
        if j in pivots:
            continue
        s = [Q(0)] * m
        s[j] = Q(1)
        for i, p in enumerate(pivots):
            s[p] = -a[i][j]
        require(all(dot(row, s) == 0 for row in rt), "self-stress residual")
        basis.append(s)
    return basis, len(pivots)


def positive_pivots(a):
    """Symmetric elimination without pivoting, testing a positive quadratic form."""
    require(a == [list(row) for row in transpose(a)], "asymmetric quadratic form")
    pivots = []
    while a:
        p = a[0][0]
        require(p > 0, "nonpositive deviatoric stiffness")
        pivots.append(p)
        a = [[row[j] - row[0] * a[0][j] / p for j in range(1, len(a))]
             for row in a[1:]]
    return pivots


# A bar is (tail orbit, head orbit, Cartesian vector, volume A*L).
# At Gamma the vector, not a specific choice of representatives, enters R and F.
AXES = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
HALF = (Q(1, 2),) * 3
SIGNS = (-1, 1)


def nine(defect=None):
    sites = [(0, 0, 0), (Q(2, 3), Q(1, 2), Q(1, 2))]
    bars = []
    # Even corners of the unit cube, weighted by the x coordinate.
    for corner in product((0, 1), repeat=3):
        if sum(corner) % 2 == 0:
            d = tuple(corner[i] - sites[1][i] for i in range(3))
            k = Q(3, 8) * (1 + corner[0])
            bars.append((1, 0, d, k * dot(d, d)))
    # Four x-containing face diagonals and only the positive yz diagonal.
    for sign in SIGNS:
        for d in ((1, sign, 0), (1, 0, sign)):
            bars.append((0, 0, d, Q(1, 8) * dot(d, d)))
    if defect != "drop":
        bars.append((0, 0, (0, 1, 1), Q(3, 16) * 2))
    return sites, bars, True


def cube(defect=None):
    sites = [(0, 0, 0), HALF]
    bars = [(0, 0, d, 1) for d in AXES]
    for corner in product((0, 1), repeat=3):
        d = tuple(Q(x) - Q(1, 2) for x in corner)
        parity = prod(2 * x for x in d)
        if defect == "tetra" and parity < 0:
            continue
        k = 1 + parity / 2  # area / length
        if defect == "unbalance" and corner == (1, 1, 1):
            k *= 2
        bars.append((1, 0, d, k * dot(d, d)))
    return sites, bars, False


def fcc(defect=None):
    # The three period vectors (0,1,1), (1,0,1), (1,1,0) generate exactly
    # the integer triples of even sum. Use this membership test directly.
    sites = [(0, 0, 0), (1, 0, 0), HALF, tuple(-x for x in HALF)]
    bars = []
    for d in product((-1, 0, 1), repeat=3):
        if dot(d, d) == 2 and d > (0, 0, 0):
            bars.append((0, 0, d, 4))
        if dot(d, d) == 1 and not (defect == "loose" and d[2]):
            bars.append((0, 1, d, 1))
    for i in (2, 3):
        for s in product(SIGNS, repeat=3):
            d = tuple(Q(x, 2) for x in s)
            if sum(sites[i][j] + d[j] for j in range(3)) % 2 == 0:
                bars.append((i, 0, d, Q(5, 4)))
    return sites, bars, True


def dual(cell):
    sites, bars, even = cell
    n = 3 * len(sites)
    seen, r, f, volumes = set(), [], [], []
    for i, j, d, v in bars:
        shift = [sites[i][a] + d[a] - sites[j][a] for a in range(3)]
        require(all(x == int(x) for x in shift) and (not even or sum(shift) % 2 == 0),
                "invalid period shift")
        require((i, j, d) not in seen and (j, i, tuple(-x for x in d)) not in seen,
                "duplicate bar")
        seen.add((i, j, d))
        l2 = Q(dot(d, d))
        require(l2 > 0 and v > 0, "nonpositive length or volume")
        row = [Q(0)] * n
        for a in range(3):
            row[3 * i + a] -= d[a] / l2
            row[3 * j + a] += d[a] / l2
        r.append(row)
        x, y, z = d
        f.append([b / l2 for b in (x*x, y*y, z*z, y*z, x*z, x*y)])
        volumes.append(Q(v))

    # Relative strains R u + F e, D = diag(A L). Unit dilation has F e = 1.
    # Rows of S are work-conjugate self-stresses in ker(R^T).
    rt = transpose(r)
    require(all(dot(row, volumes) == 0 for row in rt), "unbalanced dilation")
    s, rank = stresses(rt)
    require(n - rank == 3, "extra Gamma mode")
    sf = multiply(s, f)
    # C/(E rho) = (SF)^T (S D^-1 S^T)^-1 SF / sum(A L).
    sd = [[x / v for x, v in zip(row, volumes, strict=True)] for row in s]
    gram = multiply(sd, transpose(s))
    augmented = [a + b for a, b in zip(gram, sf, strict=True)]
    sol, pivots = rref(augmented, len(s))
    require(len(pivots) == len(s), "singular stress metric")
    sol = [row[len(s):] for row in sol]
    require(multiply(gram, sol) == sf, "dual solve residual")
    c = [[x / sum(volumes) for x in row] for row in multiply(transpose(sf), sol)]

    dil = (1, 1, 1, 0, 0, 0)
    hydro = [dot(row, dil) for row in c]
    bulk = dot(dil, hydro) / 9
    dev = [[1, 0, -1, 0, 0, 0], [0, 1, -1, 0, 0, 0],
           [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]
    piv = positive_pivots(multiply(multiply(dev, c), transpose(dev)))
    require(len(rref(sf, 6)[1]) == 6, "self-stress overlap rank below six")
    require(hydro == [Q(x, 3) for x in dil], "bulk/shear coupling or bulk gap")
    return c, bulk, piv, rank, len(s), sum(volumes)


def isotropic(g):
    normal = Q(1, 9) - 2*g/3
    return [[normal + (2*g if i == j else 0) if max(i, j) < 3
             else (g if i == j else 0) for j in range(6)] for i in range(6)]


NINE_C = [[Q(x, 312) for x in row] for row in (
    (42, 31, 31, -6, 0, 0),
    (31, 43, 30,  3, 0, 0),
    (31, 30, 43,  3, 0, 0),
    (-6,  3,  3, 12, 0, 0),
    ( 0,  0,  0,  0, 13, 0),
    ( 0,  0,  0,  0, 0, 13))]


def check(name, cell, expected_c, expected_volume):
    c, bulk, piv, rank, ns, volume = dual(cell)
    require(volume == expected_volume, "unexpected material volume")
    require(bulk == Q(1, 9), "incorrect normalized bulk")
    require(c == expected_c, "incorrect normalized stiffness")
    shear = f"G/(E rho)={c[3][3]}" if c == isotropic(c[3][3]) else "anisotropic"
    print(f"{name}: bars={len(cell[1])} volume={volume} rank(R)={rank} "
          f"Gamma_nullity={3*len(cell[0])-rank} self_stresses={ns}")
    print(f"  K/(E rho)={bulk} {shear} dev_pivots={' '.join(map(str, piv))}")
    print("  C/(E rho)")
    for row in c:
        print("   ", " ".join(map(str, row)))


DEFECTS = {"unbalance": "unbalanced dilation", "tetra": "nonpositive deviatoric stiffness",
           "loose": "extra Gamma mode", "drop": "self-stress overlap rank below six"}


def mutated(defect):
    make_cell = {"loose": fcc, "drop": nine}.get(defect, cube)
    dual(make_cell(defect))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--defect", choices=DEFECTS,
                        help="run one damaged cell directly (expected exit 1)")
    args = parser.parse_args()
    if args.defect:
        mutated(args.defect)
        return
    check("nine", nine(), NINE_C, 3)
    check("cube", cube(), isotropic(Q(1, 18)), 9)
    check("fcc", fcc(), isotropic(Q(1, 20)), 40)
    for defect, reason in DEFECTS.items():
        try:
            mutated(defect)
        except Rejected as exc:
            require(str(exc) == reason, f"{defect} failed for wrong reason: {exc}")
            print(f"control {defect}: rejected ({exc})")
        else:
            raise Rejected(f"undetected defect: {defect}")


if __name__ == "__main__":
    try:
        main()
    except Rejected as exc:
        sys.exit(f"REJECT: {exc}")

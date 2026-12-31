#!/usr/bin/env python3
"""Sharp k=3 Eisenstein Z[omega] polyiamond bifurcation.

Lattice: skew integer coords (a,b) ~ a*(1,0) + b*(1/2, sqrt(3)/2).
Unit triangles: up(a,b) = {(a,b),(a+1,b),(a,b+1)},
                down(a,b) = {(a+1,b),(a,b+1),(a+1,b+1)}.
Euclidean area = (sqrt(3)/4) * integer shoelace S, so hull area in
unit-triangle units is the integer S (affine coords preserve hulls).

Families (both n = 6m+1 cells, m >= 1):
  Y-star(m): central up(0,0) + three 2m-cell straight arms at 120 deg
             (rho(a,b) = (1-a-b, a) is the 120 deg rotation about the
             centroid of up(0,0)); contact tree has exactly one degree-3 cell.
  HalfHex(m): unbranched path, three straight 2m-cell runs in directions
             u, v, v-u (three consecutive sides of a hexagon of side m)
             plus one start tip cell down(-1,0).

Exact hull areas (unit triangles), verified concretely m=1..200 and
symbolically for ALL m>=1:
  Y-star:  3m^2 + 6m + 1 = (n^2 + 10n + 1)/12
  HalfHex: 3m^2 + 6m     = (n^2 + 10n - 11)/12
  gap = 1 > 0 for all m >= 1 (sharp constant).

The earlier linear-gap guess "HalfHex = 3m^2+4m+2, gap = 2m-1" is false for
m>=2.  The constructed HalfHex hull has symbolic shoelace coefficients
(3,6,0), not (3,4,2); the two agree only at m=1.  Exact refutation witness
m=2: Y-star area 25, HalfHex area 24, gap 1 != 3.

Verified: (a) concretely for m=1..200 (hull, connectivity, contact graph);
(b) symbolically for ALL m>=1 via affine-in-m hull vertices, exact
polynomial shoelace, and exact quadratic sign proofs of containment.
No floats, no bare asserts.
"""
from fractions import Fraction as F

CHECKS = 0


def check(cond, msg):
    global CHECKS
    if not cond:
        raise SystemExit("FAIL: " + msg)
    CHECKS += 1


# ---------------------------------------------------------------- cells
def verts(cell):
    o, a, b = cell
    if o == 1:
        return ((a, b), (a + 1, b), (a, b + 1))
    return ((a + 1, b), (a, b + 1), (a + 1, b + 1))


def rho(cell):
    o, a, b = cell
    if o == 1:
        return (1, -a - b, a)
    return (-1, -a - b - 1, a)


def ystar(m):
    cells = {(1, 0, 0)}
    arm = [(1, a, 0) for a in range(1, m + 1)]
    arm += [(-1, a, 0) for a in range(0, m)]
    for c in arm:
        cells.add(c)
        cells.add(rho(c))
        cells.add(rho(rho(c)))
    return cells


def halfhex(m):
    cells = {(-1, -1, 0)}
    for a in range(m):  # run 1: direction u
        cells.add((1, a, 0))
        cells.add((-1, a, 0))
    for b in range(m):  # run 2: direction v
        cells.add((1, m, b))
        cells.add((-1, m, b))
    for c in range(m):  # run 3: direction v-u
        cells.add((1, m - c, m + c))
        cells.add((-1, m - c - 1, m + c))
    return cells


# ---------------------------------------------------------------- hull
def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def hull(points):
    pts = sorted(set(points))
    if len(pts) <= 2:
        return pts
    lower = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def shoelace(poly):
    s = 0
    for i in range(len(poly)):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % len(poly)]
        s += x1 * y2 - x2 * y1
    return s


def contact_graph(cells):
    vmap = {}
    for c in cells:
        for v in verts(c):
            vmap.setdefault(v, []).append(c)
    adj = {c: set() for c in cells}
    for v, cs in vmap.items():
        for i in range(len(cs)):
            for j in range(i + 1, len(cs)):
                c1, c2 = cs[i], cs[j]
                shared = set(verts(c1)) & set(verts(c2))
                if len(shared) == 2:
                    adj[c1].add(c2)
                    adj[c2].add(c1)
    return adj


def connected(adj):
    start = next(iter(adj))
    seen = {start}
    stack = [start]
    while stack:
        for x in adj[stack.pop()]:
            if x not in seen:
                seen.add(x)
                stack.append(x)
    return len(seen) == len(adj)


# ---------------------------------------------------------------- symbolic affine/quadratic
# affine in m: (a, b) = a*m + b;  quadratic: (A, B, C) = A*m^2 + B*m + C
def a_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def a_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def a_mul(x, y):
    return (x[0] * y[0], x[0] * y[1] + x[1] * y[0], x[1] * y[1])


def q_add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def q_sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def q_of_a(x):
    return (0, x[0], x[1])


def q_eval(x, m):
    return x[0] * m * m + x[1] * m + x[2]


def quad_nonneg_for_m_ge1(q):
    """exact proof that A*m^2+B*m+C >= 0 for every integer m >= 1."""
    A, B, C = (F(v) for v in q)
    if A < 0:
        return False
    if A == 0:
        if B < 0:
            return False
        return B + C >= 0  # value at m=1, nondecreasing
    mstar = -B / (2 * A)
    if mstar <= 1:
        return A + B + C >= 0
    return C - B * B / (4 * A) >= 0


def sym_cross(p1, p2, v):
    """cross(p2-p1, v-p1) for affine-in-m points -> quadratic."""
    e = (a_sub(p2[0], p1[0]), a_sub(p2[1], p1[1]))
    w = (a_sub(v[0], p1[0]), a_sub(v[1], p1[1]))
    return q_sub(a_mul(e[0], w[1]), a_mul(e[1], w[0]))


def pt(a, b):
    return (a, b)


def ystar_hull_sym():
    # affine-in-m points: (a, b) with a = (coef_m, const)
    return [pt((1, 1), (0, 0)), pt((1, 0), (0, 1)),
            pt((-1, 0), (1, 1)), pt((-1, 0), (1, 0)),
            pt((0, 0), (-1, 0)), pt((0, 1), (-1, 0))]


def halfhex_hull_sym():
    return [pt((0, -1), (0, 1)), pt((0, 0), (0, 0)),
            pt((1, 1), (0, 0)), pt((1, 1), (1, 0)),
            pt((0, 1), (2, 0)), pt((0, 0), (2, 0))]


def eval_pt(p, m):
    return (p[0][0] * m + p[0][1], p[1][0] * m + p[1][1])


def cyc_norm(poly):
    i = poly.index(min(poly))
    return poly[i:] + poly[:i]


def symbolic_area(hull_sym):
    s = (0, 0, 0)
    n = len(hull_sym)
    for i in range(n):
        p, q = hull_sym[i], hull_sym[(i + 1) % n]
        s = q_add(s, q_sub(a_mul(p[0], q[1]), a_mul(q[0], p[1])))
    return s


# vertex families: (coord_a, coord_b, t_lo(m), t_hi(m)); coord = slope*t + affine_m
def ystar_families():
    fams = []
    # central cell vertices (constant): coord = 0*t + (0*m + c)
    for v in ((0, 0), (1, 0), (0, 1)):
        fams.append(((0, (0, v[0])), (0, (0, v[1])), (0, 0), (0, 0)))
    # arm1 up(a,0), a=t in [1,m]: (t,0),(t+1,0),(t,1); const offsets da,db
    for da, db in ((0, 0), (1, 0), (0, 1)):
        fams.append(((1, (0, da)), (0, (0, db)), (0, 1), (1, 0)))
    # arm1 down(a,0), a=t in [0,m-1]: (t+1,0),(t,1),(t+1,1)
    for da, db in ((1, 0), (0, 1), (1, 1)):
        fams.append(((1, (0, da)), (0, (0, db)), (0, 0), (1, -1)))
    return fams


def halfhex_families():
    fams = []
    for v in ((0, 0), (-1, 1), (0, 1)):  # tip down(-1,0), constant vertices
        fams.append(((0, (0, v[0])), (0, (0, v[1])), (0, 0), (0, 0)))
    for da, db in ((0, 0), (1, 0), (0, 1), (1, 1)):  # run1 a=t in [0,m-1]
        fams.append(((1, (0, da)), (0, (0, db)), (0, 0), (1, -1)))
    for da, db in ((0, 0), (1, 0), (0, 1), (1, 1)):  # run2 b=t in [0,m-1]
        fams.append(((0, (1, da)), (1, (0, db)), (0, 0), (1, -1)))
    # run3 up(m-c, m+c), c=t in [0,m-1]: (m-t,m+t),(m-t+1,m+t),(m-t,m+t+1)
    for da, db in ((0, 0), (1, 0), (0, 1)):
        fams.append(((-1, (1, da)), (1, (1, db)), (0, 0), (1, -1)))
    # run3 down(m-c-1, m+c): (m-t,m+t),(m-t-1,m+t+1),(m-t,m+t+1)
    for da, db in ((0, 0), (-1, 1), (0, 1)):
        fams.append(((-1, (1, da)), (1, (1, db)), (0, 0), (1, -1)))
    return fams


def subst_t(coord, t_aff):
    slope, aff = coord
    return a_add(aff, (slope * t_aff[0], slope * t_aff[1]))


def symbolic_containment(hull_sym, fams, name):
    n = len(hull_sym)
    # convexity: consecutive edge turns >= 0 for all m >= 1
    for i in range(n):
        q = sym_cross(hull_sym[i], hull_sym[(i + 1) % n],
                      hull_sym[(i + 2) % n])
        check(quad_nonneg_for_m_ge1(q), f"{name} convexity edge {i}")
    # every vertex family lies left of every directed hull edge, all m >= 1
    for i in range(n):
        p1, p2 = hull_sym[i], hull_sym[(i + 1) % n]
        for fam in fams:
            ca, cb, lo, hi = fam
            for t_aff in (lo, hi):  # cross is affine in t: extremes suffice
                v = (subst_t(ca, t_aff), subst_t(cb, t_aff))
                q = sym_cross(p1, p2, v)
                check(quad_nonneg_for_m_ge1(q),
                      f"{name} containment edge {i} fam {fam} t={t_aff}")


def main():
    # ---------------- concrete m = 1..200 ----------------
    for m in range(1, 201):
        n = 6 * m + 1
        for name, cells, area_f in (
                ("Y-star", ystar(m), 3 * m * m + 6 * m + 1),
                ("HalfHex", halfhex(m), 3 * m * m + 6 * m)):
            check(len(cells) == n, f"{name} m={m} cell count")
            adj = contact_graph(cells)
            check(connected(adj), f"{name} m={m} connected")
            degs = sorted(len(adj[c]) for c in cells)
            ecount = sum(degs) // 2
            check(ecount == n - 1, f"{name} m={m} tree edge count")
            if name == "Y-star":
                check(degs.count(3) == 1 and degs.count(1) == 3
                      and max(degs) == 3, f"Y-star m={m} one branch, 3 leaves")
            else:
                check(degs.count(1) == 2 and max(degs) == 2,
                      f"HalfHex m={m} path")
            allv = [v for c in cells for v in verts(c)]
            h = hull(allv)
            area = shoelace(h)
            check(area > 0, f"{name} m={m} orientation")
            check(area == area_f, f"{name} m={m} hull area {area} != {area_f}")
            check(12 * area == (n * n + 10 * n + 1 if name == "Y-star"
                                else n * n + 10 * n - 11),
                  f"{name} m={m} n-form")
        ya = shoelace(hull([v for c in ystar(m) for v in verts(c)]))
        ha = shoelace(hull([v for c in halfhex(m) for v in verts(c)]))
        check(ya - ha == 1, f"sharp constant gap m={m}")
        # refutation of the false earlier linear-gap claim gap = 2m-1 (holds only m=1)
        check((ya - ha == 2 * m - 1) == (m == 1),
              f"2m-1 claim false for m>=2, witness m={m}")
        # claimed symbolic hulls match computed hulls concretely
        yh = [eval_pt(p, m) for p in ystar_hull_sym()]
        hh = [eval_pt(p, m) for p in halfhex_hull_sym()]
        check(cyc_norm(yh) == cyc_norm(hull([v for c in ystar(m)
                                             for v in verts(c)])),
              f"Y-star symbolic hull vertices m={m}")
        check(cyc_norm(hh) == cyc_norm(hull([v for c in halfhex(m)
                                             for v in verts(c)])),
              f"HalfHex symbolic hull vertices m={m}")

    # ---------------- symbolic, ALL m >= 1 ----------------
    ys, hs = ystar_hull_sym(), halfhex_hull_sym()
    check(symbolic_area(ys) == (3, 6, 1), "Y-star symbolic shoelace 3m^2+6m+1")
    check(symbolic_area(hs) == (3, 6, 0), "HalfHex symbolic shoelace 3m^2+6m")
    check(symbolic_area(hs) != (3, 4, 2), "refute false earlier coeffs (3,4,2)")
    gap = q_sub(symbolic_area(ys), symbolic_area(hs))
    check(gap == (0, 0, 1), "symbolic sharp constant gap 1")
    check(gap != (0, 2, -1), "refute false earlier gap 2m-1")
    check(quad_nonneg_for_m_ge1(q_sub(gap, (0, 0, 1))), "gap >= 1 for m >= 1")
    symbolic_containment(ys, ystar_families(), "Y-star")
    symbolic_containment(hs, halfhex_families(), "HalfHex")
    # rho-invariance of the Y-star hull (3-fold symmetry), symbolic:
    # rho(a,b) = (1-a-b, a) maps the claimed hexagon to itself
    def rho_pt(p):
        a, b = p
        return (a_sub((0, 1), a_add(a, b)), a)
    rimg = [rho_pt(p) for p in ys]
    check(sorted(rimg) == sorted(ys), "Y-star hull rho-invariant")

    # ---------------- longest-chord graph: K_3 vs triangle-free cycle ----------------
    for k in range(3, 200, 2):
        h = (k - 1) // 2
        nbrs = {i: {(i + h) % k, (i - h) % k} for i in range(k)}
        triangles = 0
        for a in range(k):
            for b in nbrs[a]:
                if b > a:
                    for c in nbrs[a] & nbrs[b]:
                        if c > b:
                            triangles += 1
        if k == 3:
            check(triangles == 1 and all(len(nbrs[i]) == 2 for i in range(k)),
                  "k=3 longest-chord graph is K_3")
        else:
            check(triangles == 0, f"k={k} longest-chord cycle triangle-free")
            check(len({(i * h) % k for i in range(k)}) == k,
                  f"k={k} step h generates Z/k")

    # chord lengths, exact in Q(sqrt(5)): k=5 short pair strictly shorter than c
    # sin(pi/5)^2 = (5-sqrt5)/8 ; c^2 = cos(pi/10)^2 = (5+sqrt5)/8
    # cos(3pi/10)^2 = (1+cos(3pi/5))/2 = (1-(sqrt5-1)/4)/2 = (5-sqrt5)/8
    s2 = (F(5, 8), F(-1, 8))   # a + b*sqrt(5)
    c2 = (F(5, 8), F(1, 8))
    diff = (c2[0] - s2[0], c2[1] - s2[1])
    check(diff == (0, F(1, 4)), "c^2 - sin^2(pi/5) = sqrt(5)/4 > 0 (exact)")
    cos3pi5 = (F(1, 4), F(-1, 4))  # cos(3pi/5) = -cos(2pi/5) = (1-sqrt5)/4
    cos3pi10_sq = ((1 + cos3pi5[0]) / 2, cos3pi5[1] / 2)
    check(cos3pi10_sq == s2, "cos^2(3pi/10) = sin^2(pi/5) (paper ceiling)")

    print(f"PASS: {CHECKS} exact checks "
          "(m=1..200 hulls/contact trees; symbolic all-m shoelace+containment; "
          "K_3 vs triangle-free longest-chord cycles k=3..199; k=5 chord gap)")


if __name__ == "__main__":
    main()

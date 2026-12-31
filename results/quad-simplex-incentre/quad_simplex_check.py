"""Exact verifier: quadrilateral and simplex subdivision invariants.

Only int and fractions.Fraction are used. Every check raises on failure through
check(), so the run is identical under -O. Deterministic: no clock, no random module.
"""
import ast
import sys
from fractions import Fraction as F
from itertools import permutations
from math import factorial, isqrt

COUNTS = {}


def check(cond, group, detail=""):
    if cond is not True:
        raise SystemExit("FAIL %s %s" % (group, detail))
    COUNTS[group] = COUNTS.get(group, 0) + 1


def lcg(seed):
    state = seed
    while True:
        state = (state * 1103515245 + 12345) % (1 << 31)
        yield state >> 8


RNG = lcg(272)


def rint(lo, hi):
    return lo + next(RNG) % (hi - lo + 1)


def det(rows):
    a = [[F(x) for x in r] for r in rows]
    n, out = len(a), F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            a[c], a[p] = a[p], a[c]
            out = -out
        out *= a[c][c]
        for r in range(c + 1, n):
            f = a[r][c] / a[c][c]
            if f:
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return out


def vol(s):
    """d! times the signed volume."""
    return det([[x - y for x, y in zip(v, s[0])] for v in s[1:]])


def area2(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def comb(w, s):
    return tuple(sum(wi * v[c] for wi, v in zip(w, s)) for c in range(len(s[0])))


def children(s, w):
    p = comb(w, s)
    return [tuple(p if j == i else v for j, v in enumerate(s)) for i in range(len(s))]


def slide(w, v, t):
    return tuple((1 - t) * x + (t if j == v else 0) for j, x in enumerate(w))


def rand_simplex(d):
    while True:
        s = tuple(tuple(F(rint(-9, 9)) for _ in range(d)) for _ in range(d + 1))
        if vol(s) != 0:
            return s


def rand_weights(n):
    w = [rint(1, 9) for _ in range(n)]
    return tuple(F(x, sum(w)) for x in w)


# ---------------------------------------------------------------- quadrilaterals
QUADS = [
    ("square", ((0, 0), (4, 0), (4, 4), (0, 4))),
    ("rectangle", ((0, 0), (7, 0), (7, 3), (0, 3))),
    ("parallelogram", ((0, 0), (5, 1), (7, 5), (2, 4))),
    ("rhombus", ((0, 0), (5, 0), (8, 4), (3, 4))),
    ("kite", ((0, -5), (3, 0), (0, 2), (-3, 0))),
    ("trapezoid", ((0, 0), (9, 0), (6, 4), (1, 4))),
    ("asymmetric", ((0, 0), (7, 1), (9, 8), (-2, 5))),
]


def convex(q):
    return all(area2(q[i], q[(i + 1) % 4], q[(i + 2) % 4]) > 0 for i in range(4))


def meet(q):
    a, b, c, d = q
    n = (c[0] - a[0]) * (d[1] - b[1]) - (c[1] - a[1]) * (d[0] - b[0])
    s = F(area2(a, b, d), n)
    return (a[0] + s * (c[0] - a[0]), a[1] + s * (c[1] - a[1]))


def quad_section():
    quads = [(n, tuple((F(x), F(y)) for x, y in q)) for n, q in QUADS]
    found = 0
    while found < 200:
        q = tuple((F(rint(-20, 20)), F(rint(-20, 20))) for _ in range(4))
        if convex(q):
            quads.append(("random", q))
            found += 1
    for name, q in quads:
        check(convex(q), "quad.convex", name)
        a, b, c, d = q
        o = meet(q)
        check(area2(a, c, o) == 0 and area2(b, d, o) == 0, "quad.meet", name)
        t = [area2(a, b, o), area2(b, c, o), area2(c, d, o), area2(d, a, o)]
        check(min(t) > 0 and sum(t) == area2(a, b, c) + area2(a, c, d), "quad.partition", name)
        check(t[0] * t[2] == t[1] * t[3], "quad.cross_ratio", name)
        if name != "random":
            print("  %-13s cells(2A) = %s  product = %s" % (name, " ".join(map(str, t)), t[0] * t[2]))
        w = rand_weights(3)
        tris = [(o, a, b), (o, b, c), (o, c, d), (o, d, a)]
        for k in (1, 2):
            lv = [[vol(s) for s in level(tri, w, k)] for tri in tris]
            check(all(x * z == y * u for x, y, z, u in zip(*lv)), "quad.fractal_cross_ratio", name)
    for _ in range(400):
        a, b, c, d, p = [(rint(-9, 9), rint(-9, 9)) for _ in range(5)]
        lhs = area2(a, b, p) * area2(c, d, p) - area2(b, c, p) * area2(d, a, p)
        check(lhs == area2(a, c, p) * area2(b, d, p), "quad.defect_identity")


def level(s, w, k):
    cells = [s]
    for _ in range(k):
        cells = [c for x in cells for c in children(x, w)]
    return cells


# ---------------------------------------------------------------- simplices
def inert(s, a, b):
    return sum(v[a] * v[b] for v in s) + sum(v[a] for v in s) * sum(v[b] for v in s)


def scat(s, a, b):
    return len(s) * sum(v[a] * v[b] for v in s) - sum(v[a] for v in s) * sum(v[b] for v in s)


def slide_section():
    for d in range(2, 7):
        for _ in range(6):
            s, w = rand_simplex(d), rand_weights(d + 1)
            base = [vol(c) for c in children(s, w)]
            check(base == [x * vol(s) for x in w], "slide.cevian", d)
            for t in (F(1, 7), F(1, 2), F(5, 6)):
                v = rint(0, d)
                u = slide(w, v, t)
                cs = children(s, u)
                vs = [vol(c) for c in cs]
                check(sum(vs) == vol(s), "slide.volume_conserved", d)
                check(all(vs[j] == (1 - t) * base[j] + (t * vol(s) if j == v else 0)
                          for j in range(d + 1)), "slide.affine_law", d)
                check(all(sum(x * inert(c, a, b) for x, c in zip(vs, cs)) == vol(s) * inert(s, a, b)
                          for a in range(d) for b in range(a, d)), "slide.inertia_conserved", d)


MAXK = {2: 5, 3: 5, 4: 4, 5: 3, 6: 2}


def fractal_section():
    """Cells are generated geometrically up to MAXK; k up to 5 by address products."""
    for d in range(2, 7):
        n = d + 1
        s, w = rand_simplex(d), rand_weights(n)
        v0, bary = vol(s), (F(1, n),) * n
        lam = F(n * n - n - 1, n * n)
        cells, slid = [s], [s]
        for k in range(1, MAXK[d] + 1):
            cells = [c for x in cells for c in children(x, bary)]
            slid = [c for x in slid for c in children(x, w)]
            check(len(cells) == n ** k, "fractal.count", (d, k))
            check(all(vol(c) == v0 / n ** k for c in cells), "fractal.uniform", (d, k))
            check(sum(scat(c, 0, 1) for c in cells) == n ** k * lam ** k * scat(s, 0, 1),
                  "fractal.scatter_contraction", (d, k))
            vs = [vol(c) for c in slid]
            check(sum(x * inert(c, 0, d - 1) for x, c in zip(vs, slid)) == v0 * inert(s, 0, d - 1),
                  "fractal.inertia", (d, k))
            for p in (1, 2, 3):
                check(sum(x ** p for x in vs) == sum(x ** p for x in w) ** k * v0 ** p,
                      "fractal.moments", (d, k, p))
        for k in range(1, 6):
            spec = {F(1): 1}
            for _ in range(k):
                nxt = {}
                for x, m in spec.items():
                    for y in w:
                        nxt[x * y] = nxt.get(x * y, 0) + m
                spec = nxt
            check(sum(spec.values()) == n ** k, "fractal.address_count", (d, k))
            for p in (1, 2, 3):
                check(sum(m * x ** p for x, m in spec.items()) == sum(x ** p for x in w) ** k,
                      "fractal.address_moments", (d, k, p))
        print("  d=%d n=%d geometric k<=%d  volume ratio 1/%d^k  scatter factor %s" % (d, n, MAXK[d], n, lam))


def charpoly(m):
    """Faddeev-LeVerrier, leading coefficient first."""
    n = len(m)
    c, b = [F(1)], [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        b = [[sum(m[i][l] * b[l][j] for l in range(n)) + (c[-1] if i == j else 0)
              for j in range(n)] for i in range(n)]
        c.append(-sum(m[i][l] * b[l][i] for i in range(n) for l in range(n)) / k)
    return c


def polymul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def spectral_section():
    """Vertex matrices M_i (row i = w): spectrum {1^d, w_i}. Mean matrix: {1, (1 - 1/n)^d}."""
    for d in range(2, 7):
        n = d + 1
        w = rand_weights(n)
        ident = [[F(int(i == j)) for j in range(n)] for i in range(n)]
        mats = [[list(w) if r == i else ident[r] for r in range(n)] for i in range(n)]
        for i, m in enumerate(mats):
            want = [F(1), -w[i]]
            for _ in range(d):
                want = polymul(want, [F(1), F(-1)])
            check(charpoly(m) == want and det(m) == w[i], "spectral.vertex_matrix", (d, i))
        mean = [[sum(m[r][c] for m in mats) / n for c in range(n)] for r in range(n)]
        want = [F(1), F(-1)]
        for _ in range(d):
            want = polymul(want, [F(1), -F(d, n)])
        check(charpoly(mean) == want, "spectral.mean_matrix", d)


def cube_section():
    for d in range(2, 7):
        total, count, second = F(0), 0, F(0)
        for sig in permutations(range(d)):
            v, path = [0] * d, [(0,) * d]
            for ax in sig:
                v[ax] = 1
                path.append(tuple(v))
            x = vol(path)
            check(abs(x) == 1, "cube.unit_orthoscheme", d)
            count += 1
            total += F(1, factorial(d))
            second += F(inert(path, 0, 0), factorial(d) * (d + 1) * (d + 2))
        check(count == factorial(d) and total == 1, "cube.count", d)
        check(second == F(1, 3), "cube.second_moment", d)
        for k in range(1, 6):
            check(factorial(d) * (d + 1) ** k == (d + 1) * factorial(d) * (d + 1) ** (k - 1),
                  "cube.recurrence", (d, k))


# ---------------------------------------------------------------- Euclidean incentre
def root(x):
    x = F(x)
    p, q = isqrt(x.numerator), isqrt(x.denominator)
    check(p * p == x.numerator and q * q == x.denominator, "incentre.rational_side")
    return F(p, q)


def dist2(a, b):
    return sum((x - y) ** 2 for x, y in zip(a, b))


def cot(a, b, c):
    """Exact cotangent of the angle at a (positively oriented abc)."""
    return F((b[0] - a[0]) * (c[0] - a[0]) + (b[1] - a[1]) * (c[1] - a[1])) / area2(a, b, c)


def max_cot(t):
    a, b, c = t
    return max(cot(a, b, c), cot(b, c, a), cot(c, a, b))


def double_cot(x):
    return (x * x - 1) / (2 * x)


def incentre_section():
    tris = [("3-4-5", (0, 0), (4, 0), (0, 3)), ("5-12-13", (0, 0), (12, 0), (0, 5)),
            ("8-15-17", (0, 0), (15, 0), (0, 8)), ("13-14-15", (0, 0), (14, 0), (5, 12))]
    for name, *t in tris:
        a, b, c = [(F(x), F(y)) for x, y in t]
        la, lb, lc = root(dist2(b, c)), root(dist2(c, a)), root(dist2(a, b))
        per = la + lb + lc
        w = (la / per, lb / per, lc / per)
        kids = children((a, b, c), w)
        check([vol(x) for x in kids] == [x * vol((a, b, c)) for x in w], "incentre.area_is_side_ratio", name)
        top = max_cot((a, b, c))
        inc = max(max_cot(x) for x in kids)
        check(double_cot(inc) == top, "incentre.halves_min_angle", name)
        for i in range(1, 12):
            for j in range(1, 12 - i):
                u = (F(i, 12), F(j, 12), F(12 - i - j, 12))
                check(max(max_cot(x) for x in children((a, b, c), u)) >= inc, "incentre.minmax_optimal", name)
        cells, row = [(a, b, c)], []
        for k in range(1, 6):
            cells = [x for y in cells for x in children(y, (F(1, 3),) * 3)]
            worst = max(max_cot(x) for x in cells)
            back = worst
            for _ in range(k):
                # angle still below the parent minimum (<= 60 deg), so doubling cannot wrap
                check(back > top, "incentre.no_wrap", (name, k))
                back = double_cot(back)
            # back is cot(2^k * theta), so theta <= min/2^k iff back >= top
            check(back >= top, "incentre.centroid_never_better", (name, k))
            check(worst >= 3 ** k * max(la, lb, lc) ** 2 / (2 * area2(a, b, c)),
                  "incentre.centroid_3k_degeneration", (name, k))
            row.append(str(worst))
        print("  %-8s cot(min): parent %s, incentre child %s, centroid k=1..5: %s"
              % (name, top, inc, " ".join(row)))


BANNED = ("float", "complex")


def self_audit():
    with open(__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    nodes = list(ast.walk(tree))
    check(not any(isinstance(x, ast.Assert) for x in nodes), "audit.no_assert")
    check(not any(isinstance(x, ast.Constant) and type(x.value).__name__ in BANNED for x in nodes),
          "audit.no_float")
    check(not any(isinstance(x, ast.Name) and x.id in BANNED for x in nodes), "audit.no_float_call")


def main():
    for title, fn in (("quadrilaterals", quad_section), ("ray sliding", slide_section),
                      ("fractal levels", fractal_section), ("spectra", spectral_section),
                      ("hypercube orthoschemes", cube_section), ("Euclidean incentre", incentre_section),
                      ("source audit", self_audit)):
        print("[%s]" % title)
        fn()
    print("[checks]")
    for key in sorted(COUNTS):
        print("  %-32s %d" % (key, COUNTS[key]))
    print("ALL PASS: %d exact checks" % sum(COUNTS.values()))
    return 0


if __name__ == "__main__":
    sys.exit(main())

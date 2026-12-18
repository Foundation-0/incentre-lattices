"""Exhaust the 3, 4, 4 neighbour extensions of the 21-point maximisers."""

import json
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, lcm
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("classify.py")))
check = base["check"]
add, sub, scale = base["add"], base["sub"], base["scale"]
ONE = (1, 0)
# Wheel and triangle in the basis 1/2, i*sqrt(3)/2.
W = ((0, 0), (2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
T = W[:3]
LAYERS = ((18, 0, 1, 7, 5, 6, 2), (19, 4, 17, 13, 8, 10, 14), (20, 3, 15, 12, 9, 11, 16))
SITES = list(product(range(3), range(7)))


def times(p, q):
    """Polynomials in ascending order."""
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i+j] += a*b
    return tuple(r)


def chord(u, v):
    """Squared chord, multiplied by 4*(1+3*s*s)."""
    i, k = u
    j, l = v
    a, b = sub(W[k], W[l])
    c, d = sub(T[i], T[j])
    h = a*c + 3*b*d
    return add(scale(a*a + 3*b*b + c*c + 3*d*d, (1, 0, 3)),
               scale(2, (h, 6*(b*c-a*d), -3*h)))


def sweep():
    label = {u: LAYERS[u[0]][u[1]] for u in SITES}
    data = Path(__file__).with_name("graph6.txt").read_text(encoding="ascii")
    n, edges = base["graph6"](data.splitlines()[51])
    den = (4, 0, 12)
    pairs = {tuple(sorted((label[x], label[y]))) for x, y in combinations(SITES, 2)
             if chord(x, y) == den}
    check(n == 21 and pairs == edges and len(set(label.values())) == n, "wheel labelling")
    counts = Counter()
    for columns in product(range(7), repeat=3):
        triple = list(enumerate(columns))
        a, b, c = [chord(x, y) for x, y in combinations(triple, 2)]
        h = sub(add(a, b), c)
        p = sub(times(times(a, b), c), times(den, sub(scale(4, times(a, b)), times(h, h))))
        if not any(p):
            check(any(all(chord(x, v) == den for x in triple) for v in SITES),
                  "unexplained identity")
            counts["occupied"] += 1
            continue
        q = [sum(comb(6-i, k-i)*p[i]*6**(6-i) for i in range(k+1)) for k in range(7)]
        if min(q) >= 0 or max(q) <= 0:
            counts["no_root"] += 1
        elif p == scale(p[0], times((1, -9, 12), times((1, 0, 3), (1, 0, 3)))):
            counts["first"] += 1
        else:
            check(p == scale(p[0], times((1, -12, 3), times((1, -3, 3), (1, -3, 3)))),
                  "extra angle")
            counts["second"] += 1
    return counts


def mul(p, q):
    """Quadratic field in the basis 1, sqrt(33)."""
    a, b = p
    c, d = q
    return a*c + 33*b*d, a*d + b*c


def div(p, q):
    a, b = q
    return scale(F(1, a*a - 33*b*b), mul(p, (a, -b)))


def wheel(s):
    h = scale(3, mul(s, s))
    x = div(sub(ONE, h), add(ONE, h))
    y = div(scale(2, s), add(ONE, h))
    pts = [None] * 21
    for i, k in SITES:
        a, b = W[k]
        c, d = T[i]
        re = add((a, 0), sub(scale(c, x), scale(3*d, y)))
        im = add((b, 0), add(scale(c, y), scale(d, x)))
        pts[LAYERS[i][k]] = scale(F(1, 2), (*re, im[0], 3*im[1]))
    return pts


def distances(pts):
    return [[base["square"](sub(a, b) + (0,)*4)[:2] for b in pts] for a in pts]


def candidates(pts, target):
    dist = distances(pts)
    den = lcm(*(v.denominator for r in dist for pair in r for v in pair))
    D = [[tuple(int(q*den) for q in d) for d in r] for r in dist]
    unit = (den, 0)
    for i, j, k in combinations(range(len(pts)), 3):
        a, b, c = D[j][k], D[k][i], D[i][j]
        u = mul(a, sub(add(b, c), a))
        v = mul(b, sub(add(c, a), b))
        w = mul(c, sub(add(a, b), c))
        h = add(add(u, v), w)
        if scale(den, h) != mul(a, mul(b, c)):
            continue
        if any(r[i] == r[j] == r[k] == unit for r in D):
            continue
        real, imag = (0, 0), (0, 0)
        for index, weight in ((i, u), (j, v), (k, w)):
            x, y, z, t = pts[index]
            real = add(real, mul(weight, (x, y)))
            imag = add(imag, mul(weight, (z, F(t, 3))))
        real, imag = div(real, h), div(imag, h)
        point = (*real, imag[0], 3*imag[1])
        extra = [base["square"](sub(point, a) + (0,)*4)[:2] for a in pts]
        check((0, 0) not in extra and extra[i] == extra[j] == extra[k] == ONE, "circumcentre")
        neighbours = [idx for idx, x in enumerate(extra) if x == ONE]
        check(len(neighbours) <= target, "extra contacts")
        if len(neighbours) == target and neighbours[:3] == [i, j, k]:
            yield pts + [point], [r + [d] for r, d in zip(dist, extra)] + [extra + [(0, 0)]]


def extend():
    data = base["classify"]()
    cores = [wheel((F(9, 24), F(-1, 24))), wheel((F(6, 3), F(-1, 3)))]
    for index in range(52, 56):
        for config in data["solutions"][index]:
            check(all(all(F(x) == 0 for x in v[4:]) for v in config), "unexpected field")
            cores.append([tuple(map(F, v[:4])) for v in config])
    result = {"triples": sweep(), "solutions": {}, "counts": {}}
    for n, target, edges in ((22, 3, 60), (23, 4, 64), (24, 4, 68)):
        classes = {}
        sites = []
        for core in cores:
            count = 0
            for pts, dist in candidates(core, target):
                count += 1
                key = base["signature"](dist)
                check(key.count(ONE) == edges, "edge count")
                if key in classes:
                    check(base["congruent"](dist, classes[key][1]), "ambiguous spectrum")
                else:
                    classes[key] = pts, dist
            sites.append(count)
        if n == 22:
            result["sites"] = sites
            result["degree_three"] = Counter(sum(r.count(ONE) == 3 for r in d)
                                             for _, d in classes.values())
        cores = [pts for pts, _ in classes.values()]
        result["counts"][n] = len(cores)
        result["solutions"][n] = [[[str(x) for x in p + (0,)*4] for p in pts] for pts in cores]
    return result


if __name__ == "__main__":
    print(json.dumps(extend(), separators=(",", ":")))

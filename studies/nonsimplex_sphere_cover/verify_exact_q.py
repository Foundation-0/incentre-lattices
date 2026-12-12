"""Exhaustive sphere-cover checks. Only stdlib, no search output or floats."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
import json
from math import prod
from pathlib import Path
import runpy
from typing import NamedTuple


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Quadratic(NamedTuple):
    """Extra endpoint check in Z[sqrt(5)]. Every denominator is cleared."""
    a: int
    b: int

    def __add__(self, y):
        if isinstance(y, int):
            return Quadratic(self.a + y, self.b)
        return Quadratic(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Quadratic(-self.a, -self.b)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if isinstance(y, int):
            return Quadratic(self.a * y, self.b * y)
        return Quadratic(self.a*y.a + 5*self.b*y.b, self.a*y.b + self.b*y.a)

    __rmul__ = __mul__


def sign(x):
    if isinstance(x, Quadratic):
        a, b = x
        if a*b < 0:
            return sign(a) * sign(a*a - 5*b*b)
        return sign(a + b)
    return (x > 0) - (x < 0)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mm(a, b):
    columns = list(zip(*b, strict=True))
    return tuple(tuple(dot(x, y) for y in columns) for x in a)


def identity(d, scale=1):
    return tuple(tuple(scale if i == j else 0 for j in range(d)) for i in range(d))


def orthogonal(r, scale):
    require(sign(scale) > 0, "zero axis")
    require(r == tuple(zip(*r)), "not symmetric")
    error = mm(tuple(zip(*r)), r)
    for row, target in zip(error, identity(len(r), scale*scale), strict=True):
        require(all(sign(a-b) == 0 for a, b in zip(row, target, strict=True)),
                "failed R^T R = I")


@cache
def reflection(v):
    d = dot(v, v)
    r = tuple(tuple(2*x*y - (d if i == j else 0) for j, y in enumerate(v))
              for i, x in enumerate(v))
    orthogonal(r, d)
    return r, d


def baseline():
    """Original cones, including redundant partial generators. Units are 1/8."""
    c = Q(63, 130)
    minimum = Q(100)
    tight = pairs = 0
    for i in range(4):
        for sigma in (-1, 1):
            cones = {}
            for s in product((-1, 1), repeat=4):
                if s[i] != sigma:
                    continue
                full = tuple(x*(8 + prod(s)*e) for x, e in zip(s, (1, 1, -1, -1)))
                rays = [tuple(8*x*h for x, h in zip(s, subset))
                        for subset in product((0, 1), repeat=4)
                        if subset[i] and sum(subset) < 4]
                require(len(rays) == 7 and min(x*y for x, y in zip(s, full)) > 0,
                        "invalid baseline subtraction or levels")
                cones[s] = [full, *rays]
            for s, r in product(cones, repeat=2):
                a, b = cones[s], cones[r]
                v = (tuple(x+y for x, y in zip(a[0], b[0])) if dot(s, r) == -2
                     else identity(4)[i])
                matrix, d = reflection(v)
                for x, y in product(a, b):
                    value = (dot(x, y) + c*dot(x, tuple(dot(row, y) for row in matrix))/d)/64
                    require(value >= 0, "baseline B < 0")
                    pairs += 1
                    if value:
                        minimum = min(minimum, value)
                    else:
                        tight += 1
    require((pairs, tight, minimum) == (32768, 64, Q(19, 1040)), "anchor mismatch")
    return dict(L=str(1-c), pairs=pairs, tight=tight, least_positive=str(minimum))


def fan(p, q):
    """Two tetrahedral cones per flag. All rays use a common factor 100q."""
    cells = defaultdict(list)
    for s in product((-1, 1), repeat=4):
        for i, j, _, k in permutations(range(4)):
            e = prod(s) * (1 if k < 2 else -1)
            scale = 100*q
            w = [100*(q + (e*p if l//2 == k//2 else -e*p)) for l in range(4)]
            partial = [scale]*4
            partial[k] = 6*q*e
            partial[k ^ 1] = 125*q
            bridge = [scale]*4
            bridge[k] = (72 if e > 0 else 32)*q
            bridge[k ^ 1] = 148*q if e > 0 else 68*q + 100*p
            pair = [scale*int(l in (i, j)) for l in range(4)]
            axis = [scale*int(l == i) for l in range(4)]
            rays = [tuple(x*y for x, y in zip(s, v)) for v in (w, bridge, partial, pair, axis)]
            for h in (0, 1):
                cells[i, s[i]].append((s, (rays[h], rays[h+1], rays[3], rays[4])))
    return cells


# A cofactor normal gives both the orientation test and the rational inverse.
def normal(face):
    a, b, c = face

    def minor(i, j, k):
        return (a[i]*(b[j]*c[k]-b[k]*c[j]) - a[j]*(b[i]*c[k]-b[k]*c[i])
                + a[k]*(b[i]*c[j]-b[j]*c[i]))

    return (minor(1, 2, 3), -minor(0, 2, 3), minor(0, 1, 3), -minor(0, 1, 2))


def coordinates(rays, x):
    """Cramer's rule on a rational chart. Nonnegative iff x belongs."""
    weights = []
    for j, y in enumerate(rays):
        n = normal(rays[:j] + rays[j+1:])
        weights.append(Q(dot(n, x), dot(n, y)))
    return weights


def coverage(cells):
    faces = defaultdict(list)
    for (i, sigma), pieces in cells.items():
        require(len(pieces) == 96, "incomplete cell")
        opposite = {rays for _, rays in cells[i, -sigma]}
        for _, rays in pieces:
            require(tuple(tuple(-x for x in ray) for ray in rays) in opposite,
                    "antipodal ray missing")
            if all(isinstance(x, int) for ray in rays for x in ray):
                target = [1, 2, 3, 4]
                point = tuple(dot(t, target) for t in zip(*rays))
                require(coordinates(rays, point) == target, "incorrect inverse")
            for l, ray in enumerate(rays):
                other = rays[:l] + rays[l+1:]
                faces[frozenset(other)].append(ray)
    require(len(cells) == 8 and len(faces) == 1536, "fan count")
    for face, ends in faces.items():
        require(len(face) == 3 and len(ends) == 2, "unpaired facet")
        n = normal(tuple(face))
        require(sign(dot(n, ends[0]))*sign(dot(n, ends[1])) == -1, "folded facet")
    return len(faces)


def axes(p, q, lifted):
    # In signed coordinates with the label and its mate first. Both orders
    # of the other two coordinates and both input frames are tried.
    if lifted:
        return ((4, 0, 0, 1), (10, 9, 0, 0), (500, -95, 107, 107), (2, 1, 0, 0),
                (1000, 95, 116, 116), (1000, -236, 271, 202),
                (1000, -97, 324, 50), (500, 0, 0, 117), (1, 0, 0, 0),
                (1000, -31, 225, 19))
    return ((4, 0, 0, 1), (1, 1, 0, 0), (q, -p, p, p), (5, 4, 0, 0),
            (1, 0, 0, 0), (100, -7, 36, 2), (100, -3, 24, 2))


def certify(p, q, lifted=False):
    cells = fan(p, q)
    facets = coverage(cells)
    num, den = (29, 40) if lifted else (q*q-p*p, 2*(q*q+p*p))
    require(0 < sign(num) and 0 < sign(den-num), "invalid cosine bound")
    trials = axes(p, q, lifted)

    @cache
    def matrix(v):
        # In the lift, the second block of R is -I. The corresponding
        # generator coordinates are universally quantified, see REPORT.md.
        r, d = reflection(v + (0,)*4 if lifted else v)
        return tuple(tuple(num*r[i][j] + (den*d if i == j else 0)
                           for j in range(4)) for i in range(4)), d

    @cache
    def valid(v, x, y):
        m, d = matrix(v)
        value = dot(x, tuple(dot(row, y) for row in m))
        if lifted:
            if value < 0:
                return -1
            value = value*value - (den-num)**2*d*d*dot(x, x)*dot(y, y)
        # At the sharp endpoint require strict improvement of every zero
        # as C increases. Then nearby rational rays and axes also work.
        if isinstance(p, Quadratic) and not sign(value) and sign(dot(x, y)) >= 0:
            return -1
        return sign(value)

    @cache
    def check(a, b, relative):
        for v in trials:
            for w in (v, (*v[:2], v[3], v[2])):
                for u in (w, tuple(x*y for x, y in zip(w, relative))):
                    tight = 0
                    for x, y in product(a, b):
                        result = valid(u, x, y)
                        if result < 0:
                            break
                        tight += result == 0
                    else:
                        return tight
        raise ValueError(f"no reflection for {a}, {b}, {relative}")

    count = tight = 0
    for (i, _), cones in cells.items():
        order = (i, i ^ 1, i ^ 2, i ^ 3)

        @cache
        def frame(s, rays):
            return tuple(tuple(s[l]*x[l] for l in order) for x in rays)

        for (s, a), (r, b) in product(cones, repeat=2):
            relative = tuple(s[l]*r[l] for l in order)
            tight += check(frame(s, a), frame(s, b), relative)
            count += 1
        frame.cache_clear()
    require(count == 73728, "missing ordered cone pair")
    copies = 2 if lifted else 1
    info = dict(block_facets=facets, cells=8*copies, cone_pairs=count*copies,
                generator_pairs=16*count*copies, tight=tight*copies,
                distinct_framed_pairs=check.cache_info().currsize)
    if isinstance(p, int):
        c = Q(num, den)
        info.update(C=str(c), L=str(copies*(1-c)), a_squared=str((1-c)/2))
    else:
        require(sign(5*num*num-den*den) == 0, "wrong algebraic endpoint")
        info.update(C="1/sqrt(5)", L="1-1/sqrt(5)")
    return info


def obstructions(m, t):
    """Same cell, all signs but the first reversed. Try the full-pair axis."""
    s, r = (1,)*m, (1,)+(-1,)*(m-1)
    eta = (1,)*(m//2) + (-1,)*(m//2)
    a, b = [tuple(u*(1+t*prod(z)*e) for u, e in zip(z, eta)) for z in (s, r)]
    c = -dot(a, b)/dot(a, a)
    v = tuple(x+y for x, y in zip(a, b))
    matrix, d = reflection(v)

    def bilinear(x, y):
        return dot(x, y) + c*dot(x, tuple(dot(row, y) for row in matrix))/d

    def omit(z, k):
        return tuple(x if j != k else 0 for j, x in enumerate(z))

    x, y = omit(s, 1), omit(r, 1)
    mixed = bilinear(b, omit(s, 1))
    pp = bilinear(x, y)
    require(mixed < 0, "expected mixed obstruction")
    return dict(m=m, tau=str(t), C=str(c), partial_pair=[x, y], B_partial=str(pp),
                B_mixed=str(mixed), raw_partial_cosine=str(Q(dot(x, y), m-1)),
                violates_diameter=bool(dot(x, y) < -c*(m-1)))


def controls():
    """Exercise independent refusal paths with deliberately invalid data."""
    damaged = fan(1292, 5473)
    damaged[0, 1].pop()
    wrong = ((1, 0), (0, 2))
    tests = {"missing_cone": lambda: coverage(damaged),
             "nonisometry": lambda: orthogonal(wrong, 1),
             "overshot_tau": lambda: certify(1, 4)}
    for name, test in tests.items():
        try:
            test()
        except ValueError:
            continue
        raise ValueError(f"accepted negative control {name}")
    return sorted(tests)


def main():
    anchor = baseline()
    block = certify(1292, 5473)
    require(Q(block["L"]) == Q(34961521, 63245986) > Q(11, 20) > Q(anchor["L"]),
            "bound regression")
    endpoint = certify(Quadratic(-2, 1), 1)
    lift = certify(1292, 5473, True)
    walls = [obstructions(m, t) for m in (6, 8) for t in (Q(1, 8), Q(1, 4))]
    require(sum(w["violates_diameter"] for w in walls) == 2, "partial controls")
    proxy = runpy.run_path(str(Path(__file__).with_name("odd.py")))["verify"]()
    print(json.dumps(dict(baseline=anchor, rational=block, algebraic=endpoint,
                          product=lift, single_tier=walls, odd_proxy=proxy,
                          rejected=controls()), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

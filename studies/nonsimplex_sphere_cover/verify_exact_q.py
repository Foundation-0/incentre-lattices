"""Exhaustive sphere-cover checks. Exact arithmetic, stdlib only."""
import ctypes as ct
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache, lru_cache
from itertools import combinations, permutations, product
import json
from math import prod
from pathlib import Path
import runpy
import sys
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


def harmonic():
    """Polynomial identities in t, with the common squared length cleared."""
    # The unordered pair histogram holds identically: dot products of
    # affine vectors have degree at most two. Use coefficients, not samples.
    corners = [(s, tuple(prod(s)*e*x for e, x in zip((1, 1, -1, -1), s)))
               for s in product((-1, 1), repeat=4)]
    counts = Counter((dot(x, y), dot(x, b)+dot(a, y), dot(a, b))
                     for (x, a), (y, b) in combinations(corners, 2))
    d, u, v = (4, 0, 4), (2, 0, -2), (0, 8, 0)

    def neg(x):
        return tuple(-a for a in x)

    require(counts == {neg(d): 8, (0, 0, 0): 32, u: 32, neg(u): 32,
                       v: 8, neg(v): 8}, "corner pair histogram")

    def square(x):
        a, b, c = x
        return a*a, 2*a*b, b*b+2*a*c, 2*b*c, c*c

    require(tuple(4*x+y for x, y in zip(square(u), square(v))) == square(d),
            "ellipse identity")
    # For r = (u/d)^2, multiply E2-68 by r(1-r).
    defect = (2, 18-68+32-2, 68-18)
    require(defect == tuple(2*x for x in (1, 2*(-5), (-5)**2)), "energy residual")
    t = Quadratic(-2, 1)
    a, b, scale = 2*(1-t*t), 8*t, 4*(1+t*t)
    require(a == b and 5*a*a == scale*scale and sign(a) > 0, "wrong minimizer")
    r = Q(1, 5)
    energy = 18 + 32/(1-r) + 2/r
    require(energy == 68, "harmonic energy")
    return dict(pairs=sum(counts.values()), ellipse="4u^2+v^2=1",
                E2="18+32/(1-u^2)+2/u^2", minimum=int(energy),
                excess="2(1-5u^2)^2/(u^2(1-u^2))", tau="sqrt(5)-2")


# Coordinates in the signed frame. Each (h,z) gives the omitted coordinate
# and the weight on its two mates. The other three entries equal scale.
class Split(NamedTuple):
    t: Q
    scale: int
    positive: tuple
    negative: tuple
    shared: tuple

    @property
    def segments(self):
        return len(self.positive) + 1


ONE = Split(Q(5, 29), 1000, ((780, 1378),), ((380, 843),), (95, 1079))
TWO = Split(Q(217, 1250), 10**6,
            ((815425, 1383297), (275288, 1161001)),
            ((414446, 824142), (-58232, 1062269)), (227966, 1139822))

ONE_AXES = (
    (1, 0, 0, 0, 0, 0), (29, 5, 5, -5, -5, -5), (29, -5, -5, 5, 5, 5),
    (44, -12, 8, -3, -3, -3), (85, 5, 5, -18, -5, -5),
    (2, 0, 1, 0, 0, 0), (16, -3, 6, 1, 1, 1), (16, 3, 6, -1, -1, -1),
    (3, 0, 1, 0, 0, 0), (32, 3, 13, -1, -1, -1), (32, -3, 13, 1, 1, 1),
    (3, 0, 0, 0, 0, 1), (19, 0, 0, 0, 0, 5),
)
TWO_AXES = (
    (1, 0, 0, 0, 0, 0),
    (1250, 217, 217, -217, -217, -217),
    (1250, -217, -217, 217, 217, 217),
    (171, -49, 31, -11, -11, -11),
    (234, -58, 44, -17, -17, -17),
    (318, 1, 1, -74, -1, -1),
    (421, 6, 6, -102, -5, -5),
    (833, 50, 50, -172, -46, -46),
    (2, 0, 1, 0, 0, 0),
    (128, -23, 38, 8, 8, 8),
    (16, -3, 6, 1, 1, 1),
    (128, 23, 38, -8, -8, -8),
    (16, 3, 6, -1, -1, -1),
    (36, 0, 13, 0, 0, 0),
    (493, 40, 197, -11, -11, -11),
    (493, -40, 197, 11, 11, 11),
    (3, 0, 0, 0, 0, 1),
    (17, 0, 0, 0, 0, 4),
    (9, 0, 0, 0, 0, -2),
)
MATES = tuple((0, *a, *b) for a in permutations((1, 2))
              for b in permutations((3, 4, 5)))
SIGNS6 = tuple(product((1, -1), repeat=6))


def permute(x, order):
    return tuple(x[i] for i in order)


def signed(s, x):
    return tuple(a*b for a, b in zip(s, x, strict=True))


@cache
def edge(split, s, k):
    """Ordered from W to P. Flipping s[k] preserves the signed P."""
    e = prod(s) * (1 if k < 3 else -1)

    def row(omit, mate, other):
        return signed(s, (omit if i == k else mate if i//3 == k//3 else other
                          for i in range(6)))

    p, q = split.t.as_integer_ratio()
    bridges = split.positive if e > 0 else split.negative
    h, z = split.shared
    return (row(q+e*p, q+e*p, q-e*p),
            *(row(b, m, split.scale) for b, m in bridges),
            row(e*h, z, split.scale))


@cache
def lower(s, support):
    balance = sum(1 if i < 3 else -1 for i in support)
    return tuple(0 if i not in support else s[i] *
                 (4 if len(support) == 4 and balance*(1 if i < 3 else -1) < 0 else 3)
                 for i in range(6))


# Rows of minors indexed by the columns retained. Expand along the last
# row. Adjacent flags share many prefixes, so cache only the lower orders.
COLS = [tuple(combinations(range(6), n)) for n in range(7)]
EXPANSION = [tuple(tuple((col, (-1)**(n-1-j),
                          COLS[n-1].index(cols[:j]+cols[j+1:]))
                         for j, col in enumerate(cols))
                   for cols in COLS[n]) for n in range(6)]


def minors(rows):
    prev = prefix_minors(rows[:-1])
    last = rows[-1]
    return tuple(sum(s*last[j]*prev[k] for j, s, k in terms)
                 for terms in EXPANSION[len(rows)])


@lru_cache(maxsize=16384)
def prefix_minors(rows):
    return minors(rows) if len(rows) > 1 else rows[0]


def normal6(face):
    # Lexicographic five-subsets omit coordinates 5,4,...,0.
    return tuple((-1)**i * d for i, d in enumerate(reversed(minors(face))))


def coverage6(split):
    """Pair actual facets globally and collect all generator sets by frame."""
    segments = split.segments
    require(len(split.negative) == segments-1 and split.scale > 0, "invalid edge")
    faces = {}
    groups = defaultdict(set)
    labels = Counter()
    for s in SIGNS6:
        minus = tuple(-x for x in s)
        for flag in permutations(range(6)):
            i, k = flag[0], flag[-1]
            order = (i, *(j for j in range(6) if j != i and j//3 == i//3),
                     *(j for j in range(6) if j//3 != i//3))
            e = prod(s) * (1 if i < 3 else -1)

            def basis(signs):
                return tuple(lower(signs, frozenset(flag[:j])) for j in range(1, 5))

            base, path = basis(s), edge(split, s, k)
            require(tuple(tuple(-x for x in g) for g in base + path)
                    == basis(minus) + edge(split, minus, k), "six-cube antipodes")
            framed = tuple(permute(signed(s, g), order) for g in base + path)
            for part in range(segments):
                labels[i, s[i]] += 1
                groups[e, order.index(k), part].update(framed[:4]+framed[4+part:6+part])
                cone = base + path[part:part+2]
                for j, ray in enumerate(cone):
                    # Rays have consistent chain order on a shared facet.
                    face = cone[:j] + cone[j+1:]
                    if face not in faces:
                        faces[face] = ray
                    else:
                        other = faces[face]
                        require(other is not None, "third incident cone")
                        n = normal6(face)
                        require(dot(n, ray)*dot(n, other) < 0, "folded six-cube facet")
                        faces[face] = None

    require(len(faces) == 138240*segments and all(x is None for x in faces.values()),
            "unpaired six-cube facet")
    require(len(labels) == 12 and set(labels.values()) == {3840*segments}, "missing label")
    require(len(groups) == 10*segments and all(len(g) == 17 for g in groups.values()),
            "incomplete ray groups")
    for (e, k, h), rays in groups.items():
        for order in MATES:
            require({permute(x, order) for x in rays} == groups[e, order.index(k), h],
                    "invalid mate permutation")
    return groups, len(faces)


def orbits6(segments):
    """Collapse each pair to signs, two omissions and two segment IDs."""
    orbits = Counter()
    parts = range(segments)
    for s in SIGNS6:
        if s[0] < 0:
            continue
        for e, k, l, a, b in product((1, -1), range(1, 6), range(1, 6), parts, parts):
            # Swap the two cones and normalize by the other sign vector.
            # The relative signs still equal s. The phase changes by prod(s).
            if e == -1 and prod(s) == -1:
                e, k, l, a, b = 1, l, k, b, a
            r, i, j = min((permute(s, p), p.index(k), p.index(l)) for p in MATES)
            orbits[e, r, i, j, a, b] += 1
    require(len(orbits) == 183*segments**2 and sum(orbits.values()) == 1600*segments**2,
            "pair orbits")
    return orbits


def cosine6(t):
    return Q(2, 3)*(1-t*t)/(1+t*t)


def certify6(split, trials):
    groups, facets = coverage6(split)
    orbits = orbits6(split.segments)
    c = cosine6(split.t)
    num, den = c.as_integer_ratio()
    used = Counter()
    zeros = 0

    @cache
    def test(v, x, y):
        r, d = reflection(v)
        return den*d*dot(x, y) + num*dot(x, tuple(dot(row, y) for row in r))

    for (e, s, k, l, a, b), multiplicity in orbits.items():
        left = sorted(groups[e, k, a])
        right = sorted(signed(s, g) for g in groups[e*prod(s), l, b])
        for v in trials:
            tight = 0
            for x, y in product(left, right):
                value = test(v, x, y)
                if value < 0:
                    break
                tight += value == 0
            else:
                zeros += tight
                used[v] += multiplicity
                break
        else:
            raise ValueError(f"no reflection for {(e, s, k, l, a, b)}")
    test.cache_clear()
    require(sum(used.values()) == 1600*split.segments**2 and zeros > 0, "six-cube count")
    value = 3*(1-c)/2
    require(value > Q(41, 74) and 5*(1-value)**2 < 1, "six-cube threshold")
    size = 3840*split.segments
    return dict(tau=str(split.t), C=str(c), L=str(value), a_squared=str((1-c)/2),
                facets=facets, cones=12*size, cone_pairs=12*size**2,
                grouped_pairs=sum(used.values()), orbits=len(orbits),
                generator_pairs=17**2*len(orbits), orbit_zeros=zeros,
                axis_use=[used[v] for v in trials], scale=split.scale,
                positive=split.positive, negative=split.negative, shared=split.shared)


def edge_obstruction():
    """The two Gram inequalities at a forced intermediate height, see REPORT."""
    def polynomial(t):
        return 17*t**4 + 40*t**3 + 46*t*t + 8*t - 3

    lo, hi = Q(173606, 10**6), Q(173607, 10**6)
    require(polynomial(lo) < 0 < polynomial(hi), "incorrect root bracket")
    t = Q(3, 14)
    h, c = (1-t)/(3*(1+t)), cosine6(t)
    y = (t-1, 1-t, t-1, -1-t, -1-t, -1-t)
    lower2 = (3*(1+t)+h*(1-t))**2/(c*c*dot(y, y))
    upper2 = 2*(1+h*h)/(1-c)
    require(lower2 > upper2 and polynomial(t) == Q(48249, 38416), "Gram conflict")
    # Check the cleared polynomial identity at five points (degree <= 4).
    for u in map(Q, range(5)):
        f = 1+u*u
        g = 2*(1-u*u)
        require((3*f-g)*(10*f+16*u)-4*g*g == 2*polynomial(u), "edge polynomial")
    limit = 3*(1-cosine6(hi))/2
    require(0 < limit-3*(1-cosine6(TWO.t))/2 < Q(1, 200000), "edge gap")
    return dict(tau=str(t), height=str(h), C=str(c), min_norm2=str(lower2),
                max_norm2=str(upper2), polynomial=str(polynomial(t)),
                root_interval=[str(lo), str(hi)], shared_edge_L_upper=str(limit))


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
    damaged = fan(23184, 98209)
    damaged[0, 1].pop()
    wrong = ((1, 0), (0, 2))
    folded = ONE._replace(positive=(ONE.shared,))
    tests = {"collapsed_bridge": lambda: coverage6(folded),
             "truncated_axes": lambda: certify6(TWO, TWO_AXES[:-1]),
             "missing_cone": lambda: coverage(damaged),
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
    p, q = 0, 1
    for _ in range(8):
        p, q = q, 4*q+p
    require((p, q) == (23184, 98209), "continued fraction")
    block = certify(p, q)
    require(Q(block["L"]) == Q(11257501249, 20365011074) > Q(11, 20) > Q(anchor["L"]),
            "bound regression")
    codec = certify(1292, 5473)
    require(Q(codec["C"]) == Q(28284465, 63245986), "codec cosine bound")
    endpoint = certify(Quadratic(-2, 1), 1)
    lift = certify(p, q, True)
    walls = [obstructions(m, t) for m in (6, 8) for t in (Q(1, 8), Q(1, 4))]
    require(sum(w["violates_diameter"] for w in walls) == 2, "partial controls")
    proxy = runpy.run_path(str(Path(__file__).with_name("odd.py")))["verify"]()
    single, double = certify6(ONE, ONE_AXES), certify6(TWO, TWO_AXES)
    require(Q(double["L"]) == Q(1797945, 3219178) > Q(single["L"]) == Q(483, 866),
            "split bounds")
    print(json.dumps(dict(baseline=anchor, codec=codec, rational=block, algebraic=endpoint,
                          harmonic=harmonic(), six_single=single, six=double,
                          edge_obstruction=edge_obstruction(),
                          product=lift, single_tier=walls, odd_proxy=proxy,
                          rejected=controls()), indent=2, sort_keys=True))


def check_search(path):
    """Optional independent replay of the integer axes emitted by the C search."""
    records = json.loads(Path(path).read_text(), parse_float=str)["split_six"]
    for record, split in zip(records, (ONE, TWO), strict=True):
        candidate = Split(Q(record["t"]), record["scale"],
                          tuple(map(tuple, record["positive"])),
                          tuple(map(tuple, record["negative"])), tuple(record["shared"]))
        require(candidate == split and record["z4"] == "4/3", "search path")
        axes6 = tuple(tuple(v) for v in record["axes"])
        require(all(len(v) == 6 and all(type(i) is int for i in v) for v in axes6),
                "nonintegral axis")
        result = certify6(split, axes6)
        require(record["orbits"] == result["orbits"], "search orbit count")
        print("C search verified", record["t"], "with", len(axes6), "axes")


def check_codec(path):
    """Weight-free check of the C11 codec on all 768 interior cone vectors."""
    lib = ct.CDLL(str(Path(path).resolve()))
    lib.antipodal_encode.argtypes = [
        ct.POINTER(ct.c_float), ct.c_size_t, ct.c_uint, ct.c_int, ct.c_int,
        ct.POINTER(ct.c_uint8),
    ]
    lib.antipodal_encode.restype = ct.c_int
    lib.antipodal_decode.argtypes = [
        ct.POINTER(ct.c_uint8), ct.c_size_t, ct.c_uint, ct.c_int,
        ct.POINTER(ct.c_float),
    ]
    lib.antipodal_decode.restype = ct.c_int

    tau = 1292 / 5473
    scale = 100 * 5473
    cells = fan(1292, 5473)
    points, expected = [], []
    for (winner, sign_w), pieces in sorted(cells.items()):
        code = 2 * winner + (sign_w < 0)
        for idx, (_, rays) in enumerate(pieces):
            # Even pieces are (w, b, pair, axis); odd pieces are (b, p, pair, axis).
            weights = (Q(1), Q(2), Q(1), Q(1, 2)) if idx % 2 == 0 else (Q(1), Q(10), Q(1), Q(1, 2))
            exact_pt = tuple(sum(w * r[coord] for w, r in zip(weights, rays, strict=True))
                             for coord in range(4))
            require(coordinates(rays, exact_pt) == list(weights), "interior cone mismatch")
            points.append(tuple(float(v / scale) for v in exact_pt))
            expected.append(code)
    require(len(points) == 768, "expected 768 ordered cones")

    # Cross-check that the float points match bench_smollm2_sphere.check_cells().
    direct = []
    for signs in product((-1, 1), repeat=4):
        e = [prod(signs) * x for x in (1, 1, -1, -1)]
        w = [1.0 + tau * x for x in e]
        for k in range(4):
            b, p = [1.0] * 4, [1.0] * 4
            b[k], b[k ^ 1] = (0.72, 1.48) if e[k] > 0 else (0.32, 0.68 + tau)
            p[k], p[k ^ 1] = 0.06 * e[k], 1.25
            for i, j in combinations([t for t in range(4) if t != k], 2):
                for winner in (i, j):
                    r = [0.0] * 4
                    r[i] = r[j] = 1.0
                    r[winner] += 0.5
                    for inside in ([w[t] + 2 * b[t] + r[t] for t in range(4)],
                                   [b[t] + 10 * p[t] + r[t] for t in range(4)]):
                        direct.append((tuple(inside[t] * signs[t] for t in range(4)),
                                       2 * winner + (signs[winner] < 0)))
    require(len(direct) == 768, "direct cone count")

    for label, pts, exp in (("fan", points, expected),
                            ("direct", [p for p, _ in direct], [c for _, c in direct])):
        for m, build_row, offset in (
            (4, lambda v: v, 0),
            (8, lambda v: (*v, *(x * 0.5 for x in v)), 0),
            (8, lambda v: (*(x * 0.5 for x in v), *v), 8),
        ):
            flat = [coord for v in pts for coord in build_row(v)]
            x_buf = (ct.c_float * len(flat))(*flat)
            ids = (ct.c_uint8 * len(pts))()
            require(lib.antipodal_encode(x_buf, len(pts), m, 1, 0, ids) == 1,
                    f"encode failed ({label}, m={m}, offset={offset})")
            got = list(ids)
            want = [c + offset for c in exp]
            require(got == want, f"cone label mismatch ({label}, m={m}, offset={offset})")
            y_buf = (ct.c_float * len(flat))()
            require(lib.antipodal_decode(ids, len(pts), m, 0, y_buf) == 1,
                    f"decode failed ({label}, m={m}, offset={offset})")
    # Negative control: unsupported dimension must fail cleanly.
    dummy_x = (ct.c_float * 4)(1.0, 0.0, 0.0, 0.0)
    dummy_id = (ct.c_uint8 * 1)()
    require(lib.antipodal_encode(dummy_x, 1, 5, 1, 0, dummy_id) == 0,
            "accepted invalid dimension")
    print("C11 codec verified on all 768 interior cone vectors (m=4 and both m=8 halves)")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        main()
    elif len(sys.argv) == 3 and sys.argv[1] == "--check-search":
        check_search(sys.argv[2])
    elif len(sys.argv) == 3 and sys.argv[1] == "--check-codec":
        check_codec(sys.argv[2])
    else:
        raise SystemExit("usage: verify_exact_q.py [--check-search PATH | --check-codec PATH]")

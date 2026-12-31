"""All extensions of the marked eight sites using at most six new lengths."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

from geometry import audit, distance, norm


def bisector(p, q):
    a, b = p[0] - q[0], p[1] - q[1]
    return 2*a + b, a + 2*b, norm(p) - norm(q)


def census(seed):
    """Record nonrational candidates by their exact sets of new squared lengths."""
    old = {distance(p, q) for p, q in combinations(seed, 2)}
    lines = [bisector(p, q) for p, q in combinations(seed, 2)]
    rational = set()
    irrational = {}
    for (a, b, c), (d, e, f) in combinations(lines, 2):
        det = a*e - b*d
        if det:
            rational.add((F(c*e - b*f, det), F(a*f - c*d, det)))
        elif a*f == c*d and b*f == c*e:
            raise AssertionError("coincident bisectors")

    def intersect(centre, radius2, line):
        # Solve N(x-centre)=radius2, a*x[0]+b*x[1]=c.
        x, y = centre
        a, b, c = line
        scale = 4*(a*a - a*b + b*b)
        h = c - a*x - b*y
        disc = radius2*scale - 3*h*h
        if disc < 0:
            return
        root = isqrt(disc)
        X = x*scale + 2*h*(2*a - b)
        Y = y*scale + 2*h*(2*b - a)
        for sign in (-1, 1):
            u, v = 2*sign*b, -2*sign*a
            if root*root == disc:
                rational.add((F(X + u*root, scale), F(Y + v*root, scale)))
                continue

            # The point is ((X,Y)+(u,v)*sqrt(disc))/scale. Store each
            # irrational term by its signed square so square factors cancel.
            key = (F(X, scale), F(Y, scale),
                   F(u*abs(u)*disc, scale**2), F(v*abs(v)*disc, scale**2))
            if key in irrational:
                continue
            fresh = set()
            for i, j in seed:
                r, s = X - i*scale, Y - j*scale
                base = F(norm((r, s)) + disc*norm((u, v)), scale**2)
                coeff = (2*r+s)*u + (2*s+r)*v
                if coeff or base not in old:
                    fresh.add((base, F(coeff*abs(coeff)*disc, scale**4)))
            irrational[key] = frozenset(fresh)

    for p, d, line in product(seed, old, lines):
        intersect(p, d, line)
    for p, q in combinations(seed, 2):
        a, b, c = bisector(p, q)
        for d, e in product(old, repeat=2):
            intersect(p, d, (a, b, c - d + e))
    return rational - set(seed), Counter(irrational.values())


def extensions(seed, singles):
    """Generate in increasing order, retaining the union of all new colours."""
    old = set(audit(seed)[0])
    costs = {p: {distance(p, q) for q in seed} - old for p in singles}

    def visit(chosen, fresh, remaining):
        for i, p in enumerate(remaining):
            extra = fresh | costs[p] | ({distance(p, q) for q in chosen} - old)
            if len(extra) > 6:
                continue
            added = chosen + (p,)
            if chosen and audit(seed + added)[1:] != (0, 0):
                continue
            yield added, len(extra)
            possible = [q for q in remaining[i+1:] if len(extra | costs[q]) <= 6]
            yield from visit(added, extra, possible)

    return dict(visit((), set(), sorted(singles)))

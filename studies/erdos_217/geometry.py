"""Integer area, lifted determinants and squared distances in two lattice bases."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm

SEED = ((0, 0), (-2, 1), (-1, -1), (0, 2), (2, 0), (-2, -1), (1, -3), (3, -2))
FORUM = ((4, -2), (4, -3), (2, 1), (3, -1), (2, 2), (-1, 0), (0, 0), (1, -1), (3, 1))
SMALL = (
    ((0, 0), (-1, 0), (-1, 1), (2, -1)),
    ((0, 0), (-1, 0), (-1, 1), (2, -1), (0, -2)),
    ((0, 0), (-1, 0), (-1, 1), (0, -1), (1, 1), (-2, -1)),
    ((0, 0), (-1, 0), (-1, 2), (1, 1), (2, -1), (0, -2), (2, -2)),
    SEED,
)


def norm(p, gaussian=False):
    a, b = p
    return a*a + b*b + (0 if gaussian else a*b)


def distance(p, q, gaussian=False):
    return norm((p[0] - q[0], p[1] - q[1]), gaussian)


def area(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def defects(points, gaussian=False):
    """Count actual circles. A line of four contributes four triples only."""
    heights = {p: norm(p, gaussian) for p in points}
    lines = sum(area(*t) == 0 for t in combinations(points, 3))
    circles = 0
    for p, q, r, s in combinations(points, 4):
        base = area(p, q, r)
        if base:
            lift = (heights[p] * area(q, r, s) - heights[q] * area(p, r, s)
                    + heights[r] * area(p, q, s) - heights[s] * base)
            circles += lift == 0
    return lines, circles


def audit(points, gaussian=False):
    if any(len(p) != 2 or any(type(x) not in (int, Fraction) for x in p) for p in points):
        raise TypeError("expected rational coordinate pairs")
    if len(set(points)) != len(points):
        raise AssertionError("duplicate site")
    unit = lcm(*(x.denominator for p in points for x in p))
    scaled = [(int(a * unit), int(b * unit)) for a, b in points]
    counts = Counter(Fraction(distance(p, q, gaussian), unit*unit)
                     for p, q in combinations(scaled, 2))
    return counts, *defects(scaled, gaussian)


def validate(points, gaussian=False):
    counts, lines, circles = audit(points, gaussian)
    if lines or circles or sorted(counts.values()) != list(range(1, len(points))):
        raise AssertionError("invalid crescent")
    return counts

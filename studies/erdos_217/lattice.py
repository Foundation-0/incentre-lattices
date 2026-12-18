"""Exhaust the lens on a diameter, with no distinguished point in the set."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt

from geometry import distance, norm


def disk(radius2, gaussian=False):
    side = isqrt(2*radius2)
    return [p for p in product(range(-side, side+1), repeat=2)
            if norm(p, gaussian) <= radius2]


def spectra(n, limit, gaussian=False):
    """Yield every rooted copy with the exact spectrum. Repetitions are allowed."""
    ball = disk(limit, gaussian)
    for q in ball:
        if q[0] <= 0 or not 0 <= q[1] <= q[0]:
            continue
        diameter = norm(q, gaussian)
        sites = [(0, 0), q] + [p for p in ball if 0 < norm(p, gaussian) <= diameter
                               and 0 < distance(p, q, gaussian) <= diameter]
        masks = [[1 << distance(x, y, gaussian) for y in sites] for x in sites]
        after = [sum(1 << j for j in range(i+1, len(sites)) if row[j] <= 1 << diameter)
                 for i, row in enumerate(masks)]

        def visit(chosen, used, candidates):
            if len(chosen) == n:
                if used.bit_count() == n-1:
                    counts = Counter(masks[i][j] for i, j in combinations(chosen, 2))
                    if sorted(counts.values()) == list(range(1, n)):
                        yield tuple(sites[i] for i in chosen)
                return
            while candidates.bit_count() >= n - len(chosen):
                bit = candidates & -candidates
                candidates -= bit
                i = bit.bit_length() - 1
                row = masks[i]
                extra = used
                for j in chosen:
                    extra |= row[j]
                    if extra.bit_count() >= n:
                        break
                else:
                    yield from visit(chosen + (i,), extra, candidates & after[i])

        yield from visit((0, 1), 1 << diameter, (1 << len(sites)) - 4)


def shape(points):
    """Normalise an ordered diameter to 0,1, allowing reflection."""
    diameter = max(distance(p, q) for p, q in combinations(points, 2))
    records = []
    for p, q in product(points, repeat=2):
        if distance(p, q) != diameter:
            continue
        a, b = q[0]-p[0], q[1]-p[1]
        for sign in (-1, 1):
            # Twice the inner product and the signed lattice area.
            records.append(tuple(sorted(((2*a+b)*(x-p[0]) + (a+2*b)*(y-p[1]),
                                         sign*(a*(y-p[1]) - b*(x-p[0])))
                                        for x, y in points)))
    return tuple((Fraction(x, diameter), Fraction(y, diameter)) for x, y in min(records))

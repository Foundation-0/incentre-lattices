"""Enumerate general-position sets and search their signed affine circuits."""

from functools import lru_cache
from itertools import combinations


def circuit(points):
    def minor(a, b, c):
        return a[0]*(b[1]-c[1]) + b[0]*(c[1]-a[1]) + c[0]*(a[1]-b[1])

    return tuple((-1)**i * minor(*(points[:i]+points[i+1:])) for i in range(4))


def census(n, hexagonal, size, k):
    points = [(x, y) for x in range(n) for y in range(n)
              if not hexagonal or abs(x+y-n+1) <= n//2]
    count = len(points)
    lines = [[0]*i for i in range(count)]
    # Pair differences are normalised only by taking their perpendicular.
    for j, (x, y) in enumerate(points):
        for i, (a, b) in enumerate(points[:j]):
            lines[j][i] = sum(1 << r for r in range(j+1, count)
                              if (b-y)*(points[r][0]-x) == (a-x)*(points[r][1]-y))

    @lru_cache(None)
    def excluded(i, j, v):
        """Fourth columns giving an unbalanced circuit. Only queried in general position."""
        blocked = 0
        for r in range(v+1, count):
            coefs = circuit([points[i], points[j], points[v], points[r]])
            if sum(c > 0 for c in coefs) != 2:
                blocked |= 1 << r
        return blocked

    def contains(mask, picked, need):
        while mask.bit_count() >= need:
            if need == 1:
                return True
            v = (mask & -mask).bit_length()-1
            mask &= mask-1
            rest = mask
            for i, j in combinations(picked, 2):
                rest &= ~excluded(i, j, v)
            if contains(rest, picked+(v,), need-1):
                return True
        return False

    def visit(mask, selected):
        need = size-len(selected)
        if not need:
            yield selected
            return
        while mask.bit_count() >= need:
            j = (mask & -mask).bit_length()-1
            if 2*(n-points[j][0]) < need:
                return
            mask &= mask-1
            rest = mask
            for i in selected:
                rest &= ~lines[j][i]
            yield from visit(rest, selected+(j,))

    total = misses = 0
    witness = []
    for chosen in visit((1 << count)-1, ()):
        total += 1
        if not contains(sum(1 << i for i in chosen), (), k):
            misses += 1
            if not witness:
                witness = [list(points[i]) for i in chosen]
    return [total, misses], witness


def join(left, right):
    """Push all slopes between blocks above the internal slopes."""
    n = len(left)+len(right)
    height = max(left+right)+1
    return left+[y+(n+1)*height for y in right]


def pascal(cup, cap):
    if min(cup, cap) == 1:
        return [0]
    return join(pascal(cup-1, cap), pascal(cup, cap-1))


def two_blocks():
    left = join(join([0], pascal(2, 5)), pascal(3, 4))
    right = [max(left)-y for y in left]
    return list(enumerate(join(left, right)))


def balanced_counts(points):
    """Count general-position four-sets and all convex subsets through size seven."""
    blocked = {}
    for t in combinations(range(len(points)), 4):
        v = circuit([points[i] for i in t])
        if not all(v) or sum(v) or any(sum(c*points[i][j] for c, i in zip(v, t))
                                       for j in range(2)):
            raise AssertionError("singular or invalid circuit")
        if sum(c > 0 for c in v) != 2:
            blocked[t[:3]] = blocked.get(t[:3], 0) | (1 << t[3])
    counts = [0]*8

    def grow(mask, prefix):
        counts[len(prefix)] += 1
        if len(prefix) == 7:
            raise AssertionError("convex heptagon")
        while mask:
            j = (mask & -mask).bit_length()-1
            mask &= mask-1
            remaining = mask
            for a, b in combinations(prefix, 2):
                remaining &= ~blocked.get((a, b, j), 0)
            grow(remaining, prefix+(j,))

    grow((1 << len(points))-1, ())
    return counts

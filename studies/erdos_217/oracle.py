"""Independent checks by projection onto lines and by Ptolemy's theorem."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt


def _rational(value):
    if type(value) not in (int, Fraction):
        raise TypeError("expected an integer or fraction")
    return Fraction(value)


def _rectify(points, gaussian=False):
    for a, b in points:
        a, b = _rational(a), _rational(b)
        yield (a, b) if gaussian else (a + b / 2, b / 2)


def _equality(x, y, z):
    """Do the square roots of the two smaller values sum to the largest?"""
    a, b, c = sorted((x, y, z))
    return c >= a + b and (c - a - b) ** 2 == 4 * a * b


def audit(points, gaussian=False):
    """Return squared-distance counts, collinear triples and cyclic quadruples."""
    points = tuple(points)
    # Clear the factor of two once on integral input.
    integral = all(type(a) is int and type(b) is int for a, b in points)
    if integral:
        pts = tuple((2*a, 2*b) if gaussian else (2*a + b, b) for a, b in points)
    else:
        pts = tuple(_rectify(points, gaussian))
    if len(set(pts)) != len(pts):
        raise AssertionError("repeated point")
    metric = 1 if gaussian else 3
    labels = range(len(pts))
    d = {}
    for i, j in combinations(labels, 2):
        x, y = pts[i]
        u, v = pts[j]
        d[i, j] = (x - u) ** 2 + metric * (y - v) ** 2
    straight = {(i, j, k) for i, j, k in combinations(labels, 3)
                if _equality(d[i, j], d[j, k], d[i, k])}
    circles = 0
    for i, j, k, l in combinations(labels, 4):
        # Ptolemy equality also holds on a line.
        if (i, j, k) not in straight:
            circles += _equality(d[i, j] * d[k, l], d[i, k] * d[j, l],
                                 d[i, l] * d[j, k])
    counts = Counter(Fraction(v, 4) for v in d.values()) if integral else Counter(d.values())
    return counts, len(straight), circles


def validate(points, gaussian=False):
    """Raise on any violation of the planar crescent conditions."""
    points = tuple(points)
    counts, lines, circles = audit(points, gaussian)
    if lines or circles or sorted(counts.values()) != list(range(1, len(points))):
        raise AssertionError((counts, lines, circles))
    return counts


# The Euclidean image of a rectified pair (x,y) is (x,sqrt(3)y).
def _dot(u, v):
    return u[0] * v[0] + 3 * u[1] * v[1]


def _perp(v):
    return -3 * v[1], v[0]


def _sub(u, v):
    return u[0] - v[0], u[1] - v[1]


def _step(p, direction, t):
    return p[0] + t * direction[0], p[1] + t * direction[1]


def _norm(v):
    return _dot(v, v)


def _intersections(seed, old):
    """Yield foot, direction, parameter squared. Each sign gives a point."""
    lines = []
    for p, q in combinations(seed, 2):
        axis = _sub(q, p)
        direction = _perp(axis)
        lines.append((_step(p, axis, Fraction(1, 2)), direction))
        # Two circles. Compute the foot of their common chord.
        for r in old:
            for s in old:
                h = (r - s + _norm(axis)) / (2 * _norm(axis))
                foot = _step(p, axis, h)
                yield foot, direction, (r - h * h * _norm(axis)) / _norm(direction)

    for p, v in lines:
        for centre in seed:
            h = _dot(_sub(centre, p), v) / _norm(v)
            foot = _step(p, v, h)
            gap = _norm(_sub(centre, foot))
            for r in old:
                yield foot, v, (r - gap) / _norm(v)

    for (p, u), (q, v) in combinations(lines, 2):
        normal = _perp(v)
        divisor = _dot(u, normal)
        height = _dot(_sub(q, p), normal)
        if divisor:
            yield _step(p, u, height / divisor), u, Fraction(0)
        elif not height:
            raise AssertionError("coincident bisectors")


def _label(offset, direction, square, sign):
    """Represent a rational plus a signed square root by its two rational data."""
    base = _norm(offset) + square * _norm(direction)
    coefficient = 2 * sign * _dot(offset, direction)
    return base, coefficient * abs(coefficient) * square


def census(seed):
    """Classify points adding at most six squared distances to the eight sites.

    Each saving costs an old distance or a tie. Two savings place the new
    point on two circles, on a circle and a bisector or on two bisectors.
    A complete ordered distance list determines a point by trilateration.
    """
    sites = tuple(_rectify(seed))
    if len(sites) != 8 or len(set(sites)) != 8:
        raise AssertionError("expected eight distinct sites")
    old = {_norm(_sub(p, q)) for p, q in combinations(sites, 2)}
    known = {(d, 0) for d in old}
    rational = set()
    signatures = set()
    groups = Counter()
    for foot, direction, square in _intersections(sites, old):
        if square < 0:
            continue
        n, d = square.as_integer_ratio()
        root = isqrt(n * d)
        if root ** 2 == n * d:
            for sign in (-1, 1):
                point = _step(foot, direction, Fraction(sign * root, d))
                if point not in sites:
                    fresh = {_norm(_sub(point, p)) for p in sites} - old
                    if len(fresh) <= 6:
                        x, y = point
                        rational.add((x - y, 2 * y))
        else:
            for sign in (-1, 1):
                signature = tuple(_label(_sub(foot, p), direction, square, sign)
                                  for p in sites)
                if signature not in signatures:
                    signatures.add(signature)
                    fresh = frozenset(signature) - known
                    if len(fresh) <= 6:
                        groups[fresh] += 1
    return rational, groups


def summary(groups):
    costs = Counter()
    for fresh, count in groups.items():
        costs[len(fresh)] += count
    return {
        "irrational": sum(groups.values()),
        "by_cost": dict(sorted(costs.items())),
        "six_pairs": sum(comb(count, 2) for fresh, count in groups.items()
                         if len(fresh) == 6),
        "max_rational": max((sum(y == 0 for _, y in fresh) for fresh in groups),
                            default=0),
    }


def compatible_sets(seed, singles):
    """Independent enumeration via pair compatibility and clique intersection."""
    sites = tuple(_rectify(seed))
    old = {_norm(_sub(p, q)) for p, q in combinations(sites, 2)}
    coords = dict(zip(singles, _rectify(singles)))
    costs = {p: {_norm(_sub(x, q)) for q in sites} - old for p, x in coords.items()}
    neighbours = {p: set() for p in coords}
    for p, q in combinations(sorted(coords), 2):
        if len(costs[p] | costs[q]) > 6:
            continue
        if len((costs[p] | costs[q] | {_norm(_sub(coords[p], coords[q]))}) - old) <= 6:
            neighbours[p].add(q)
    result = {(p,): len(c) for p, c in costs.items()}

    def cliques(prefix, candidates):
        for p in candidates:
            new = prefix + (p,)
            h, c, q = audit(seed + new)
            if not c and not q and len(h) <= len(old) + 6:
                result[new] = len(h) - len(old)
                cliques(new, candidates & neighbours[p])

    for p, possible in neighbours.items():
        cliques((p,), possible)
    return result


def palette_counts(n, bound, gaussian=False):
    """Count rooted occurrences by fixing every allowed length before any clique."""
    def metric(p, q):
        x, y = p[0] - q[0], p[1] - q[1]
        return x*x + y*y if gaussian else ((2*x+y)**2 + 3*y*y)//4

    origin = (0, 0)
    box = range(-bound, bound + 1)
    disk = [(a, b) for a in box for b in box if 0 < metric((a, b), origin) <= bound]
    labels = {metric(p, origin) for p in disk}
    target = list(range(1, n))
    counts = Counter()
    for allowed in combinations(sorted(labels), n-1):
        diameter = allowed[-1]
        for q in disk:
            if q[1] < 0 or q[0] < q[1] or metric(q, origin) != diameter:
                continue
            sites = [p for p in disk if metric(p, origin) in allowed and metric(p, q) in allowed]
            if len(sites) < n-2:
                continue
            forward = {p: {z for z in sites[i+1:] if metric(z, p) in allowed}
                       for i, p in enumerate(sites)}
            stack = [((origin, q), set(sites))]
            while stack:
                chosen, pool = stack.pop()
                if len(chosen) == n:
                    h = Counter(metric(p, r) for p, r in combinations(chosen, 2))
                    if sorted(h.values()) == target:
                        _, c, t = audit(chosen, gaussian)
                        counts[diameter, c, t] += 1
                elif len(pool) + len(chosen) >= n:
                    stack.extend((chosen + (p,), pool & forward[p]) for p in pool)
    return counts

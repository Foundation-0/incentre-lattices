"""Exact replay of the six-vector shell obstruction in shell.md."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, isqrt

O, A, B = (0, 0), (1, 0), (0, 1)
TRIANGLE = (O, A, B)
DIAMOND = TRIANGLE + ((1, 1),)
PATH = (O, A, (-1, 1))
SHARP = PATH + ((-4, -2), (-3, -2), (-4, -1), (2, -6), (3, -6), (2, -5))


def require(ok, context):
    if not ok:
        raise AssertionError(context)


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def scale(t, p):
    return p[0] * t, p[1] * t


def norm(p):
    x, y = p
    return x*x + x*y + y*y


def cross(p, q):
    return p[0]*q[1] - p[1]*q[0]


def area(a, b, c):
    return cross(sub(b, a), sub(c, a))


def circle(o, a, b, c):
    u, v, w = sub(a, o), sub(b, o), sub(c, o)
    return norm(u)*cross(v, w) + norm(v)*cross(w, u) + norm(w)*cross(u, v)


def general(points):
    return (all(area(*p) for p in combinations(points, 3))
            and all(circle(*p) for p in combinations(points, 4)))


def hist(points):
    return Counter(norm(sub(x, y)) for x, y in combinations(points, 2))


def admissible(points, edges):
    h = hist(points)
    return len(h) <= 8 and h[1] == edges and general(points)


def rotations(points):
    for _ in range(6):
        yield points
        points = tuple((-y, x+y) for x, y in points)


UNITS = tuple(r[0] for r in rotations((A,)))
THREES = tuple(r[0] for r in rotations(((1, 1),)))


def components():
    shapes = {frozenset((O, A))}
    counts = [1]
    types = {(1, 0), (2, 1)}
    for n in range(3, 6):
        shapes = {s | {p} for s in shapes for x in s for u in UNITS
                  if (p := add(x, u)) not in s and general((*s, p))}
        counts.append(len(shapes))
        types.update((n, hist(s)[1]) for s in shapes)
    require(counts == [1, 6, 13, 0], counts)
    cases = {c for k in range(1, 10)
             for c in combinations_with_replacement(sorted(types), k)
             if tuple(map(sum, zip(*c))) == (9, 8)}
    require(cases == {
        ((1, 0), (4, 3), (4, 5)),
        ((2, 1), (3, 2), (4, 5)),
        ((1, 0), (1, 0), (3, 3), (4, 5)),
        ((3, 2), (3, 3), (3, 3)),
    }, cases)
    return counts


def bisector(p, q):
    x, y = sub(p, q)
    a, b, c = 2*x+y, x+2*y, norm(p)-norm(q)
    g = gcd(a, b, c)
    if (a, b) < (0, 0):
        g = -g
    return a//g, b//g, c//g


def intersections(lines):
    for (a, b, c), (x, y, z) in combinations(lines, 2):
        d = a*y - b*x
        if d:
            yield F(c*y-b*z, d), F(a*z-c*x, d)


def evaluate(base, velocity, t):
    return tuple(add(p, scale(t, v)) for p, v in zip(base, velocity))


def forced_bad(base, velocity):
    samples = [evaluate(base, velocity, t) for t in range(5)]
    for size, det in ((3, area), (4, circle)):
        for indices in combinations(range(len(base)), size):
            if all(det(*(s[i] for i in indices)) == 0 for s in samples):
                return True
    return False


def squared(p, v):
    return norm(p), norm(add(p, v))-norm(p)-norm(v), norm(v)


def palette(base, velocity):
    return {squared(sub(x, y), sub(u, v))
            for (x, u), (y, v) in combinations(zip(base, velocity), 2)}


def difference(f, g):
    return tuple(x-y for x, y in zip(f, g))


def roots(poly):
    """Rational roots. None denotes a polynomial identity."""
    c, b, a = map(F, poly)
    if a == 0:
        if b:
            return {-c/b}
        return set() if c else None
    d = b*b - 4*a*c
    if d < 0:
        return set()
    s = F(isqrt(d.numerator), isqrt(d.denominator))
    return {(-b+s)/(2*a), (-b-s)/(2*a)} if s*s == d else set()


def collisions(polys):
    require(len(polys) >= 9, polys)
    return {t for f, g in combinations(sorted(polys)[:9], 2)
            for t in roots(difference(f, g))}


def placements(u, v, stats):
    """Translate v relative to u. Return isolated placements and affine families."""
    centres = {sub(p, q) for p in u for q in v}
    require(len(centres) + 2 >= 9, (u, v))
    edges = hist(u)[1] + hist(v)[1]

    def join(t):
        return u + tuple(add(t, x) for x in v)

    old = {add(d, c) for c in centres for d in THREES}
    stats["shifts_at_norm_three"] += len(old)
    require(not any(admissible(join(t), edges) for t in old), (u, v))
    lines = {bisector(p, q) for p, q in combinations(centres, 2)}
    stats["bisectors"] += len(lines)
    active = {}
    for a, b, c in sorted(lines):
        t = (0, F(c, b)) if b else (F(c, a), 0)
        base, velocity = join(t), (O,)*len(u) + ((b, -a),)*len(v)
        polys = palette(base, velocity)
        if len(polys) <= 8 and not forced_bad(base, velocity):
            variable = sorted(f for f in polys if f[2])
            slopes = Counter(f[1] for f in variable)
            if u == PATH:
                require(len(variable) >= 5 and max(slopes.values()) <= 3, polys)
            else:
                require(len(variable) == 6, polys)
            active[a, b, c] = base, velocity, variable
    fixed = []
    shifts = set(intersections(lines))
    stats["bisector_intersections"] += len(shifts)
    for t in sorted(shifts):
        pts = join(t)
        if admissible(pts, edges):
            if u == PATH:
                require(len(hist(pts)) >= 7, pts)
                require(any(a*t[0]+b*t[1] == c for a, b, c in active), pts)
                stats["path_intersections_covered"] += 1
            else:
                require(len(hist(pts)) == 8, pts)
                fixed.append(pts)
    return fixed, list(active.values())


def inverse_gram(b, c):
    return F(2*b-c, 3), F(2*c-b, 3)


def fixed_diamond(points, stats):
    radii = hist(points)
    extra = set()
    for f, g, h in product(radii, repeat=3):
        y = inverse_gram(1+f-g, 1+f-h)
        if norm(y) != f:
            continue
        if all(norm(sub(x, y)) in radii for x in points) and general(points+(y,)):
            extra.add(y)
    stats["diamond_extra_points"] += len(extra)
    for y, z in combinations(extra, 2):
        require(not admissible(points+(y, z), 8), (points, y, z))


def moving_diamond(base, velocity, variable, stats):
    """Any eighth point must lie on at most one surviving affine trajectory."""
    allowed = variable + [(1, 0, 0), (3, 0, 0)]
    candidates = {(add(x, d), O) for x in TRIANGLE for d in UNITS + THREES}
    for f, g, h in product(variable, repeat=3):
        p, q = difference(f, g), difference(f, h)
        require(p[2] == q[2] == 0, (f, g, h))
        candidates.add((inverse_gram(1+p[0], 1+q[0]), inverse_gram(p[1], q[1])))
    survivors = set()
    special = set()
    for y, v in candidates:
        points, speeds = base + (y,), velocity + (v,)
        polys = palette(points, speeds)
        if len(polys) <= 8:
            if not forced_bad(points, speeds):
                survivors.add((y, v))
            continue
        new = next(q for q in sorted(polys) if q not in allowed)
        for f in allowed:
            for t in roots(difference(new, f)):
                frozen = evaluate(points, speeds, t)
                if len(hist(frozen)) <= 8 and general(frozen):
                    special.add((t, frozen[-1]))
    require(len(survivors) <= 1, survivors)
    for t, y in special:
        require(any(add(p, scale(t, v)) == y for p, v in survivors), (t, y))
    stats["diamond_trajectories"] += len(candidates)
    stats["diamond_surviving_trajectories"] += len(survivors)


def matches(left, right):
    """If f(t) = u(s) and g(t) = v(s), first solve s = b + at."""
    for f, g in combinations(left, 2):
        for u, v in permutations(right, 2):
            d = u[1]-v[1]
            if not d:
                continue
            a = F(f[1]-g[1], d)
            b = F(f[0]-g[0]-u[0]+v[0], d)
            i, j, k = u
            eq = difference(f, (i+j*b+k*b*b, a*(j+2*k*b), k*a*a))
            solutions = roots(eq)
            if solutions is None:
                yield True, b, a
            else:
                for t in solutions:
                    yield False, t, b+t*a


def values(polys, t):
    return {c+b*t+a*t*t for c, b, a in polys}


def two_triangles(first, second, stats):
    p, v, left = first
    q, w, right = second
    tests = set()
    for identity, b, a in set(matches(left, right)):
        if not identity:
            stats["isolated_matches"] += 1
            tests.add((b, a))
            continue
        stats["affine_matches"] += 1
        base = p + evaluate(q, w, b)[3:]
        velocity = v + tuple(scale(a, z) for z in w[3:])
        polys = palette(base, velocity)
        if len(polys) <= 8:
            require(forced_bad(base, velocity), (base, velocity))
        else:
            tests.update((t, b+a*t) for t in collisions(polys))
    stats["triangle_parameter_pairs"] += len(tests)
    for t, s in tests:
        if len({1, 3} | values(left, t) | values(right, s)) <= 8:
            points = evaluate(p, v, t) + evaluate(q, w, s)[3:]
            stats["triangle_full_tests"] += 1
            require(not admissible(points, 8), points)


def run():
    stats = Counter()
    counts = components()
    triangles = list(rotations(TRIANGLE))[:2]
    for shape in triangles + list(rotations(PATH)):
        fixed, families = placements(DIAMOND, shape, stats)
        stats["diamond_fixed"] += len(fixed)
        stats["diamond_lines"] += len(families)
        for points in fixed:
            fixed_diamond(points, stats)
        for family in families:
            moving_diamond(*family, stats)
    lines = []
    for shape in triangles:
        _, families = placements(PATH, shape, stats)
        lines.extend(families)
    stats["triangle_lines"] = len(lines)
    for first, second in combinations_with_replacement(lines, 2):
        two_triangles(first, second, stats)
    require(general(SHARP) and hist(SHARP) == {
        1: 8, 3: 1, 19: 5, 21: 3, 27: 4, 28: 7, 31: 3, 37: 3, 39: 2
    }, SHARP)
    return {"connected_counts": counts, **dict(sorted(stats.items()))}


if __name__ == "__main__":
    print(run())

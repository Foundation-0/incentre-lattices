"""Expand the dissection and check all tile edges in Cartesian coordinates."""

from collections import Counter
from math import gcd


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def scale(k, p):
    return k * p[0], k * p[1]


def step(p, q, n):
    x, rx = divmod(q[0] - p[0], n)
    y, ry = divmod(q[1] - p[1], n)
    if rx or ry:
        raise ValueError("Non-integral grid step")
    return x, y


def grid(origin, x, y, cols, rows, triangular=False):
    for i in range(cols):
        p = add(origin, scale(i, x))
        height = rows - i if triangular else rows
        for j in range(height):
            q = add(p, x)
            r = add(p, y)
            yield p, q, r
            if not triangular or j + 1 < height:
                yield q, r, add(q, y)
            p = r


def subdivide(p, q, r, n):
    yield from grid(p, step(p, q, n), step(p, r, n), n, n, True)


def check(u, v, extra=0):
    """Return the number of tiles after checking lengths and oriented coverage."""
    if any(type(n) is not int for n in (u, v, extra)):
        raise TypeError("Expected integer parameters")
    if not 0 < u < v < 2 * u or gcd(u, v) != 1:
        raise ValueError("Expected coprime integers with 0 < u < v < 2u")

    # (x,y) represents (x, y sqrt(D)) divided by 2u².
    D = 4 * u * u - v * v
    a, b, c = u * u, v * v - u * u, u * v
    unit = 2 * a
    east, up, down = (unit, 0), (c, u), (c, -u)
    west, south, back = (-unit, 0), (-c, -u), (-c, u)
    d = v - u
    m = (v - 1) // d
    if extra < 0:
        raise ValueError("Negative increment")
    h = m + extra
    g = m + h + v
    origin = (0, 0)
    S = scale(b * c, down)
    Y = scale(h * u * b, up)
    L = scale(m * u * b, west)
    R = add(scale(a * b, east), scale(b * c, south))

    def stack(start, count, first, axis, forward, cross_step):
        for s in range(first, first + count):
            # Solve p u + r v = s b - a by the least non-negative residue of r.
            r = ((s * b - a) * pow(v, -1, u)) % u
            p, rem = divmod(s * b - a - r * v, u)
            if rem or p < 0:
                raise ValueError("Invalid strip decomposition")
            yield from grid(start, scale(a, axis), cross_step, p, u)
            left = add(start, scale(p * a, axis))
            top = add(left, scale(u, cross_step))
            right = add(left, scale(u * a, axis))
            far = add(right, scale(v * b, forward))
            yield from subdivide(left, top, right, u)
            yield from subdivide(right, top, far, v)
            yield from grid(right, scale(c, axis), scale(b, forward), r, v)
            start = add(start, scale(u, cross_step))

    def tiles():
        yield from stack(origin, h, v, down, east, scale(b, up))
        yield from stack(Y, m, h, south, west, scale(b, back))
        # The extra factor u in the denominator makes the step along -H integral.
        side = (b * (2 * a - v * v), -b * v)
        yield from stack(origin, u, m, west, south, side)
        yield from grid(L, scale(b, west), scale(c, south), m * d, b)
        yield from subdivide(origin, S, R, b)

    # The net oriented multiplicity on a line is zero at infinity.
    # Its jumps at edge endpoints determine it even across T-junctions.
    events = Counter()

    def trace(p, q, r, sign, lengths):
        turn = (q[0] - p[0]) * (r[1] - p[1]) - (r[0] - p[0]) * (q[1] - p[1])
        if not turn:
            raise ValueError("Degenerate triangle")
        if turn < 0:
            q, r = r, q
        squares = []
        for start, end in ((p, q), (q, r), (r, p)):
            x, y = start
            dx, dy = end[0] - x, end[1] - y
            squares.append(dx * dx + D * dy * dy)
            divisor = gcd(dx, dy)
            if dx < 0 or (dx == 0 and dy < 0):
                divisor = -divisor
            line = dx // divisor, dy // divisor, (dx * y - dy * x) // divisor
            events[line, start] += sign
            events[line, end] -= sign
        if sorted(squares) != lengths:
            raise ValueError("Wrong squared side lengths")

    target = sorted((unit * g * b * n) ** 2 for n in (u, u, v))
    tile = sorted((unit * n) ** 2 for n in (a, b, c))
    A = add(scale(m * v * b, west), scale(b * c, south))
    B = add(S, scale(h * v * b, east))
    C = add(Y, scale(m * u * b, back))
    trace(A, B, C, -1, target)
    count = 0
    for triangle in tiles():
        trace(*triangle, 1, tile)
        count += 1
    if any(events.values()):
        raise ValueError("Uncancelled endpoint on a supporting line")
    if count != b * g * g:
        raise ValueError("Wrong tile count")
    return count

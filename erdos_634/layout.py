"""Three stacks of strips. Coordinates are in the basis (E/u, W/u)."""

from math import gcd
from typing import NamedTuple

Point = tuple[int, int]


class Piece(NamedTuple):
    # From p, the two sides end at q and r. Zero rows denotes a triangle.
    p: Point
    q: Point
    r: Point
    cols: int
    rows: int = 0


def move(p, distance, direction):
    return p[0] + distance * direction[0], p[1] + distance * direction[1]


def layout(u, v, g):
    if any(type(t) is not int for t in (u, v, g)):
        raise TypeError("Integer parameters required")
    if not 0 < u < v < 2 * u or gcd(u, v) != 1:
        raise ValueError("Invalid pair")
    a, b, c, d = u * u, v * v - u * u, u * v, v - u
    m = (u + d - 1) // d
    h, j = m, g - v - m
    if j < m:
        raise ValueError("Below the construction threshold")
    O = (0, 0)
    E, W, J = (u, 0), (0, u), (v, -u)
    neg_E, neg_W, neg_J, neg_H = (-u, 0), (0, -u), (-v, u), (u, -v)
    S = move(O, b * c, J)
    Y = move(O, h * u * b, W)
    L = move(O, m * u * b, neg_E)
    M = move(O, j * v * b, neg_E)
    R = move(O, a * b, neg_H)
    A = move(M, b * c, neg_W)
    B = move(S, h * v * b, E)
    C = move(Y, j * u * b, neg_J)

    def stack(start, index, depth, K, F, G):
        for i in range(depth):
            s = index + i
            p, r = s * d - u, s * d
            left = move(start, i * u * b, G)
            right = move(left, s * u * b, K)
            near = move(left, p * a, K)
            far = move(right, -r * c, K)
            upper = move(near, u * b, G)
            outer = move(far, v * b, F)
            if p:
                yield Piece(left, near, move(left, u * b, G), p, u)
            yield Piece(near, upper, far, u)
            yield Piece(far, upper, outer, v)
            yield Piece(far, right, outer, r, v)

    groups = (
        list(stack(O, v, h, J, E, W)),
        list(stack(Y, h, j, neg_W, neg_E, neg_J)),
        list(stack(O, m, u, neg_E, neg_W, neg_H)),
        [Piece(L, M, move(L, b * c, neg_W), j * v - m * u, b)],
        [Piece(O, S, R, b)],
    )
    return (A, B, C), groups

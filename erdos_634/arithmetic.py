"""Finite checks on the strip threshold and the local seam inequality."""

from fractions import Fraction
from math import gcd


def rate(u, v):
    d = v - u
    if v*v - u*u <= u*v + 2*d:
        return Fraction(u + v - 2, v)
    choices = []
    for t in range(1, d + 1):
        for k in (0, t*u // d, (t*u + d - 1) // d):
            x = t*v + k*d
            choices.append(Fraction(x + k*u + abs(k*d - t*u) - 2, x))
    return min(choices)


def check():
    strips = seams = 0
    for v in range(3, 81):
        for u in range(v // 2 + 1, v):
            if gcd(u, v) != 1:
                continue
            a, b, c = u*u, v*v - u*u, u*v
            m = (v - 1) // (v - u)
            for s in range(1, v + 1):
                w = s*b - a
                feasible = any((w - r*v) % u == 0 for r in range(w // v + 1))
                if feasible != (s >= m):
                    raise ValueError("Strip threshold")
                strips += 1
            if v > 25:
                continue
            # Direct minimisation for x <= max(b,v). For each x the smallest
            # |y|+|z| occurs next to y=0 or z=0 in the affine residue class.
            # Enumerate a whole period on either side of both breakpoints.
            best = None
            for x in range(1, max(b, v) + 1):
                y0 = (-a*x * pow(b, -1, c)) % c
                for y in range(y0 - c * (2 + a*x // (b*c)), c + 1, c):
                    z, rem = divmod(-a*x - b*y, c)
                    if rem:
                        raise ValueError("Edge relation")
                    ratio = Fraction(x + abs(y) + abs(z) - 2, x)
                    if best is None or ratio < best:
                        best = ratio
            if best != rate(u, v):
                raise ValueError("Seam rate")
            seams += 1
    if rate(39, 68) != Fraction(475, 320):
        raise ValueError("Mixed seam")
    return strips, seams + 1

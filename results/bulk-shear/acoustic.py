#!/usr/bin/env python3
"""Exact Bloch lower bounds for the two-site cube. See ACOUSTIC.md.

SymPy performs integer polynomial arithmetic. The final sign checks use
Python integers in Z[sqrt(D)]. Neither floating-point tests nor assertions
are used for acceptance.
"""
import argparse
from itertools import product
from math import prod

import sympy as sp


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def positive(a, b, D):
    """Is a+b sqrt(D) strictly positive, for D=2 or 3?"""
    if b == 0:
        return a > 0
    if b > 0:
        return a >= 0 or D*b*b > a*a
    return a > 0 and a*a > D*b*b


def check_coefficients(poly, D):
    # Reduce the fourth indeterminate w modulo w^2-D. The other three
    # indeterminates are signed half-angle tangents, so only even powers
    # may survive in a principal minor.
    coefficients = {}
    for (i, j, k, n), value in poly.terms():
        pair = coefficients.setdefault((i, j, k), [0, 0])
        pair[n % 2] += int(value)*D**(n//2)
    count = 0
    for exponents, (a, b) in coefficients.items():
        if a == 0 and b == 0:
            continue
        require(all(e % 2 == 0 for e in exponents), f"odd power at {exponents}")
        require(positive(a, b, D), f"negative coefficient {a}+{b} sqrt({D}) at {exponents}")
        count += 1
    return count


def check_arm_phases():
    """Sum the eight arm orbits for balanced waves and the imbalanced corner."""
    delta = sp.Symbol("delta")
    b = sp.symbols("b0:3")
    diagonal = sp.zeros(3)
    coupling = sp.zeros(3)
    balanced = sp.zeros(3)
    for s in product((-1, 1), repeat=3):
        v = sp.Matrix(s)
        part = (1 + delta*prod(s)) * v * v.T / 8
        diagonal += part
        coupling += (-s[0]*s[1]) * part
        # exp(i s.q/2) times sqrt(L), with b the half-angle tangents.
        balanced += prod(1+sp.I*x*y for x, y in zip(s, b)) * v * v.T / 8
    require(diagonal.expand() == sp.eye(3), "body diagonal blocks")
    require(coupling.expand() == sp.Matrix([[0, -1, 0], [-1, 0, 0], [0, 0, 0]]),
            "coupling depends on imbalance or has incorrect sign")
    require(balanced.expand() == sp.Matrix(3, 3, lambda i, j: 1 if i == j else -b[i]*b[j]),
            "half-angle coupling matrix")


def certify(D, overclaim=False):
    # Each case provides d, d*alpha and d*r as polynomials in w=sqrt(D).
    variables = sp.symbols("u0:3 w")
    *u, w = [sp.Poly(v, *variables, domain=sp.ZZ) for v in variables]
    if D == 2:
        d, da, dr = 2, 2-w, 4
        powers, expected = (0, 0, 0), (24, 115, 321)
    else:
        d, da, dr = 4, 3-w, 6+2*w
        powers, expected = (0, 1, 5), (24, 206, 1706)
    root = sp.sqrt(D)
    alpha = da.as_expr().subs(variables[-1], root)/d
    r = sp.sympify(dr).subs(variables[-1], root)/d
    if overclaim:
        alpha += sp.Rational(1, 64)
    require(0 < alpha and 3*alpha < 1, "invalid Schur pivot")
    # The corner wave contains a block [[1+r,1],[1,1]]. Its determinant
    # after shifting by 2*alpha must vanish for the claimed sharp bound.
    det = sp.expand((1+r-2*alpha)*(1-2*alpha)-1)
    require(det >= 0, "q=(pi,pi,0) violates the proposed lower bound")
    require(det == 0, "corner wave does not attain the bound")
    if D == 3:
        require(sp.expand((3*r-4)**2 - r**2 - 4) == 0 and 3*r > 4,
                "not the maximizing stationary point")
        require(sp.simplify(4*alpha/(3*(r+3))-(10-4*root)/39) == 0,
                "incorrect material normalization")

    # F=B/sqrt(L), W_ii=Z_i/L, h=d L (1-alpha t).
    L = prod(1+x*x for x in u)
    Z = [x*x*prod(1+y*y for j, y in enumerate(u) if i != j) for i, x in enumerate(u)]
    h = d*L - da*sum(Z)
    B = [[1 if i == j else -u[i]*u[j] for j in range(3)] for i in range(3)]

    def entry(i, j):
        value = -d*d*L*sum(B[i][k]*B[k][j] for k in range(3))
        return value + h*h + dr*h*Z[i] if i == j else value

    a, b, c = (entry(i, i) for i in range(3))
    p, q, f = entry(0, 1), entry(0, 2), entry(1, 2)
    minors = (a, a*b-p*p, a*b*c+2*p*q*f-a*f*f-b*q*q-c*p*p)
    counts = tuple(check_coefficients(m*L**n, D) for m, n in zip(minors, powers))
    require(counts == expected, f"coefficient count mismatch {counts}")
    print(f"PASS r={r}, alpha={alpha}, positive coefficients {counts}, corner equality")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--overclaim", action="store_true",
                        help="negative control, raise the optimal coefficient by 1/64")
    args = parser.parse_args()
    try:
        check_arm_phases()
        certify(2)
        certify(3, args.overclaim)
    except ValueError as exc:
        raise SystemExit(f"FAIL {exc}") from exc

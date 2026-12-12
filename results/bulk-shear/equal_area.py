#!/usr/bin/env python3
"""Equal-area nine-bar cell. Exact sign enclosure, then a numerical Gamma check.

Uses standard-library rational arithmetic for the IVT certificate. The NumPy
calculation at the box midpoint is a separate approximation. Kelvin order is
xx, yy, zz, sqrt(2) yz, sqrt(2) xz, sqrt(2) xy. All moduli divide by E rho.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, sqrt
import sys

import numpy as np


class Rejected(Exception):
    pass


def require(ok, reason):
    if not ok:
        raise Rejected(reason)


def root_bounds(x):
    """Enclose sqrt(x) in an interval of width 10^(-26)."""
    scale = 10**26
    n = isqrt(x.numerator * scale**2 // x.denominator)
    lo, hi = Q(n, scale), Q(n + 1, scale)
    require(0 < lo and lo**2 <= x < hi**2, "invalid radical enclosure")
    return lo, hi


def enclose():
    """Check the signs needed for the unique continuous branch d(t).

    F=Mz-My increases in d (d/L increases) and decreases in t.
    F(t_lo,d_lo)<0<F(t_hi,d_hi) traps the zero in [d_lo,d_hi]
    for every t in the box. Since t>b, G=Mx-Mz decreases in d.
    Thus G(t_lo,d_lo)<0<G(t_hi,d_hi) forces a sign change on
    that continuous branch. These statements concern exact real roots.
    """
    endpoints = (("0.63100954185687926", "0.14519014452805000"),
                 ("0.63100954185687928", "0.14519014452805002"))
    (tl, dl), (th, dh) = [(Q(t), Q(d)) for t, d in endpoints]
    require(0 < dl < dh < 1 and (1 + dh)/2 < tl < th < 1,
            "invalid shape box")
    for upper, (t_text, d_text) in enumerate(endpoints):
        t, d = Q(t_text), Q(d_text)
        b = (1 + d)/2
        Llo, Lhi = root_bounds(t*t + (1 + d*d)/2)
        elo, ehi = root_bounds(1 + t*t)
        # In G, the first numerator is positive, the second negative.
        require(b*b < t*t < b, "unexpected sign in G")
        Flo = d*(1 + 4/Lhi + 2/ehi) - 1
        Fhi = d*(1 + 4/Llo + 2/elo) - 1
        Glo = 4*(t*t - b*b)/Lhi + 2*(t*t - b)/elo
        Ghi = 4*(t*t - b*b)/Llo + 2*(t*t - b)/ehi
        require(Flo <= Fhi and Glo <= Ghi, "reversed bounds")
        ok = min(Flo, Glo) > 0 if upper else max(Fhi, Ghi) < 0
        require(ok, "IVT signs not established")
        sign = "> 0" if upper else "< 0"
        print(f"Exact corner t={t_text} d={d_text}  F,G {sign}")
    return float((tl+th)/2), float((dl+dh)/2)


def numerical(t, d, shifted):
    """Rebuild from Cartesian endpoints and project extensions by least squares."""
    a, b = (1-d)/2, (1+d)/2
    x, p = t/2, -t*d/2
    pin = p + (0.01 if shifted else 0.0)
    points = np.array([[-x, a, 0], [-x, -a, 0], [x, 0, b], [x, 0, -b],
                       [pin, 0, 0]])
    volume = abs(np.linalg.det(points[1:4] - points[0]))
    pairs = [ij for ij in combinations(range(4), 2) if ij != (2, 3)]
    pairs.extend((4, j) for j in range(4))
    r = np.array([points[j] - points[i] for i, j in pairs])
    length = np.linalg.norm(r, axis=1)
    require(volume > 0 and np.all(length > 0), "degenerate geometry")
    directions = r / length[:, None]
    # Four tetrahedron vertices inhabit the same lattice orbit. The pin is
    # the second orbit. Each row gives a change of length before weighting.
    R = np.zeros((len(pairs), 6))
    for m, (i, j) in enumerate(pairs):
        if i == 4:
            R[m, :3], R[m, 3:] = directions[m], -directions[m]
    u, v, w = directions.T
    F = length[:, None] * np.column_stack((u*u, v*v, w*w, sqrt(2)*v*w,
                                            sqrt(2)*u*w, sqrt(2)*u*v))
    # EA=1 for all nine bars. Reduce by sqrt(k), with k=1/length.
    root_k = 1 / np.sqrt(length[:, None])
    B, H = root_k * R, root_k * F
    shift, _, rank, _ = np.linalg.lstsq(B, -H, rcond=1e-12)
    residual = H + B @ shift
    C = residual.T @ residual / length.sum()
    trace = np.array([1., 1., 1., 0., 0., 0.])
    bulk = trace @ C @ trace / 9
    dev = np.eye(6)[:, 1:]
    dev[:3, 0] = np.array([1., -1., 0.])/sqrt(2)
    dev[:3, 1] = np.array([1., 1., -2.])/sqrt(6)
    eig = np.linalg.eigvalsh(dev.T @ C @ dev)
    require(rank == 3, "extra Gamma mechanism")
    require(np.linalg.norm(R.T @ np.ones(len(length))) < 1e-12,
            "dilatation is not balanced")
    require(np.linalg.norm(C @ trace - trace/3) < 1e-12,
            "incorrect bulk or bulk-shear coupling")
    require(np.linalg.norm(B.T @ residual) < 1e-12, "stationarity failed")
    require(eig[0] > 0, "nonpositive deviatoric stiffness")
    print(f"Midpoint (float64) V={volume:.12g} sum(L)={length.sum():.12g}")
    print(f"Gamma rank={rank} nullity={6-rank} K/(E rho)={bulk:.12g}")
    print("Deviatoric Kelvin eigenvalues", " ".join(f"{e:.12g}" for e in eig))
    print("C/(E rho), Kelvin")
    for row in C:
        print(" ".join("0" if abs(v) < 1e-15 else f"{v:.12g}" for v in row))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shift-pin", action="store_true",
                        help="move the pin by +0.01 along x (expected exit 1)")
    args = parser.parse_args()
    try:
        numerical(*enclose(), args.shift_pin)
    except Rejected as exc:
        sys.exit(f"REJECT: {exc}")

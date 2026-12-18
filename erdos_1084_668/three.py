"""Rational comparisons for the cap, lens and face estimates in dimension three."""

import json
from fractions import Fraction as Q
from math import factorial


def cos(x, n):
    return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(n+1))


def certificate():
    checks = 0

    def require(condition, step):
        nonlocal checks
        if not condition:
            raise AssertionError(step)
        checks += 1

    lo, hi = Q(314159, 100000), Q(355, 113)
    q, h = Q(147, 250), Q(817, 1000)
    require(1/q > Q(158731, 100000) and 2*q*q < 1, "radius")
    require(0 < q < h < 1 and (3*h)**2 > 6, "no triple")
    require(3*q*q < 4*h*h-1, "triangle coverage")
    require(cos(Q(31, 50), 10) < h, "short arcs")
    require(cos(Q(3, 4), 11) > q/h, "face clearance")
    require(cos(Q(2, 5), 11) > Q(9, 10), "exposed area")
    require(2*lo*(1-cos(Q(23, 20), 10)) > Q(5, 2), "face area")
    require(Q(1733, 1000)**2 > 3 and 6*lo*(1-Q(1733, 2000)) > Q(5, 2),
            "triangle sectors")
    require(Q(5, 2)*(4*lo-Q(5, 2)) > (8*Q(31, 50))**2, "perimeter")

    # Angles at the corner and at a centre of the maximal lens.
    g, j = Q(209868, 100000), Q(61285, 100000)
    require(cos(g, 11) > (Q(1, 2)-h*h)/(1-h*h), "corner angle")
    require(cos(j, 11) > 0 and cos(j, 11)**2*3*(1-h*h) > h*h, "centre angle")
    lens = Q(661, 100000)
    require(hi - g - 2*h*j < 2*lo*lens, "lens")
    lower, upper, sine = Q(94681, 100000), Q(94682, 100000), Q(32175, 100000)
    require(q*h < lower and (lower-q*h)**2 < (1-q*q)*(1-h*h) < (upper-q*h)**2, "cosine")
    require(0 < sine and sine**2 < 1-upper**2, "sine")
    exposure = Q(119, 2000)
    rows = []
    for k in range(5, 12):
        a = k*(1-h)/2 - (3*k-(6 if k == 5 else 8))*lens
        limit = (12-k)*(Q(63, 1000) if k == 5 else exposure)
        require(0 < a < 1 and 1-2*a > -lower, ("expansion", k))
        residual = 1 + (1-2*a)*(upper if 2*a <= 1 else lower) - 2*limit
        require(0 < residual and residual**2 < 4*a*(1-a)*sine**2, ("exposure", k))
        rows.append({"degree": k, "union_lower": str(a), "exposure_limit": str(limit)})
    require(Q(7547, 10000)**2*Q(603, 500)**3 < 1, "volume to area")
    require(Q(603, 500)*q**2 > 7*exposure, "surface coefficient")
    require(Q(7, 3)**3 < 13, "degree five deletion")
    require(Q(5, 2)**3 > 13 and (q + (1-q)*Q(2, 5))**2 > 7*Q(63, 1000),
            "small packings")
    for n in range(1, 6):
        require((6*n - n*(n-1)//2)**3 > Q(7, 2)**3*n*n, "base")
    return {"checks": checks, "coefficient": "7/2", "radius": str(1/q),
            "lens_limit": str(lens), "exposure_per_deficit": str(exposure), "rows": rows}


if __name__ == "__main__":
    print(json.dumps(certificate(), sort_keys=True))

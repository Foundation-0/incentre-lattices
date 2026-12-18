"""Exact area comparisons for the contact bounds in dimensions 4, 8 and 24."""

import json
from fractions import Fraction as Q
from math import comb, factorial

PI_LO, PI_HI = Q(314159, 100000), Q(355, 113)


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def sine(x, n):
    require(0 < x < 5 and n >= 10, "alternating tail")
    return sum((-1)**i * x**(2*i+1) / factorial(2*i+1) for i in range(n+1))


def cap_lower(x):
    return (x - sine(2*x, 12)/2) / PI_HI


def cap_upper(x):
    return (x - sine(2*x, 13)/2) / PI_LO


def four():
    t = Q(297, 500)
    root = Q(1732051, 1000000)
    require(root**2 > 3 and PI_HI/6 < t < PI_LO/3, "angular range")
    require(1 - 2*sine(t, 12)**2 > Q(1, 4), "projected code")
    small = Q(1, 6) - root / (4*PI_LO)
    cut = (cap_upper(t) - small - (sine(t, 13)**2 - Q(1, 4))/(root*PI_HI))/2
    require(0 < small and 0 < cut, "cell area signs")
    ratio = Q(29, 50)
    # A lower bound in radians on the radius of an equal-area cap.
    radii = (1463, 1510, 1565, 1621, 1678, 1734, 1792, 1852, 1914, 1978)
    rows = []
    for k, num in enumerate(radii, 12):
        x = Q(num, 1000)
        area = k * (cap_lower(t) - min(12, k-1)*cut)
        require(cap_upper(x) < area < 1, ("union", k))
        require(24*(1-cap_lower(x + PI_LO/3 - t)) < (24-k)*ratio, ("exposure", k))
        rows.append([k, num])
    for k in (22, 23):
        require(23-k < ratio*(24-k), "unique completion")
    c = Q(16, 5)
    require((c*ratio)**4 < 12, "Blichfeldt density")
    require((3*c/4)**4 < 34, "degree eleven deletion")
    require(Q(3, 2)*(1+Q(2, 5))**3 > c and Q(5, 2)**4 > 34, "small orders")
    return {"radius_milliradians": rows, "ratio": str(ratio), "coefficient": str(c)}


def expand(d, roots):
    # Multiply by t - a directly in the normalised Gegenbauer basis.
    row = [Q(1)]
    for a in roots:
        out = [Q(0)] * (len(row)+1)
        for k, u in enumerate(row):
            out[k] -= a*u
            out[k+1] += u*(k+d-2)/(2*k+d-2)
            if k:
                out[k-1] += u*k/(2*k+d-2)
        row = out
    require(row[0] > 0, "positive mean")
    return [x/row[0] for x in row]


def harmonic(d):
    if d == 8:
        tau, j, s, C = 240, Q(7, 100), Q(59, 100), Q(1153, 1000)
        A, B = [-2, 0], [-700, -304, 151]
        constants = (71667, 86016)
    else:
        require(d == 24, "dimension")
        tau, j, s, C = 196560, Q(3, 1000), Q(11, 20), Q(1295, 1000)
        A, B = [-2, -1, 0, 1], [-592, -371, -144, 88, 319]
        constants = (200841, 323570)
    require(0 < j < Q(1, 2) < s and 2*s*s <= 1 and C >= 1, "signs")
    f = expand(d, [-1, Q(1, 2), 1-1/j] + [Q(a, 4) for a in A]*2)
    q = expand(d, [s] + [Q(b, 1000) for b in B]*2)
    require(sum(f) == tau and min(f) > 0 and len(f) == len(q), "kissing")
    for k in range(1, len(f)):
        h = comb(k+d-1, k) - (comb(k+d-3, k-2) if k >= 2 else 0)
        require(q[k]**2 <= C*h*f[k], ("variance", d, k))
    delta = PI_HI**(d//2) / (384 if d == 8 else factorial(12))
    volume = [Q(2, (d+2)*2**(d//2)), 1/(2**d * delta)]
    factor = tau*(2*s)**(d-1)/(2*C)
    for numerator, v in zip(constants, volume, strict=True):
        require(Q(numerator, 10000)**d < factor**d * v**(d-1), "surface term")
    return {"f": list(map(str, f)), "q": list(map(str, q)),
            "s": str(s), "C": str(C), "tau": tau,
            "finite": str(Q(constants[0], 10000)), "limit_lower": str(Q(constants[1], 10000))}


if __name__ == "__main__":
    print(json.dumps({4: four(), 8: harmonic(8), 24: harmonic(24)}, sort_keys=True))

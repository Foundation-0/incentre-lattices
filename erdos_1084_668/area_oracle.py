"""Check the cap bounds from the two JSON records by direct enclosures."""

from fractions import Fraction
from math import isqrt


def _radical(x):
    """Enclose a nonnegative square root on a fixed rational grid."""
    scale = 10**15
    z = isqrt(x.numerator * scale**2 // x.denominator)
    return Fraction(z, scale), Fraction(z + 1, scale)


def _pi():
    # Machin's formula with the alternating arctangent remainder.
    def arc(n):
        return sum(Fraction((-1)**k, (2*k + 1) * n**(2*k + 1))
                   for k in range(13))

    high = 16 * arc(5) - 4 * arc(239)
    return high - Fraction(16, 27 * 5**27), high + Fraction(4, 27 * 239**27)


def _cos(x):
    """Cosine with a Taylor remainder through degree 39."""
    term = total = Fraction(1)
    for j in range(2, 41, 2):
        term *= -x*x / (j*(j - 1))
        if j != 40:
            total += term
    return total - term, total + term


def _cap(x, lo, hi):
    # The projected disk gives (x - cos(pi/2 - 2x)/2) / pi.
    # Varying pi in the cosine changes it by at most (hi-lo)/2.
    a, b = _cos(lo/2 - 2*x)
    return (2*x - b - (hi-lo)/2)/(2*hi), (2*x - a + (hi-lo)/2)/(2*lo)


def areas(three, four):
    checks = 0

    def check(condition, tag):
        nonlocal checks
        if not condition:
            raise AssertionError(tag)
        checks += 1

    lo, hi = _pi()
    check(Fraction(314159, 100000) < lo < hi < Fraction(355, 113), "pi interval")
    p = Fraction(3141592653589793, 10**15)
    check(p < lo and hi < p + Fraction(1, 10**15), "pi grid")
    lo, hi = p, p + Fraction(1, 10**15)

    # Slice the spherical lens at separation pi/3 by the coordinate x
    # along the difference of the cap centres. Its fraction is
    # integral acos((2h+x)/sqrt(3-3x^2)) dx / pi from 0 to the first
    # positive x giving argument 1. The argument is convex, and acos is
    # decreasing and concave there, so midpoint sums are upper bounds.
    h = Fraction(817, 1000)
    lens = Fraction(three["lens_limit"])
    left, right = _radical(3*(1-h*h))
    low_end, high_end = (left-h)/2, (right-h)/2
    check(0 < low_end <= high_end < 1, "lens width")
    sample_sum = 0
    slices = 128
    for i in range(slices):
        x = low_end * (2*i+1) / (2*slices)
        w = (2*h+x)/_radical(3*(1-x*x))[1]
        u = (1-w)/2
        check(0 < u < Fraction(3, 100), ("slice range", i))
        # acos(w) = 2 asin(sqrt(u)). Bound the central binomial factor
        # binom(2n,n)/4^n by one from n=3 onwards.
        term = 2*_radical(u)[1]*(1 + u/6 + 3*u*u/40 + u**3/(7*(1-u)))
        sample_sum += Fraction(1 + term*10**14//1, 10**14)
    check(lens == Fraction(661, 100000) and high_end*sample_sum < slices*lo*lens,
          "lens by quadrature")

    # The cap with area fraction 1/20 has cosine 9/10. Grow it by
    # acos(q/h) and bound its new area without estimating either angle.
    radius = Fraction(three["radius"])
    check(radius == Fraction(250, 147) and radius**2 > 2, "volume radius")
    q = 1/radius
    check(q * 158731 < 100000 and 0 < q < h < 1, "twelve neighbours")
    check(3*h > _radical(6)[1], "no triple intersection")
    check(_radical((4*h*h - 1)/3)[0] > q, "triangular cover")
    check(1/h < _radical(3)[0], "opposite edge clearance")
    z = Fraction(9, 10)
    enlarged = z*q/h - _radical((1-z*z)*(1-q*q/(h*h)))[0]
    check(2*lo*(1-enlarged) > Fraction(5, 2), "large face")
    check(6*lo*(1-_radical(3)[1]/2) > Fraction(5, 2), "six triangles")
    s_max = Fraction(31, 50)
    check(_cos(s_max)[1] < h, "cap radius")
    check((8*s_max)**2 < 10*lo - Fraction(25, 4), "quadrilateral perimeter")

    # Use dot products of planar unit vectors for the expansion by t.
    cosine = h*q + _radical(1-h*h)[0]*_radical(1-q*q)[0]
    upper = h*q + _radical(1-h*h)[1]*_radical(1-q*q)[1]
    lower_sin = h*_radical(1-q*q)[0] - q*_radical(1-h*h)[1]
    check(Fraction(94681, 100000) < cosine < upper < Fraction(94682, 100000),
          "expansion cosine")
    check(lower_sin > Fraction(32175, 100000), "expansion sine")
    rate = Fraction(three["exposure_per_deficit"])
    small_rate = Fraction(63, 1000)
    check(rate == Fraction(119, 2000) and len(three["rows"]) == 7, "coverage rate")
    for degree, row in enumerate(three["rows"], 5):
        z = 1 - 2*Fraction(row["union_lower"])
        bound = Fraction(row["exposure_limit"])
        triangles = 2*degree - 4
        pairs = (3*triangles)//2 - (2 if degree > 5 else 0)
        check(row["degree"] == degree and z == 1 - degree*(1-h) + 2*pairs*lens,
              ("union latitude", degree))
        check(bound == (12-degree)*(small_rate if degree == 5 else rate)
              and bound > Fraction(1, 20) and z > -cosine, ("angle range", degree))
        exposed = 1 + max(z*cosine, z*upper) - _radical(1-z*z)[0]*lower_sin
        check(exposed < 2*bound, ("surface fraction", degree))

    c = Fraction(three["coefficient"])
    check(c == Fraction(7, 2) and (2*rate*c*radius**2)**3 * 7547**2 < 10000**2,
          "three dimensional coefficient")
    for n in range(1, 6):
        check((13 - n)**3*n > (2*c)**3, ("complete graph", n))
    for n, restored in ((6, 4), (14, 5)):
        check((2*c)**3 < (3*(6-restored))**3*(n-1), ("peeling", n))
    check(Fraction(12, 5)**3 > 13 and
          (1 + (radius-1)*Fraction(5, 12))**2 > 2*c*small_rate*radius**2,
          "small packings in dimension three")

    # Dimension four. Project to the span of two centres. The intersection
    # occupies fraction (t - pi/6 - sin(t)cos(t) + cos(t)^2/sqrt(3))/pi
    # of a uniform disk when the centres have separation pi/3.
    t = Fraction(594, 1000)
    check(hi/6 < t < lo/3 and _cos(2*t)[0] > Fraction(1, 4), "projected separation")
    small, large = _cap(t, lo, hi)
    overlap = large - Fraction(1, 6) + _cos(t)[1]**2 / (lo * _radical(3)[0])
    check(0 < overlap < small < large < 1, "planar lens")
    ratio = Fraction(four["ratio"])
    angles = four["radius_milliradians"]
    check(ratio == Fraction(29, 50) and len(angles) == 10, "four dimensional rate")
    for degree, (claimed, numerator) in enumerate(angles, 12):
        x = Fraction(numerator, 1000)
        check(claimed == degree and 0 < x < 2*lo/3 + t, ("angle", degree))
        pairs = min(degree*(degree-1)//2, 6*degree)
        check(_cap(x, lo, hi)[1] + pairs*overlap < degree*small, ("lens sum", degree))
        # Complementary cap, using the upper bound on pi to widen it.
        outside = _cap(2*hi/3 + t - x, lo, hi)[1]
        check(outside < (1 - Fraction(degree, 24))*ratio, ("cap remainder", degree))
    check(1 < 2*ratio, "loss of one direction at degree 22 or 23")
    c = Fraction(four["coefficient"])
    check(c == Fraction(16, 5) and (2*c*ratio)**4 < 3 * 4**3,
          "four dimensional coefficient")
    check((3*c)**4 < 4**4 * 34, "peeling in dimension four")
    fourth_root = _radical(_radical(34)[1])[1]
    check(3 * (1 + 1/fourth_root)**3 > 2*c, "small packings")
    return checks

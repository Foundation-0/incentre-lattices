"""Project the two test polynomials by integrating monomials on the sphere."""

from fractions import Fraction
from math import comb, factorial, prod


def _projection(d, roots):
    # Build the monomial coefficients of the monic polynomial.
    monomials = [Fraction(1)]
    for root in roots:
        shifted = [Fraction(0), *monomials]
        for i, value in enumerate(monomials):
            shifted[i] -= root * value
        monomials = shifted

    length = len(monomials)
    moments = [Fraction(0)] * (2 * length - 1)
    for j in range(0, len(moments), 2):
        moments[j] = Fraction(prod(range(1, j, 2)), prod(range(d, d + j, 2)))

    def integrate(left, right):
        return sum(a * b * moments[i + j]
                   for i, a in enumerate(left) for j, b in enumerate(right))

    # Gram-Schmidt against the distribution of a single coordinate.
    basis = []
    coefficients = []
    for degree in range(length):
        vector = [Fraction(0)] * degree + [Fraction(1)]
        for earlier in basis:
            scale = integrate(vector, earlier) / integrate(earlier, earlier)
            for i, value in enumerate(earlier):
                vector[i] -= scale * value
        at_one = sum(vector)
        vector = [v / at_one for v in vector]
        basis.append(vector)
        coefficients.append(integrate(vector, monomials) / integrate(vector, vector))
    if coefficients[0] <= 0:
        raise AssertionError("Nonpositive spherical mean")
    return [c / coefficients[0] for c in coefficients]


def polynomials(d):
    """Compute normalised coefficients and check the four bounds independently."""
    if d == 8:
        tau = 240
        scale = Fraction(1153, 1000)
        first = [Fraction(-93, 7), -1, Fraction(1, 2)] + [Fraction(-1, 2), 0] * 2
        second = [Fraction(59, 100)] + [
            Fraction(-7, 10), Fraction(-38, 125), Fraction(151, 1000)
        ] * 2
        radius = Fraction(50, 59)
        cell_volume = Fraction(1, 16)
        finite, limiting = 71667, 86016
    elif d == 24:
        tau = 196560
        scale = Fraction(259, 200)
        first = [Fraction(-997, 3), -1, Fraction(1, 2)] + [
            Fraction(-1, 2), Fraction(-1, 4), 0, Fraction(1, 4)
        ] * 2
        second = [Fraction(11, 20)] + [
            Fraction(-74, 125), Fraction(-371, 1000), Fraction(-18, 125),
            Fraction(11, 125), Fraction(319, 1000)
        ] * 2
        radius = Fraction(10, 11)
        cell_volume = Fraction(1, 2 ** 24)
        finite, limiting = 200841, 323570
    else:
        raise ValueError("Expected dimension 8 or 24")

    f = _projection(d, first)
    q = _projection(d, second)
    if sum(f) != tau or min(f) <= 0 or 2 * radius * second[0] != 1:
        raise AssertionError("Invalid contact polynomial or radius")
    for k, (a, b) in enumerate(zip(f, q, strict=True)):
        dimension = Fraction(2 * k + d - 2, d - 2) * comb(k + d - 3, k)
        if b * b > scale * dimension * a:
            raise AssertionError("Variance estimate fails")

    ball_upper = Fraction(355, 113) ** (d // 2) / factorial(d // 2)
    volume_ratios = (Fraction(1, (d // 2 + 1) * 2 ** (d // 2)),
                     cell_volume / ball_upper)
    for value, ratio in zip((finite, limiting), volume_ratios, strict=True):
        area = Fraction(value, 10000) * 2 * scale * radius ** (d - 1) / tau
        if area ** d >= ratio ** (d - 1):
            raise AssertionError("Defect coefficient exceeds the certified bound")
    return f, q

"""Exact numerical inequalities for the explicit comparison in weighted.md."""

from fractions import Fraction
from math import factorial, isqrt


def check_cutoff(exponent=22):
    """Check the bounds at the largest permitted reciprocal square root.

    Analytic inequalities, circular counts and their monotonicity are in
    the argument. This checks the rational arithmetic in those steps only.
    """
    if type(exponent) is not int or not 1 <= exponent <= 64:
        raise AssertionError("unsupported starting exponent")
    u = isqrt(1 << exponent)
    x = Fraction(1, u)
    p = Fraction(17, 32)
    mean = p / (1 - p)
    k = 36
    lower = Fraction(19, 10)
    tail = Fraction(7, 5)
    small = Fraction(1, 4) + 2*x
    edge = Fraction(11, 16)
    span = (edge - 3*x)**2 - (Fraction(1, 2) + x)**2
    checks = {
        "averaged deficit": 12 + 20*mean <= k - 1,
        "averaged exceptions": 14 + 22*mean <= 39,
        "unbalanced index": p - Fraction(1, 2) - 2*x*x >= Fraction(1, 33),
        "unbalanced mass": u**4 > 6*33**6,
        "deficit cost": (k+6)*x < Fraction(1, 48),
        "fractional drop": lower*(Fraction(1, 2) + x*x + 2*x) < 1,
        "short row": 2*small*(small+x) < Fraction(1, 4),
        "middle row": 2*(1+x) < Fraction(21, 10)*(1-8*x),
        "middle exponential": Fraction(11, 4)**2 * Fraction(10, 9) < 9,
        "two ends": 2*edge*(edge+x) < 1-8*x,
        "tail slope": 2*lower*tail > 5*(1+x)**2,
        "tail height": lower*tail**2 > Fraction(7, 2)*(1+x)**2,
        "tail exponential": sum(Fraction(7, 2)**j / factorial(j) for j in range(8)) > 32,
        "tail index": Fraction(3, 2)-Fraction(1, 16)-2*x > tail,
        "middle count": 2*(Fraction(1, 8)-2*x)/9 > (k+6)*x,
        "discarded centres": Fraction(3, 16) + 42*x < Fraction(1, 4),
        "drop across interval": lower*span > Fraction(2, 5)*(1+x)**2,
        "large anchor": Fraction(1, 30) - Fraction(1, 80) > (k+5)*x,
        "small anchor": Fraction(1, 16) - Fraction(1, 80) > (k+1)*x,
    }
    for name, valid in checks.items():
        if not valid:
            raise AssertionError(name)
    return {"initial_capacity": 1 << exponent, "rational_checks": len(checks)}


if __name__ == "__main__":
    print(check_cutoff())

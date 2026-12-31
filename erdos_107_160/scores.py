"""Finite tests of the inequalities used for the dyadic block scores."""

from fractions import Fraction


def score(block, scale):
    n = len(block)
    period = 8*(n+1)*scale
    energies = []
    for j in range(n+1):
        digits = [(x-8*j*scale) % period for x in block]
        if all(2*scale < y < period-2*scale for y in digits):
            energies.append((sum(y*y for y in digits), j))
    energy, cut = min(energies)
    return cut, 144*n*n*energy//(scale*scale)


def cell(x, scale, n):
    # Consecutive boundaries are 4L apart, starting at 2L.
    index, off = divmod(x-2*scale, 4*scale)
    return (index % (2*n+2), off.bit_length(), (4*scale-off).bit_length())


def exercise():
    tests = common = changed = 0
    for scale in (4, 8, 16, 32):
        n = 2
        period = 8*(n+1)*scale
        for x in range(period):
            for d in range(1, scale//3+1):
                labels = [cell(x+j*d, scale, n) for j in range(4)]
                if labels[0] == labels[3] or labels[1] == labels[2]:
                    if len({(i, left == 0) for i, left, _ in labels}) != 1:
                        raise AssertionError("extrapolation")
                tests += 1
        # Swapping the coordinates within each pair gives equal scores.
        for x in range(period):
            for d in range(1, scale//3+1):
                outer = (x, x+3*d)
                inner = (x+d, x+2*d)
                j, b = score(outer, scale)
                k, a = score(inner, scale)
                gain = Fraction(144*n*n*4*d*d, scale*scale)
                if b-a < gain.numerator//gain.denominator:
                    raise AssertionError("energy order")
                common += j == k
                changed += j != k
    if not common or not changed:
        raise AssertionError("both cut cases required")
    return dict(cell_tests=tests, common_minimiser=common, different_minimisers=changed)

"""Independent exact checks for the silver shell and the cyclic link."""

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from math import comb


BASE = (0, 1, 3, 8, 14)
R, C, PHI = (-1, 1), (2, -1), (1, 1)
DUAL = {
    20: ((1, 4, 2), (1, 13, 1), (1, 19, 11), (2, 6, 3), (2, 8, 3),
         (2, 10, 2), (3, 7, 6), (3, 16, 4), (3, 19, 4), (4, 9, 1),
         (4, 10, 3), (4, 11, 3), (4, 12, 4), (4, 13, 2), (4, 15, 4),
         (4, 18, 2)),
    1000: ((1, 4, 159), (1, 13, 51), (1, 19, 541), (2, 4, 59),
           (2, 6, 110), (2, 8, 136), (2, 10, 53), (3, 7, 252),
           (3, 13, 15), (3, 16, 193), (3, 19, 200), (4, 9, 50),
           (4, 10, 109), (4, 11, 146), (4, 12, 154), (4, 13, 95),
           (4, 15, 190), (4, 18, 70), (5, 14, 25)),
}


class CheckError(ValueError):
    def __init__(self, code):
        super().__init__(code)
        self.code = code


def require(ok, code):
    if not ok:
        raise CheckError(code)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[0], x[1] - y[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c + 2*b*d, a*d + b*c


def sq(x):
    return mul(x, x)


def nonneg(x):
    a, b = x
    if a >= 0:
        return b >= 0 or a*a >= 2*b*b
    return b >= 0 and a*a <= 2*b*b


def dist(x, y):
    require(len(x) == len(y), "DIMENSION")
    return sum((a-b)**2 for a, b in zip(x, y))


def scaled_dist(k, x, y):
    require(len(x) == len(y), "DIMENSION")
    total = (0, 0)
    for a, b in zip(x, y):
        total = add(total, sq(sub(mul(k, (a, 0)), mul(k, (b, 0)))))
    return total


def shell(alpha=R, radius=C, claimed=(18, -12), binary=(8, 10, 12),
          signed=(8, 16, 24)):
    require(mul(R, PHI) == (1, 0) and add(R, C) == (1, 0)
            and mul((0, 1), R) == C and sq(C) == mul((2, 0), sq(R)), "IDENTITY")
    x, zero = (1,) * 6 + (0,) * 18, (0,) * 24
    require(scaled_dist(alpha, x, zero) == claimed, "SHELL")
    binary_seen, sign_seen, cross_seen = set(), set(), set()
    for d in range(3):
        y = tuple(int(i < d or 6 <= i < 12-d) for i in range(24))
        binary_seen.add(dist(x, y))
        # Only the relative signs on the shared coordinates affect distance.
        for signs in product((-1, 1), repeat=d):
            z = signs + y[d:]
            q = dist(x, z)
            cross_seen.add(q)
            require(q == 12-2*d + 4*signs.count(-1), "CROSS_SUPPORT")
            actual = scaled_dist(alpha, x, z)
            require(actual == mul(sq(alpha), (q, 0)), "SCALE")
            require(nonneg(sub(actual, mul((4, 0), sq(radius)))), "CLEARANCE")
    for signs in product((-1, 1), repeat=6):
        flips = signs.count(-1)
        if flips in (2, 4, 6):
            z = signs + (0,) * 18
            q = dist(x, z)
            require(q == 4*flips and scaled_dist(alpha, x, z) == mul(sq(alpha), (q, 0)),
                    "SIGNED_SCALE")
            sign_seen.add(q)
    require(sorted(binary_seen) == list(binary), "BINARY_SPECTRUM")
    require(sorted(sign_seen) == list(signed), "SIGNED_SPECTRUM")
    clearance = mul((4, 0), sq(radius))
    require(clearance == mul((8, 0), sq(alpha)), "CONTACT")
    return dict(binary=sorted(binary_seen), signed_same=sorted(sign_seen),
                signed_cross=sorted(cross_seen), shell=claimed,
                separation=clearance, packing_radius_squared=sq(radius))


def affine(x, a, b):
    return tuple(sorted((a*i+b) % 23 for i in x))


def mask(x):
    return sum(1 << i for i in x)


def differences(x):
    return {(i-j) % 23 for i in x for j in x if i != j}


def affine_classification():
    sidon = {x for x in combinations(range(23), 5) if len(differences(x)) == 20}
    orbit = {affine(BASE, a, b) for a in range(1, 23) for b in range(23)}
    require(sidon == orbit, "AFFINE_CLASS")
    return dict(examined=comb(23, 5), bases=len(sidon), translation_orbits=len(sidon)//23,
                affine_classes=1)


def link(base=BASE, expected_leave=(4, 19)):
    blocks = [mask(affine(base, 1, b)) for b in range(23)]
    require(all(b.bit_count() == 5 for b in blocks), "LINK_WEIGHT")
    require(all((x & y).bit_count() <= 1 for x, y in combinations(blocks, 2)), "LINK_PAIR")
    require(all(sum((b >> i) & 1 for b in blocks) == 5 for i in range(23)), "DEGREE")
    leave = sorted(set(range(1, 23)) - differences(base))
    require(leave == list(expected_leave), "LEAVE")
    on, off = [b-1 for b in blocks if b & 1], [b for b in blocks if not b & 1]
    require((len(on), len(off)) == (5, 18) and all(x.bit_count() == 4 for x in on)
            and all(x & y == 0 for x, y in combinations(on, 2))
            and all((x & y).bit_count() <= 1 for x in on for y in off), "LOCAL_SPLIT")
    return blocks, dict(pairs=comb(23, 2), leave_differences=leave, degree=5,
                        local_spokes=len(on), off_point=len(off))


def ledger(rows):
    result = {}
    for b, c, w in rows:
        require(0 < b < c < 23 and type(w) is int and w > 0, "ROW_DOMAIN")
        for s in range(23):
            t = affine((0, b, c), 1, s)
            require(t not in result, "ORBIT_COLLISION")
            result[t] = w
    return result


def sixsets(blocks):
    good, total = [], 0
    for x in combinations(range(23), 6):
        total += 1
        m = mask(x)
        if all((m & b).bit_count() <= 2 for b in blocks):
            good.append(x)
    require(total == comb(23, 6) == 100947 and len(good) == 759, "ENUMERATION")
    return total, good


def dual_check(den, rows, survivors):
    weights = ledger(rows)
    amounts = [sum(weights.get(t, 0) for t in combinations(x, 3)) for x in survivors]
    minimum = min(amounts)
    require(minimum >= den, "DUAL_COVER")
    mass = sum(weights.values())
    require(mass == {20: 1265, 1000: 59984}[den], "DUAL_MASS")
    ratio = Fraction(mass, den)
    bound = ratio.numerator // ratio.denominator
    return dict(mass=mass, min_charge=minimum, tight=amounts.count(den), orbits=len(rows),
                extension=bound, total=23+bound, ratio=str(ratio))


def expect(code, f):
    try:
        f()
    except CheckError as exc:
        if exc.code == code:
            return code
        raise
    raise CheckError("UNDETECTED_" + code)


def controls(survivors):
    # Transfer positive mass between two existing orbits, preserving total mass.
    rows = list(DUAL[1000])
    rows[0] = (1, 4, 259)
    rows[2] = (1, 19, 441)
    return sorted((
        expect("DUAL_COVER", lambda: dual_check(1000, rows, survivors)),
        expect("LEAVE", lambda: link(affine(BASE, 2, 0))),
        expect("LINK_PAIR", lambda: link((0, 1, 3, 8, 13))),
        expect("SHELL", lambda: shell(claimed=(18, -11))),
        expect("CLEARANCE", lambda: shell(radius=(1, 0))),
        expect("BINARY_SPECTRUM", lambda: shell(binary=(8,))),
        expect("SIGNED_SPECTRUM", lambda: shell(signed=(8, 12, 16, 20, 24))),
    ))


def check():
    blocks, info = link()
    total, survivors = sixsets(blocks)
    return dict(scope="cyclic link only; non-cyclic extension bound 65 remains open here",
                affine=affine_classification(), link=info, sixsets=total,
                compatible=len(survivors), shell=shell(), controls=controls(survivors),
                dual={str(d): dual_check(d, rows, survivors) for d, rows in DUAL.items()})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", required=True)
    parser.parse_args()
    print(json.dumps(check(), sort_keys=True, separators=(",", ":")))

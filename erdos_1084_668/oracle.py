"""Independent arithmetic replay. Read only the proposed JSON, graph data and oracle files."""

import json
import runpy
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt, lcm, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = 100019
checks = 0


def check(value, reason):
    global checks
    if not value:
        raise AssertionError(reason)
    checks += 1


def multiply(i, j):
    # Bits select sqrt(3), sqrt(11), T. The last square has two terms.
    common = i & j
    k = i ^ j
    n = (3 if common & 1 else 1) * (11 if common & 2 else 1)
    if common & 4:
        return [(k, n*407)] + [(a, n*148*b) for a, b in multiply(k, 3)]
    return [(k, n)]


TABLE = {(i, j): multiply(i, j) for i in range(8) for j in range(8)}


def cartesian(row, scale):
    a, b, c, d, e, f, g, h = (int(q*scale) for q in row)
    return ({0: a, 3: b, 5: -g, 6: -h}, {1: c, 2: d, 4: e, 7: f})


def distance(x, y):
    result = [0]*8
    for a, b in zip(x, y):
        delta = [(i, a[i]-b[i]) for i in a if a[i] != b[i]]
        for i, m in delta:
            for j, n in delta:
                for k, factor in TABLE[i, j]:
                    result[k] += m*n*factor
    return tuple(result)


def rank(rows):
    pivots = {}
    for r in rows:
        for i in range(len(r)):
            v = r[i] % P
            if not v:
                continue
            if i not in pivots:
                pivots[i] = [w*pow(v, -1, P) % P for w in r]
                break
            r = [(a-v*b) % P for a, b in zip(r, pivots[i])]
    return len(pivots)


def plane(record):
    check(all(P % x for x in range(2, isqrt(P)+1)), "prime")
    radicals = [pow(x, (P+1)//4, P) for x in (3, 11)]
    rad = 407 + 148*prod(radicals)
    radicals.append(pow(rad, (P+1)//4, P))
    check(all((x*x-a) % P == 0 for x, a in zip(radicals, (3, 11, rad))), "specialisation")
    basis = [prod(r for j, r in enumerate(radicals) if i >> j & 1) for i in range(8)]
    words = (HERE / "graph6.txt").read_bytes().split()
    maximum = [0, 0, 1, 3, 5, 7, 9, 12, 14, 18, 20, 23, 27, 30, 33, 37, 41, 43, 46, 50, 54, 57]
    check(len(words) == len(record["solutions"]) == 56, "table size")
    scale = lcm(*(Q(q).denominator for cases in record["solutions"].values()
                  for case in cases for row in case for q in row))
    check(scale % P != 0, "good reduction")
    unit = (scale**2,) + (0,)*7
    profiles, spectra, flex = set(), {}, set()
    counts = Counter()
    edge_ranks = []
    for idx, word in enumerate(words):
        n = word[0]-63
        cases = record["solutions"][str(idx)]
        check(len(cases) > 0, "missing graph")
        ranks = set()
        for option, case in enumerate(cases):
            check(n == len(case), "order")
            xy = [cartesian(list(map(Q, row)), scale) for row in case]
            reduced = [[sum(basis[i]*t for i, t in v.items()) % P for v in p] for p in xy]
            rows = [[] for _ in xy]
            values, bars = [], []
            for i, j in combinations(range(n), 2):
                k = comb(j, 2) + i
                adjacent = ((word[1+k//6]-63) >> (5-k%6)) & 1
                z = distance(xy[i], xy[j])
                check(any(z) and (z == unit) == adjacent, ("pair", idx, i, j))
                rows[i].append(z)
                rows[j].append(z)
                values.append(z)
                if adjacent:
                    r = [0]*(2*n)
                    for b in (0, 1):
                        t = reduced[i][b] - reduced[j][b]
                        r[2*i+b], r[2*j+b] = t, -t
                    bars.append(r)
            check(len(bars) == maximum[n], ("extremal edge count", n))
            key = tuple(sorted(tuple(sorted(row)) for row in rows))
            check(key not in profiles, "repeated vertex profile")
            profiles.add(key)
            spectrum = n, tuple(sorted(values))
            if spectrum in spectra:
                check((idx, option) == (38, 1) and spectra[spectrum] == [38, 0], "collision")
            else:
                spectra[spectrum] = [idx, option]
            if idx == 38:
                sums = sorted((sum(x[0] for x in row), sum(x[3] for x in row))
                              for row in rows if row.count(unit) == 3)
                check(abs(sums[0][1])*3 == 4*scale**2 and sums[0][1] == -sums[1][1]
                      and [3*z[0] for z in sums] == [107*scale**2, 187*scale**2],
                      "degree-three sums")
            ranks.add(rank(bars))
        if idx == 6:
            # A global strain has three entries. A triangle already pins all of them.
            strain = []
            for i, j in combinations(range(3), 2):
                x, y = (a-b for a, b in zip(reduced[i], reduced[j]))
                check((x*x+y*y-scale**2) % P == 0, "affine triangle")
                strain.append([x*x, 2*x*y, y*y])
            check(rank(strain) == 3 and ranks == {8}, "affine and internal modes")
        check(len(ranks) == 1, "inconsistent ranks")
        r = ranks.pop()
        edge_ranks.append(r)
        if n >= 2 and r == 2*n-4:
            flex.add(idx)
            check(len(cases) == 2, "flex samples")
        else:
            check(r == max(0, 2*n-3), "rigidity rank")
        counts[n] += len(cases)
    for i in flex:
        counts[words[i][0]-63] = "continuum"
    check(sorted(flex) == record["flexible"], "flex rows")
    check({str(k): v for k, v in counts.items()} == record["counts"], "class counts")
    check(len(profiles) == 99 and list(spectra.values()) == record["distinct_spectra"]
          and len(spectra) == 98, "witness filter")
    return edge_ranks


def configurations(d):
    if d < 8:
        return [p for p in product(range(-1, 2), repeat=d) if sum(x*x for x in p) == 2]
    if d == 8:
        # Extended Hamming construction in a different orthogonal frame.
        sites = []
        for i in range(8):
            for s in (2, -2):
                sites.append(tuple(s*int(i == j) for j in range(8)))
        for a, b, c, e in combinations(range(8), 4):
            if a ^ b ^ c ^ e:
                continue
            for signs in product((-1, 1), repeat=4):
                row = [0]*8
                for i, s in zip((a, b, c, e), signs):
                    row[i] = s
                sites.append(tuple(row))
        return sites
    # A section of the Leech shell. The full row is checked by moments below.
    sites = []
    for j in range(1, 24):
        for x, y in product((-4, 4), repeat=2):
            sites.append((x,) + (0,)*(j-1) + (y,) + (0,)*(23-j))
    return sites


def volume_ratio_checks(d, volume2, record):
    # Clear the fractional exponent against the squared cell volume.
    low, high = [Q(1), Q(2)], [Q(1), Q(2)]
    for j in range(2, d+1):
        low.append(low[j-2]*Q(333, 53)/j)
        high.append(high[j-2]*Q(710, 113)/j)
    L, text = record
    u = Q(text)
    check(u**(2*d)*volume2 > high[d]**2, "cell to ball")
    check(high[d-1]*u*(L+2*u)**(d-1) < L**d*low[d], "line projections")


def lattice(data, bounds):
    for d, norm, tau, index in [(3, 2, 12, 2), (4, 2, 24, 2), (8, 4, 240, 16),
                                (24, 32, 196560, 2**36)]:
        ball = data["balls"][str(d)]
        check(ball["points"] == tau+1 and ball["squared_length"] == (8 if d == 8 else norm),
              "shell data")
        check(Q(ball["covolume_squared"]) == Q(index**2, norm**d), "Voronoi volume")
        volume_ratio_checks(d, Q(index**2, norm**d), data["shadow"][str(d)])
        points = configurations(d)
        hist = Counter()
        for i, j in combinations(range(len(points)+1), 2):
            a = points[i]
            b = points[j] if j < len(points) else (0,)*d
            length = sum((u-v)**2 for u, v in zip(a, b))
            check(length >= norm, ("separation", d, i, j))
            hist[length] += 1
        inner = dict(ball["inner"])
        if d < 24:
            check(len(points) == tau and hist[norm] == ball["contacts"], "all contacts")
            row = Counter(sum(x*y for x, y in zip(points[0], p)) for p in points)
            check({k*(2 if d == 8 else 1): v for k, v in row.items()} == inner, "shell row")
        else:
            check(tau == 4*comb(24, 2)+759*128+24*4096, "Leech types")
            check(set(inner) == {-32, -16, -8, 0, 8, 16, 32}, "Leech angles")
            for k in range(12):
                moment = 0 if k % 2 else Q(prod(range(1, k, 2)), prod(range(d, d+k, 2)))
                check(sum(n*x**k for x, n in inner.items()) == tau*moment*32**k, "moment")
            check(ball["contacts"] == tau*(2+inner[16])//2, "Leech contacts")
        c = Q(bounds[str(d)]["coefficient" if d < 8 else "finite"])
        n = tau+1
        check((n*tau//2 - ball["contacts"])**d > c**d*n**(d-1), "finite wall")
    for d, m, n, edges in data["cubes"]:
        check(n == m**d and edges == d*(m-1)*m**(d-1), "grid control")
    expected = runpy.run_path(str(HERE/"weyl_oracle.py"))["volumes"]()
    check({str(k): v for k, v in expected.items()} == data["weyl_and_volume"], "volumes")


def extensions(data):
    expected = {22: 45, 23: 13, 24: 9}
    check({int(k): v for k, v in data["counts"].items()} == expected, "extension counts")
    check(data["triples"] == {"no_root": 264, "occupied": 72, "first": 6, "second": 1}
          and data["sites"] == [6, 1, 8, 8, 6, 6, 6, 6, 7, 7], "angle counts")
    prev = None
    low_degree = Counter()
    for n, total in expected.items():
        seen = set()
        for case in data["solutions"][str(n)]:
            check(len(case) == n, "extension order")
            scale = lcm(*(Q(x).denominator for row in case for x in row))
            unit = (scale**2,) + (0,)*7
            points = [cartesian(list(map(Q, row)), scale) for row in case]
            spectrum, degrees = [], [0]*n
            for j in range(n):
                if j == n-1 and prev is not None:
                    check(tuple(sorted(spectrum)) in prev, "deletion")
                for i in range(j):
                    delta = distance(points[i], points[j])
                    check(any(delta), "extension collision")
                    if delta == unit:
                        degrees[i] += 1
                        degrees[j] += 1
                    spectrum.append((Q(delta[0], scale**2), Q(delta[3], scale**2)))
                    check(all(delta[k] == 0 for k in (1, 2, 4, 5, 6, 7)), "quadratic field")
            check(sum(degrees) == 2*(60+4*(n-22)) and degrees[-1] == (3 if n == 22 else 4),
                  "extension edges")
            if n == 22:
                low_degree[str(degrees.count(3))] += 1
            seen.add(tuple(sorted(spectrum)))
        check(len(seen) == total == len(data["solutions"][str(n)]), "extension spectra")
        prev = seen
    check(low_degree == data["degree_three"] == {"1": 33, "2": 12}, "degree multiplicity")


def main(data):
    global checks
    bounds = data["bounds"]
    checks += runpy.run_path(str(HERE/"area_oracle.py"))["areas"](bounds["3"], bounds["4"])
    polynomials = runpy.run_path(str(HERE/"harmonics.py"))["polynomials"]
    for d, tau, s, C, c, a in [(8, 240, "59/100", "1153/1000", 71667, 86016),
                               (24, 196560, "11/20", "259/200", 200841, 323570)]:
        b = bounds[str(d)]
        check((b["tau"], b["s"], b["C"]) == (tau, s, C), "parameters")
        check(Q(b["finite"]) == Q(c, 10000) and Q(b["limit_lower"]) == Q(a, 10000), "constants")
        for key, row in zip(("f", "q"), polynomials(d)):
            check(list(map(Q, b[key])) == row, "spherical harmonic expansion")
    ranks = plane(data["plane"])
    lattice(data["lattices"], bounds)
    extensions(data["extensions"])
    return {"comparisons": checks, "modular_ranks": ranks, "prime": P}


if __name__ == "__main__":
    print(json.dumps(main(json.load(sys.stdin)), sort_keys=True))

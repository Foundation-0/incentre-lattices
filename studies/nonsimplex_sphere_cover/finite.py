"""Exact finite-dimensional diameter bounds. See FINITE.md for the proof."""

import json
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm, prod


DIMENSIONS = (5, 6, 7, 8, 9, 12, 16)
BLOCK_A2 = Q(11257501249, 40730022148)
DIGITS = 18


def check(ok):
    if not ok:
        raise ArithmeticError("finite cover check failed")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def positive_definite(matrix):
    """Sylvester criterion by fraction-free symmetric elimination."""
    prev = 1
    for j, row in enumerate(matrix):
        pivot = row[j]
        check(pivot > 0)
        for k in range(j + 1, len(matrix)):
            other = matrix[k]
            for i in range(k, len(matrix)):
                value = pivot * other[i] - row[k] * row[i]
                other[i], remainder = divmod(value, prev)
                check(not remainder)
        prev = pivot


def check_spans(left, right, delta):
    """Positive quadratic form on the full pair of face spans."""
    a, b = len(left), len(right)
    cols = left + right
    scale = lcm(*(x.denominator for col in cols for x in col))
    cols = [[int(scale * x) for x in col] for col in cols]
    w = (1 - delta) * Q(b, b + 1)
    z = (1 - delta) * Q(a, a + 1)
    common = lcm(w.denominator, z.denominator)
    ww, zz = int(w * common), int(z * common)
    matrix = [[dot(x, y) * (ww if j < a and k < a else zz if j >= a and k >= a else common)
               for k, y in enumerate(cols)] for j, x in enumerate(cols)]
    positive_definite(matrix)


def redistribute(edges, counts, target):
    """Balance each vertex's outflow by transferring residuals along a tree."""
    incident = {}
    for e, (u, v, _, _, _) in enumerate(edges):
        for x in {u, v}:
            incident.setdefault(x, []).append(e)
    parent = {0: None}
    order = [0]
    for e in order:
        for x in edges[e][:2]:
            for f in incident[x]:
                if f not in parent:
                    parent[f] = (e, x)
                    order.append(f)
    check(len(order) == len(edges))
    residual = [m * (c - target) for _, _, _, m, c in edges]
    k = dict.fromkeys(counts, Q(0))
    for f in reversed(order[1:]):
        e, x = parent[f]
        for g, sign in ((f, 1), (e, -1)):
            key = x, edges[g][2]
            k[key] += sign * residual[f] / counts[key]
        residual[e] += residual[f]
    check(residual[0] == 0)
    for u, v, j, _, c in edges:
        check(k[u, j] + k[v, j] == c - target)
    return k


def deformation(n):
    r, s, N = n // 2, n - n // 2, n + 1
    t = Q(1, 50000 if n == 16 else 20000)
    universe = set(range(N))
    groups = (tuple(range(r - 1)), tuple(range(r - 1, n - 2)), tuple(range(n - 2, N)))
    special = groups[-1]
    group = {i: j for j, part in enumerate(groups) for i in part}
    sizes = tuple(map(len, groups))

    # The two cores each give three vertices carrying nonzero flow.
    zero = (0,) * N
    flows = {frozenset((*core, i)): tuple(
        (1 if (j - i) % 3 == 1 else -1) if j in special and j != i else 0
        for j in range(N)) for core in groups[:2] for i in special}

    def face(A):
        a, b = len(A), n - len(A)
        h = flows.get(frozenset(A), zero)
        neighbours = {i: flows.get(frozenset(universe - A - {i}), zero) for i in universe - A}
        check(sum(h) == 0 and all(h[i] == -z[i] for i, z in neighbours.items()))
        sums = [sum(z[j] for z in neighbours.values()) for j in A]
        check(sum(sums) == 0)
        c = Q(b * dot(h, h), 2 * (b + 1)) - Q(dot(sums, sums), 2 * b * (b + 1))
        return h, neighbours, c

    edges, counts, pairs = [], {}, []
    for u in product(*(range(d + 1) for d in sizes)):
        if sum(u) not in (r, s):
            continue
        ways = prod(comb(d, a) for d, a in zip(sizes, u, strict=True))
        A = {i for j, part in enumerate(groups) for i in part[:u[j]]}
        for j, part in enumerate(groups):
            if u[j] == len(part):
                continue
            counts[u, j] = ways * (len(part) - u[j])
            i = part[u[j]]
            B = universe - A - {i}
            v = tuple(len(B.intersection(p)) for p in groups)
            if u > v:
                continue
            h, _, c = face(A)
            weight = counts[u, j] // (2 if u == v else 1)
            edges.append((u, v, j, weight, c + face(B)[2] - h[i] ** 2))
            pairs.append((A, B))
    count = sum(m for _, _, _, m, _ in edges)
    total = sum(m * c for _, _, _, m, c in edges)
    check(count == N * comb(n, r) // (2 if r == s else 1))
    check(total == 3 * (r - 1) * (s - 1) * (Q(1, r) + Q(1, s)))
    avg = total / count
    k = redistribute(edges, counts, avg)
    delta = t**2 * avg * Q(N, 2 * r * s)
    check(0 < delta < Q(1, 10**6))

    def images(A, u, sign):
        a = len(A)
        h, neighbours, _ = face(A)
        offsets = {i: k[u, group[i]] for i in neighbours}
        check(sum(offsets.values()) == 0)
        motion = {i: sign * h[i] + t * offsets[i] for i in neighbours}
        # Uniform operator norm bound for the linear change divided by t.
        bound2 = Q(N, a * (N - a)) * sum(y*y for y in motion.values())
        check(bound2 + sum(dot(z, z) for z in neighbours.values()) <= 9)
        cols = []
        for j in sorted(A):
            out = [Q(int(i == j)) - Q(1, N) for i in range(N)]
            shear = {i: z[j] - Q(sum(z[p] for p in A), a) for i, z in neighbours.items()}
            mean = sum(shear.values()) / len(shear)
            for i in neighbours:
                out[i] += t * (motion[i] / a + sign * (shear[i] - mean))
            cols.append(out)
        return cols

    for (A, B), (u, v, _, _, _) in zip(pairs, edges, strict=True):
        for sign in (-1, 1):
            check_spans(images(A, u, sign), images(B, v, sign), delta)
    return delta, t, count, len(edges)


def check_localization(n, lam2, t, delta):
    # Rational tests of the disjoint-support gap, including both face orders.
    check(Q(49, 100) < lam2 <= Q(64, 81))
    gap = Q(1, 1000)
    eps, shift, angle = Q(1, 1600), Q(11, 100), Q(48, 1000)
    norm = 1 - shift
    check(delta + 12*t < eps and Q(8, 9) + 12*t < Q(9, 10))
    check(18*eps < shift**2 and eps < gap * norm**2)
    check(2*eps < Q(7, 10) * norm**2 * angle**2)
    check(shift**2 < norm * (Q(1, 6) - angle)**2)
    check(Q(9, 10)*(1 + 3*t)**2 + 6*t + 9*t**2 < 1)
    for a in range(1, n):
        for b in range(1, n + 1 - a):
            if a + b == n and abs(a - b) <= 1:
                continue
            z = Q(a * b, (n + 1 - a) * (n + 1 - b))
            check(lam2 - z > 2 * gap)


def decimal_upper(predicate):
    """Least multiple of 10^-DIGITS satisfying the exact diameter bound."""
    unit = 10**DIGITS
    lo, hi = unit, 2 * unit
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if predicate(Q(mid, unit)):
            hi = mid
        else:
            lo = mid
    check(not predicate(Q(lo, unit)) and predicate(Q(hi, unit)))
    return f"{hi // unit}.{hi % unit:0{DIGITS}d}"


def block(n, a2):
    q, rem = divmod(n, 4)
    d2 = min(a2, Q(1, rem)) if rem else a2
    A2, B2 = q / a2 + rem, 4 / d2

    def enough(x):
        if x >= 2:
            return True
        z = 4 / (4 - x*x) - A2 - B2
        return z >= 0 and z*z >= 4 * A2 * B2

    return {"A_squared": str(A2), "d_squared": str(d2), "upper": decimal_upper(enough)}


def row(n, a2):
    r, s = n // 2, n - n // 2
    lam2 = Q(r * s, (r + 1) * (s + 1))
    delta, t, count, orbits = deformation(n)
    check_localization(n, lam2, t, delta)

    def diameter(factor):
        return decimal_upper(lambda x: x*x >= 2 and (x*x - 2)**2 >= 4 * factor**2 * lam2)

    simplex, direct = diameter(1), diameter(1 - delta)
    old, new = block(n, Q(67, 260)), block(n, a2)
    check(Q(direct) < Q(simplex) < Q(new["upper"]) < Q(old["upper"]))
    return {"n": n, "lambda_squared": str(lam2), "simplex_upper": simplex,
            "direct": {"t": str(t), "delta": str(delta), "pairs": count,
                       "orbits": orbits, "upper": direct},
            "upstream_block": old, "revised_block": new}


def main():
    result = {"a_squared": str(BLOCK_A2),
              "rows": [row(n, BLOCK_A2) for n in DIMENSIONS]}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

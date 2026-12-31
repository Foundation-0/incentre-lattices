"""Lattice shells in integer coordinates and zonotope volumes in root coordinates."""

import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import factorial


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def signed_pair(d, a):
    for i, j in combinations(range(d), 2):
        for x, y in product((-a, a), repeat=2):
            point = [0]*d
            point[i], point[j] = x, y
            yield tuple(point)


def codewords():
    # Cyclic binary Golay code, extended by the parity coordinate.
    g = sum(1 << j for j in (0, 1, 5, 6, 7, 9, 11))
    words = [0]
    for i in range(12):
        words += [w ^ (g << i) for w in words]
    words = [w | ((w.bit_count() % 2) << 23) for w in words]
    check(len(set(words)) == 4096, "code index")
    check(Counter(w.bit_count() for w in words) ==
          {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}, "code enumerator")
    return words


def leech():
    yield from signed_pair(24, 4)
    for word in codewords():
        support = [j for j in range(24) if word >> j & 1]
        if len(support) == 8:
            for signs in range(128):
                point = [0]*24
                for i, j in enumerate(support):
                    point[j] = -2 if signs >> i & 1 else 2
                if signs.bit_count() % 2:
                    point[support[-1]] = -2
                yield tuple(point)
        point = [-1 if word >> j & 1 else 1 for j in range(24)]
        for j in range(24):
            point[j] *= -3
            yield tuple(point)
            point[j] //= -3


def shell(d):
    if d in (3, 4):
        return list(signed_pair(d, 1))
    if d == 8:
        return list(signed_pair(8, 2)) + [
            v for v in product((-1, 1), repeat=8) if sum(v) % 4 == 0]
    return list(leech())


def ball(d):
    length, index, tau = {3: (2, 2, 12), 4: (2, 2, 24), 8: (8, 256, 240),
                          24: (32, 2**36, 196560)}[d]
    points = shell(d)
    check(len(points) == len(set(points)) == tau, "shell size")
    check(all(sum(a*a for a in x) == length for x in points), "norm")
    inner = Counter(sum(a*b for a, b in zip(points[0], x)) for x in points)
    check(max(t for t in inner if t < length) == length//2, "separation")
    return {"squared_length": length, "covolume_squared": str(Q(index**2, length**d)),
            "points": tau+1, "contacts": tau + tau*inner[length//2]//2,
            "inner": sorted(inner.items())}


def ball_bound(d):
    # U bounds (unit-ball volume / lattice covolume)^(1/d).
    L, num, covolume = {3: (5, 181, Q(707, 1000)), 4: (7, 178, Q(1, 2)),
                        8: (12, 169, Q(1, 16)), 24: (30, 155, Q(1, 2**24))}[d]

    def volume(j, pi):
        if j % 2:
            return 2**j * factorial(j//2) * pi**(j//2) / factorial(j)
        return pi**(j//2) / factorial(j//2)

    u, pi = Q(num, 100), Q(355, 113)
    check(d != 3 or covolume**2 < Q(1, 2), "FCC cell")
    check(covolume*u**d > volume(d, pi), "normalisation")
    check(volume(d-1, pi) * u * (1+2*u/L)**(d-1) < L*volume(d, Q(314159, 100000)),
          "shadow")
    return [L, str(u)]


# Simply laced diagrams. Each tuple lists the neighbours of one vertex.
def diagram(d):
    links = [(i, i+1) for i in range(d-2)] + [(2 if d == 8 else 1, d-1)]
    if d == 3:
        links = [(0, 1), (1, 2)]
    return tuple(tuple(j for j in range(d) if (min(i,j), max(i,j)) in links)
                 for i in range(d))


@cache
def measures(graph):
    """Weyl order and root-coordinate volume. Works also for disconnected diagrams."""
    d = len(graph)
    if not d:
        return 1, 1
    roots = {tuple(int(i == j) for j in range(d)) for i in range(d)}
    stack = list(roots)
    while stack:
        r = stack.pop()
        for i, neighbours in enumerate(graph):
            a = sum(r[j] for j in neighbours) - r[i]
            if a >= 0 and a != r[i]:
                other = r[:i] + (a,) + r[i+1:]
                if other not in roots:
                    roots.add(other)
                    stack.append(other)

    def parabolic(indices):
        return measures(tuple(tuple(j for j, u in enumerate(indices) if u in graph[i])
                              for i in indices))

    # Orbit of a dominant root in one component.
    top = max((r for r in roots if r[0]), key=sum)
    wall = [2*top[i] - sum(top[j] for j in graph[i]) for i in range(d)]
    check(min(wall) >= 0, "dominant root")
    orbit = 2 * sum(any(a*b for a, b in zip(r, top)) for r in roots)
    order = orbit * parabolic([i for i, a in enumerate(wall) if not a])[0]
    total = 0
    for i in range(d):
        w, v = parabolic([j for j in range(d) if i != j])
        check(order % w == 0, "facet count")
        total += (order//w) * v * sum(r[i] for r in roots)
    check(total % (2*d) == 0, "integral volume")
    return order, total//(2*d)


def grids():
    rows = []
    for d, m in ((3, 4), (4, 3), (8, 2)):
        points = set(product(range(m), repeat=d))
        edges = 0
        for p in points:
            for i in range(d):
                edges += p[:i] + (p[i]+1,) + p[i+1:] in points
        rows.append([d, m, len(points), edges])
    return rows


if __name__ == "__main__":
    print(json.dumps({"balls": {d: ball(d) for d in (3, 4, 8, 24)},
                      "weyl_and_volume": {d: measures(diagram(d)) for d in (3, 4, 8)},
                      "cubes": grids(), "shadow": {d: ball_bound(d) for d in (3, 4, 8, 24)}}, sort_keys=True))

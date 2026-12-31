"""Lift every extremal graph in the Alexeev–Mixon–Parshall table to the plane."""

import hashlib
import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

GRAPH_SHA = "4f7da8729d4818712e8718daabce29fb7f423cd7abec07eb195f0a04d6601a49"
# Consecutive powers of exp(i*pi/3) in the basis 1, exp(i*pi/3).
UNITS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
ZERO = (0, 0, 0, 0)
SCALE = 36 * 74


def check(condition, reason):
    if not condition:
        raise AssertionError(reason)


def graph6(word):
    n = ord(word[0]) - 63
    check(n < 63, "expected short header")
    bits = iter("".join(format(ord(c) - 63, "06b") for c in word[1:]))
    return n, {(i, j) for j in range(n) for i in range(j) if next(bits) == "1"}


def relations(n, edges):
    """Constraints on the direction of each *oriented* edge, modulo six."""
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    graph = defaultdict(list)
    for i in range(n):
        for j in sorted(adj[i]):
            graph[i, j].append(((j, i), (3,)))
            for k in sorted(adj[i] & adj[j]):
                graph[i, j].append(((i, k), (1, -1)))
            for k in sorted(adj[i] - {j}):
                for l in sorted((adj[k] & adj[j]) - {i}):
                    graph[i, j].append(((k, l), (0,)))
    return graph, adj


def seeds(graph):
    unseen = set(graph)
    components = []
    while unseen:
        root = min(unseen)
        todo = [root]
        size = 0
        while todo:
            v = todo.pop()
            if v in unseen:
                unseen.remove(v)
                size += 1
                todo.extend(w for w, _ in graph[v])
        components.append((-size, root))
    return [root for _, root in sorted(components)[:2]]


def directions(graph, known):
    """Propagate single choices. Branch only at a free triangle."""
    while True:
        branch = None
        forced = None
        for edge, angle in known.items():
            for other, steps in graph[edge]:
                allowed = tuple((angle + step) % 6 for step in steps)
                if other in known:
                    if known[other] not in allowed:
                        return
                elif len(allowed) == 1:
                    forced = (other, allowed[0])
                else:
                    branch = (other, allowed)
        if forced is None:
            break
        known[forced[0]] = forced[1]
    if branch is None:
        yield known
    else:
        other, allowed = branch
        for angle in allowed:
            yield from directions(graph, {**known, other: angle})


def add(p, q):
    return tuple(a + b for a, b in zip(p, q))


def sub(p, q):
    return tuple(a - b for a, b in zip(p, q))


def scale(k, p):
    return tuple(k * x for x in p)


def integrate(choices, n):
    # p = a + z*b, a and b in the triangular lattice.
    pos = {1: ZERO}
    for _ in range(n):
        for axis, angles in enumerate(choices):
            for (i, j), angle in angles.items():
                if i not in pos:
                    continue
                delta = (0, 0) * axis + UNITS[angle] + (0, 0) * (1 - axis)
                end = add(pos[i], delta)
                check(j not in pos or pos[j] == end, "cycle requires separate solution")
                pos[j] = end
    check(set(pos) in (set(range(n)), set(range(1, n))), "unreached vertices")
    check(len(set(pos.values())) == len(pos), "forced collision")
    return pos


def product_eis(p, q):
    a, b = p
    c, d = q
    return a*c - b*d, a*d + b*c + b*d


def norm(p):
    a, b = p
    return a*a + a*b + b*b


def equation(delta):
    # 2 Re(w conjugate(z)) = t
    a, b = delta[:2], delta[2:]
    return product_eis(a, (b[0]+b[1], -b[1])), 1 - norm(a) - norm(b)


def evaluate(pos, phase, real, imag, den):
    """z = phase * (real + imag*i*sqrt(11))/den, output scaled by 2*den."""
    out = {}
    for i, (a, b, c, d) in pos.items():
        u, v = product_eis((c, d), phase)
        out[i] = ((2*a+b)*den + (2*u+v)*real, -v*imag,
                  b*den + v*real, (2*u+v)*imag)
    return out


def square(v):
    # Write the vector as A + i*T*B with A,B in the four-term basis.
    a, b, c, d, e, f, g, h = v
    m, n = e*e+33*f*f+3*g*g+11*h*h, 2*(e*f+g*h)
    return (a*a+33*b*b+3*c*c+11*d*d + 407*m+33*148*n,
            2*(a*b+c*d) + 407*n+148*m,
            2*(c*e+11*d*f-a*g-11*b*h),
            2*(d*e+3*c*f-a*h-3*b*g))


def extensions(core, adj):
    p = {i: scale(74, v) + ZERO for i, v in core.items()}
    if 0 in core:
        yield p
        return
    check(len(adj[0]) == 2, "expected degree two")
    i, j = sorted(adj[0])
    a, b = core[i], core[j]
    delta = sub(a, b)
    length = square(delta + ZERO)
    centre = scale(37, add(a, b)) + ZERO
    if length == (36**2, 0, 0, 0):
        x, y, u, v = delta
        offset = scale(37, (-3*u, -v, x, 3*y)) + ZERO
    elif length == (4*36**2, 36**2//3, 0, 0):
        return
    else:
        check(length == (4*36**2, -(36**2//3), 0, 0), "unexpected chord")
        offset = ZERO + delta
    for sign in (1, -1):
        yield {**p, 0: add(centre, scale(sign, offset))}


def matrix(p, den, edges):
    result = [[ZERO] * len(p) for _ in p]
    for i, j in combinations(range(len(p)), 2):
        d = square(sub(p[i], p[j]))
        if d == ZERO or ((d == (den*den, 0, 0, 0)) != ((i, j) in edges)):
            return None
        result[i][j] = result[j][i] = d
    return result


def signature(dist):
    return tuple(sorted(dist[i][j] for i, j in combinations(range(len(dist)), 2)))


def congruent(left, right):
    profiles = defaultdict(list)
    for j, row in enumerate(right):
        profiles[tuple(sorted(row))].append(j)
    options = [profiles[tuple(sorted(r))] for r in left]
    order = sorted(range(len(left)), key=lambda i: len(options[i]))

    def match(perm):
        if len(perm) == len(order):
            return True
        i = order[len(perm)]
        return any(match({**perm, i: j}) for j in options[i] if j not in perm.values()
                   and all(left[i][k] == right[j][l] for k, l in perm.items()))

    return match({})


def serialise(p, den):
    return [[str(Fraction(x, den)) for x in p[i]] for i in range(len(p))]


def samples(pos, edges):
    # z = (m + i sqrt(3))/(m - i sqrt(3))
    chosen = {}
    for m in (5, 7, 11, 13):
        den = m*m + 3
        phase = (m*m-3-2*m, 4*m)
        check(norm(phase) == den**2, "bad rational phase")
        p = {i: v + ZERO for i, v in evaluate(pos, phase, 1, 0, den).items()}
        dist = matrix(p, 2*den, edges)
        if dist is not None:
            key = tuple(Fraction(d[0], 4*den*den) for d in signature(dist))
            chosen[key] = serialise(p, 2*den)
        if len(chosen) == 2:
            return list(chosen.values())
    raise AssertionError("need two distinct spectra")


def solve(n, edges):
    graph, adj = relations(n, edges)
    roots = seeds(graph)
    choices = [list(directions(graph, {seed: 0})) for seed in roots]
    classes = {}
    flexible = None
    for angles in product(*choices):
        pos = integrate(angles, n)
        cuts = []
        for i, j in sorted(edges):
            if i not in pos or j not in pos:
                continue
            w, t = equation(sub(pos[i], pos[j]))
            if w != (0, 0):
                cuts.append((w, t))
            else:
                check(t == 0, "inconsistent constant constraint")
        if not cuts and len(roots) == 2:
            check(len(pos) == n, "incomplete flexible graph")
            check(any(equation(sub(x, y))[0] != (0, 0)
                      for x, y in combinations(pos.values(), 2)), "trivial motion")
            flexible = samples(pos, edges)
            continue
        if cuts:
            w, t = cuts[0]
            check(norm(w) == 9 and t == -5, "unexpected line")
            phases = [(w, t, s, 18) for s in (-1, 1)]
        else:
            phases = [((1, 0), 18, 0, 18)]
        for args in phases:
            for p in extensions(evaluate(pos, *args), adj):
                dist = matrix(p, SCALE, edges)
                if dist is None:
                    continue
                key = tuple(sorted(tuple(sorted(row)) for row in dist))
                if key in classes:
                    check(congruent(classes[key][0], dist), "ambiguous spectrum")
                else:
                    classes[key] = (dist, serialise(p, SCALE))
    if flexible is not None:
        check(not classes, "mixed branches")
        return True, flexible, set()
    check(classes, "no embedding")
    return False, [p for _, p in classes.values()], set(classes)


def classify():
    data = Path(__file__).with_name("graph6.txt").read_bytes()
    check(hashlib.sha256(data).hexdigest() == GRAPH_SHA, "graph6 digest")
    solutions, flexible, counts = {}, [], {}
    profiles = defaultdict(set)
    for index, word in enumerate(data.decode("ascii").splitlines()):
        n, edges = graph6(word)
        if n < 2:
            solutions[index] = [[["0"]*8 for _ in range(n)]]
            counts[n] = 1
            continue
        free, points, keys = solve(n, edges)
        solutions[index] = points
        if free:
            flexible.append(index)
            counts[n] = "continuum"
        elif counts.get(n) != "continuum":
            counts[n] = counts.get(n, 0) + len(points)
        check(profiles[n].isdisjoint(keys), "profile coincidence across graphs")
        profiles[n].update(keys)
    witnesses = {}
    collisions = []
    for index, configs in solutions.items():
        for option, config in enumerate(configs):
            p = [tuple(map(Fraction, v)) for v in config]
            key = len(p), tuple(sorted(square(sub(a, b)) for a, b in combinations(p, 2)))
            pair = (index, option)
            if key in witnesses:
                collisions.append((witnesses[key], pair))
            else:
                witnesses[key] = pair
    check(collisions == [((38, 0), (38, 1))], "unexpected collision list")
    return {"solutions": solutions, "flexible": flexible, "counts": counts,
            "distinct_spectra": list(witnesses.values())}


if __name__ == "__main__":
    print(json.dumps(classify(), separators=(",", ":")))

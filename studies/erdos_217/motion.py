"""An independent tangent-space check of the distance partitions."""

from fractions import Fraction
from itertools import combinations

from geometry import area, distance


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i, x in enumerate(v):
            if x:
                if i not in pivots:
                    pivots[i] = [t / x for t in v]
                    break
                for j in range(i, len(v)):
                    v[j] -= x * pivots[i][j]
    return len(pivots)


def tangent(points, released=None):
    """Compare the velocity equations with the equations on the Gale kernel."""
    n = len(points)
    colours = {}
    rows = []
    first = {}
    for i, j in combinations(range(n), 2):
        p, q = points[i], points[j]
        d = distance(p, q)
        label = None if (i, j) == released else d
        colours.setdefault(label, []).append((i, j))
        a, b = p[0] - q[0], p[1] - q[1]
        row = [0] * (2*n)
        row[2*i:2*i+2] = [2*a+b, a+2*b]
        row[2*j:2*j+2] = [-2*a-b, -a-2*b]
        if label in first:
            rows.append([x-y for x, y in zip(row, first[label])])
        else:
            first[label] = row

    # Each fourth point gives a signed complementary-minor column.
    gale = []
    for k in range(3, n):
        ids = (0, 1, 2, k)
        z = [0] * n
        for j, i in enumerate(ids):
            z[i] = (-1)**j * area(*(points[t] for t in ids if t != i))
        if (not z[k] or sum(z) or any(sum(w*p[i] for w, p in zip(z, points))
                                     for i in (0, 1))):
            raise AssertionError("invalid Gale basis")
        gale.append(z)
    dual = [[sum(z[i]*w[j] + z[j]*w[i] for i, j in edges)
             for edges in colours.values()]
            for k, z in enumerate(gale) for w in gale[k:]]
    primal_rank, dual_rank = rank(rows), rank(dual)
    if primal_rank != 2*n-4 or dual_rank != len(colours)-1:
        raise AssertionError((released, primal_rank, dual_rank))
    return primal_rank, dual_rank


def top_colour(points):
    """Compress the centred signless incidence energy to affine functions."""
    groups = {}
    for i, j in combinations(range(len(points)), 2):
        groups.setdefault(distance(points[i], points[j]), []).append((i, j))
    d = max(groups, key=lambda s: len(groups[s]))
    edges = groups[d]
    m, n = len(edges), len(points)
    q = [[0]*n for _ in range(n)]
    for i, j in edges:
        q[i][i] += 1
        q[j][j] += 1
        q[i][j] += 1
        q[j][i] += 1
    energy = [[m*q[i][j] - q[i][i]*q[j][j] for j in range(n)] for i in range(n)]
    form = [[sum(p[a]*r[b]*energy[i][j] for i, p in enumerate(points)
                 for j, r in enumerate(points)) for b in (0, 1)] for a in (0, 1)]
    sums = [(points[i][0]+points[j][0], points[i][1]+points[j][1]) for i, j in edges]
    direct = [[sum((p[a]-r[a])*(p[b]-r[b]) for p, r in combinations(sums, 2))
               for b in (0, 1)] for a in (0, 1)]
    if form != direct or rank(form) != 2:
        raise AssertionError("centred edge sums")
    return {"squared_length": d, "edges": m, "signless_rank": rank(q), "form": form}

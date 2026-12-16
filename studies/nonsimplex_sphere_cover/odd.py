"""Exact sublevel polytopes of the clipped odd maps described in SEARCH.md."""

from fractions import Fraction as Q
from itertools import combinations, product
import json


def polytopes(m, t, a, b):
    """Sort the two sign groups and branch on the smallest entry and caps."""
    half = m // 2
    for small, cap1, cap2 in product((0, half), (False, True), (False, True)):
        # Each row encodes left side <= right side, last entry is RHS.
        rows = []

        def append(rhs, entries):
            row = [0] * m + [rhs]
            for j, x in entries:
                row[j] = x
            rows.append(row)

        append(0, [(small, -1)])
        append(0, [(small, 1), (half - small, -1)])
        for j in range(1, m):
            if j != half:
                append(0, [(j - 1, 1), (j, -1)])
        for last, cap in ((half - 1, cap1), (m - 1, cap2)):
            append(1, [(last, a), (small, b if cap else -b)])
            if not cap:
                rows.append([1 if j == last else t if j < half else -t
                             for j in range(m)] + [1])
        yield rows


def solve(active):
    """Return the unique vertex of these hyperplanes, or None for a tie."""
    rows = [row.copy() for row in active]
    m = len(rows)
    for i in range(m):
        k = next((j for j in range(i, m) if rows[j][i]), None)
        if k is None:
            return None
        rows[i], rows[k] = rows[k], rows[i]
        pivot = rows[i][i]
        for j in range(i + 1, m):
            if rows[j][i]:
                factor = Q(rows[j][i]) / pivot
                for l in range(i + 1, m + 1):
                    rows[j][l] -= factor * rows[i][l]
    x = [Q(0)] * m
    for i in reversed(range(m)):
        rhs = rows[i][m] - sum(rows[i][j] * x[j] for j in range(i + 1, m))
        x[i] = Q(rhs) / rows[i][i]
    return tuple(x)


def value(x, i, t, a, b):
    """Unnormalised folded form for coordinate i, even away from maxima."""
    near = min(z for j, z in enumerate(x) if j != i)
    raw = x[i] + t * sum(z if j < len(x) // 2 else -z
                         for j, z in enumerate(x) if j != i)
    return max(a * x[i] - b * near, min(raw, a * x[i] + b * near))


def check(m, t, a, b):
    scale2 = 1 + (m - 1) * t*t
    if m not in (4, 6, 8) or not (0 < t < 1 and 0 < 2*b <= a and a*a + b*b <= scale2):
        raise ValueError("Invalid slopes or chamber assumptions")
    count = 0
    vertices = set()
    for rows in polytopes(m, t, a, b):
        for active in combinations(rows, m):
            count += 1
            x = solve(active)
            if x is not None and all(sum(u*v for u, v in zip(row, x)) <= row[m]
                                     for row in rows):
                vertices.add(x)
    if not vertices:
        raise ValueError("No vertices recovered")
    for x in vertices:
        if max(abs(value(x, i, t, a, b)) for i in range(m)) > 1:
            raise ValueError("Vertex outside signed sublevel set")
    radius2, witness = max((sum(u*u for u in x), x) for x in vertices)
    if max(abs(value(witness, i, t, a, b)) for i in range(m)) != 1:
        raise ValueError("Farthest vertex does not attain the sublevel")
    margin2 = 1 / (scale2 * radius2)
    return {"m": m, "t": str(t), "a": str(a), "b": str(b),
            "active_sets": count, "vertices": len(vertices),
            "farthest": list(map(str, witness)), "radius_squared": str(radius2),
            "margin_squared": str(margin2), "objective": str(m * margin2 / 2)}


def verify():
    # Integer numerators on the same 10^-4 grid as the search.
    candidates = ((4, 2052, 9556, 4616), (6, 1476, 10035, 3192), (8, 1048, 10039, 2628))
    return {"clipped": [check(m, Q(t, 10000), Q(a, 10000), Q(b, 10000))
                        for m, t, a, b in candidates]}


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True, indent=2))

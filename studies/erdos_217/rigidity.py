"""Which planar distance equalities already determine the similarity class?"""

from itertools import combinations, combinations_with_replacement
from math import gcd


def partition(points, split=()):
    """Release every edge in split into its own squared distance variable."""
    if any(len(p) != 2 or any(type(z) is not int for z in p) for p in points):
        raise ValueError("expected integer lattice pairs")
    split = frozenset(split)
    distances = {}
    for i, j in combinations(range(len(points)), 2):
        x = points[i][0] - points[j][0]
        y = points[i][1] - points[j][1]
        distances[i, j] = x * x + x * y + y * y
    if 0 in distances.values() or not split <= distances.keys():
        raise ValueError("repeated point or invalid edge")
    labels = {e: (s, e if e in split else ()) for e, s in distances.items()}
    keys = sorted(set(labels.values()))
    colours = {e: keys.index(label) for e, label in labels.items()}
    return colours, [s for s, _ in keys]


def minors(colours, columns):
    """Generate cubic minors on up to four indices of the doubled Gram matrix at vertex 0."""
    vertices = range(1, max(j for i, j in colours) + 1)
    gram = {}
    for i in vertices:
        for j in vertices:
            entry = [(colours[0, i], 1), (colours[0, j], 1)]
            if i != j:
                entry.append((colours[min(i, j), max(i, j)], -1))
            gram[i, j] = entry

    subsets = list(combinations(vertices, 3))
    for idx, (a, b, c) in enumerate(subsets):
        for i, j, k in subsets[:idx + 1]:
            if len({a, b, c, i, j, k}) > 4:
                continue
            row = {}
            for u, v, w in ((i, j, k), (j, k, i), (k, i, j)):
                for p, q, sign in ((v, w, 1), (w, v, -1)):
                    for x, s in gram[a, u]:
                        for y, t in gram[b, p]:
                            for z, h in gram[c, q]:
                                col = columns[tuple(sorted((x, y, z)))]
                                row[col] = row.get(col, 0) + sign * s * t * h
            yield {j: t for j, t in row.items() if t}


def reduce_row(row, pivots):
    """Integer elimination preserving the rational row space."""
    while row:
        j = min(row)
        if j not in pivots:
            break
        pivot = pivots[j]
        a, b = pivot[j], row[j]
        if a != 1:
            row = {i: a * x for i, x in row.items()}
        for i, x in pivot.items():
            y = row.get(i, 0) - b * x
            if y:
                row[i] = y
            else:
                row.pop(i, None)
        if row and a != 1:
            g = gcd(*row.values())
            if g > 1:
                row = {i: x // g for i, x in row.items()}
    return row


def insert(row, pivots):
    rem = reduce_row(row, pivots)
    if rem:
        j = min(rem)
        scale = gcd(*rem.values()) * (1 if rem[j] > 0 else -1)
        pivots[j] = {i: x // scale for i, x in rem.items()}


def certify(points, split=()):
    """Check global similarity for distinct planar points.

    A pair (i, j) gives a positive factor x_i x_j. A six-tuple (i, j, k,
    a, b, c) uses x_i (x_j - x_k) and requires a, b, c noncollinear.
    None means the test was inconclusive. The rank refers to the selected
    minors before adding any colour identification.
    """
    colours, sizes = partition(points, split)
    variables = range(len(sizes))
    pairs = list(combinations_with_replacement(variables, 2))
    columns = {m: i for i, m in enumerate(combinations_with_replacement(variables, 3))}
    pivots = {}
    for row in sorted(minors(colours, columns), key=len):
        insert(row, pivots)

    def product(i, terms):
        # Multiply a quadratic by x_i. Each term is (coefficient, j, k).
        row = {}
        for coeff, j, k in terms:
            col = columns[tuple(sorted((i, j, k)))]
            row[col] = row.get(col, 0) + coeff
        return {col: v for col, v in row.items() if v}

    def forces_ratios(i, factor):
        for h in variables[1:]:
            terms = []
            for s, j in factor:
                terms.extend([(s * sizes[0], j, h), (-s * sizes[h], j, 0)])
            if reduce_row(product(i, terms), pivots):
                return False
        return True

    for i, j in pairs:
        if forces_ratios(i, [(1, j)]):
            return len(pivots), (i, j)

    for i in variables:
        for j, k in combinations(variables, 2):
            if sizes[j] == sizes[k] or not forces_ratios(i, [(1, j), (-1, k)]):
                continue
            # If the second factor vanishes, every quadratic multiple of
            # x_j - x_k vanishes. Test whether this forces collinearity.
            merged = pivots.copy()
            for p, q in pairs:
                insert(product(p, [(1, q, j), (-1, q, k)]), merged)
            for a, b, c in combinations(range(len(points)), 3):
                x, y, z = colours[a, b], colours[b, c], colours[a, c]
                heron = [(2, x, y), (2, y, z), (2, z, x),
                         (-1, x, x), (-1, y, y), (-1, z, z)]
                if not reduce_row(product(i, heron), merged):
                    return len(pivots), (i, j, k, a, b, c)
    return len(pivots), None

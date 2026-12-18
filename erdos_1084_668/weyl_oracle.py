"""Root zonotope volumes from the heights of the facets at the Weyl vector."""

from fractions import Fraction
from functools import cache
from math import factorial, prod


def _heights(nodes, neighbours):
    # The Cartan matrix is positive definite, so each pivot is positive.
    rows = [[Fraction(2 if i == j else -int(j in neighbours[i]))
             for j in nodes] + [Fraction(1)] for i in nodes]
    for k, row in enumerate(rows):
        pivot = row[k]
        if pivot <= 0:
            raise AssertionError("Nonpositive Cartan pivot")
        rows[k] = [x / pivot for x in row]
        for j, other in enumerate(rows):
            if j != k:
                rows[j] = [x - other[k] * y for x, y in zip(other, rows[k])]
    return [row[-1] for row in rows]


def volumes():
    # Deleting vertices of E8 also gives the diagrams of D4 and A3.
    neighbours = [set() for _ in range(8)]
    for i, j in [(0, 1), (0, 2), (0, 3), (2, 4), (3, 5), (5, 6), (6, 7)]:
        neighbours[i].add(j)
        neighbours[j].add(i)

    def order(nodes):
        pending = set(nodes)
        result = 1
        while pending:
            block = {pending.pop()}
            frontier = set(block)
            while frontier:
                new = (neighbours[frontier.pop()] & pending) - block
                frontier.update(new)
                block.update(new)
            pending -= block
            rank = len(block)
            if not {0, 1, 2, 3} <= block:
                result *= factorial(rank + 1)
            elif 4 not in block or 5 not in block:
                result *= 2 ** (rank - 1) * factorial(rank)
            else:
                degrees = {6: (2, 5, 6, 8, 9, 12),
                           7: (2, 6, 8, 10, 12, 14, 18),
                           8: (2, 8, 12, 14, 18, 20, 24, 30)}
                result *= prod(degrees[rank])
        return result

    @cache
    def volume(nodes):
        if not nodes:
            return 1
        total = Fraction(0)
        for index, height in enumerate(_heights(nodes, neighbours)):
            facet = nodes[:index] + nodes[index + 1:]
            count, remainder = divmod(order(nodes), order(facet))
            if remainder:
                raise AssertionError("Invalid parabolic index")
            total += count * height * volume(facet)
        result = total / len(nodes)
        if result.denominator != 1:
            raise AssertionError("Nonintegral lattice volume")
        return result.numerator

    return {d: [order(tuple(range(d))), volume(tuple(range(d)))] for d in (3, 4, 8)}

"""Independent column enumeration and exhaustive progression tests."""

from itertools import combinations


def profile(word):
    """Count interval progressions by the number of distinct colours."""
    counts = [0] * 4
    for left, right in combinations(range(len(word)), 2):
        step, residue = divmod(right - left, 3)
        if not residue:
            colours = {word[left], word[left + step], word[right - step], word[right]}
            counts[len(colours) - 1] += 1
    return counts


def cyclic(word):
    """Count all starts and nonzero steps, including steps of small order."""
    counts = [0] * 4
    n = len(word)
    for step in range(1, n):
        for start in range(n):
            colours = {word[(start + t * step) % n] for t in range(4)}
            counts[len(colours) - 1] += 1
    return counts


def cross(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def contains_polygon(points, k):
    # A strictly smaller hull forces the target to omit a hull vertex.
    # Recurse on all such deletions, remembering unsuccessful subsets.
    missed = set()

    def visit(sites):
        if sites in missed:
            return False
        hull = []
        for seq in (sites, reversed(sites)):
            chain = []
            for point in seq:
                while len(chain) > 1 and cross(chain[-2], chain[-1], point) <= 0:
                    chain.pop()
                chain.append(point)
            hull.extend(chain[:-1])
        if len(hull) >= k:
            return True
        if len(sites) > k:
            for point in hull:
                i = sites.index(point)
                if visit(sites[:i] + sites[i + 1:]):
                    return True
        missed.add(sites)
        return False

    return len(points) >= k and visit(tuple(sorted(points)))


def grid(n, hexagonal, size, k):
    """Count general-position subsets and those avoiding a convex k-gon."""
    points = [
        (x, y) for x in range(n) for y in range(n)
        if not hexagonal or abs(x + y - n + 1) <= n // 2
    ]
    lines = [
        [sum(1 << a for a, r in enumerate(points) if cross(p, q, r) == 0)
         for q in points]
        for p in points
    ]
    # Take the central columns first. A pair in one column excludes
    # only points in that column, so we can ignore it after this choice.
    order = sorted(range(n), key=lambda x: abs(2 * x - n + 1))
    columns = [tuple(i for i, p in enumerate(points) if p[0] == x) for x in order]
    options = [
        [[(sum(1 << j for j in c), c) for c in combinations(col, t)]
         for t in range(3)]
        for col in columns
    ]
    count = avoid = 0

    def visit(index, selected, forbidden):
        nonlocal count, avoid
        needed = size - len(selected)
        if not needed:
            count += 1
            if not contains_polygon([points[i] for i in selected], k):
                avoid += 1
            return
        minimum = max(0, needed - 2 * (n - index - 1))
        for t in range(minimum, min(needed, 2) + 1):
            for mask, choice in options[index][t]:
                if forbidden & mask:
                    continue
                updated = forbidden
                for a in choice:
                    row = lines[a]
                    for b in selected:
                        updated |= row[b]
                visit(index + 1, selected + choice, updated)

    visit(0, (), 0)
    return [count, avoid]


def circular_bits(word):
    """Bit i is the start i. Count starts in parallel for each positive step."""
    n = len(word)
    mask = (1 << n)-1
    labels = {c: j for j, c in enumerate(sorted(set(word)))}
    bits = [sum(1 << i for i, c in enumerate(word) if (labels[c] >> j) & 1)
            for j in range((len(labels)-1).bit_length())]
    counts = [0]*4
    for step in range(1, n):
        # Differences of the first colour with each of its three successors.
        a = b = c = ab = ac = bc = 0
        for x in bits:
            y = (x >> step) | ((x << (n-step)) & mask)
            z = (y >> step) | ((y << (n-step)) & mask)
            w = (z >> step) | ((z << (n-step)) & mask)
            a |= x ^ y
            b |= x ^ z
            c |= x ^ w
            ab |= y ^ z
            ac |= y ^ w
            bc |= z ^ w
        # Count first occurrences after the first slot.
        u, v, w = a, b & ab, c & ac & bc
        one = n-(u | v | w).bit_count()
        four = (u & v & w).bit_count()
        three = ((u & v) | (u & w) | (v & w)).bit_count()-four
        counts[0] += one
        counts[1] += n-one-three-four
        counts[2] += three
        counts[3] += four
    return counts


def chain_maximum(points):
    """Longest two convex chains with identical extremities, for distinct abscissae."""
    sites = sorted(points)
    if any(p[0] >= q[0] for p, q in zip(sites, sites[1:])):
        raise AssertionError("abscissae")
    best = 0
    for first in range(len(sites)-1):
        lengths = {}
        for sign in (-1, 1):
            paths = {}
            for end in range(first+1, len(sites)):
                paths[first, end] = 2
                for prev in range(first+1, end):
                    paths[prev, end] = max(
                        (1+paths[a, prev] for a in range(first, prev)
                         if paths[a, prev] and sign*cross(sites[a], sites[prev], sites[end]) > 0), default=0)
                lengths[sign, end] = max(paths[i, end] for i in range(first, end))
        for end in range(first+1, len(sites)):
            best = max(best, lengths[-1, end]+lengths[1, end]-2)
    return best

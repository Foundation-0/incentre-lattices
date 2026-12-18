"""Check a supplied layout by convex separation, containment and area."""

from math import gcd


class Invalid(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Invalid(message)


def det(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def sides(poly):
    return zip(poly, poly[1:] + poly[:1])


def separates(poly, other):
    return any(all(det(x, y, z) <= 0 for z in other) for x, y in sides(poly))


def verify(u, v, g, target, pieces):
    require(all(type(n) is int for n in (u, v, g)), "parameter type")
    require(0 < u < v < 2 * u and gcd(u, v) == 1 and g > 0, "domain")
    a, b, c = u * u, v * v - u * u, u * v
    expected = sorted((a, b, c))

    def points(vertices):
        require(len(vertices) == 3 and all(len(p) == 2 and
                all(type(x) is int for x in p) for p in vertices), "coordinates")

    def squared(p, q, n=1):
        # Physical squared distance per step. The denominator must cancel.
        x, y = p[0] - q[0], p[1] - q[1]
        length, rem = divmod(u * (x * x + y * y) + v * x * y, u**3 * n**2)
        require(rem == 0, "non-integral squared length")
        return length

    points(target)
    area = det(*target)
    require(area > 0, "outer orientation")
    require([squared(x, y) for x, y in sides(target)] ==
            [(g * b * n)**2 for n in (v, u, u)], "outer shape")
    boxes = []
    total = count = 0
    for p, q, r, cols, rows in pieces:
        points((p, q, r))
        require(type(cols) is type(rows) is int and cols > 0 and rows >= 0, "grid size")
        volume = det(p, q, r)
        require(volume != 0, "degenerate piece")
        if rows:
            fourth = (q[0] + r[0] - p[0], q[1] + r[1] - p[1])
            poly = (p, q, fourth, r)
            first = tuple((x - y) * rows for x, y in zip(q, p))
            second = tuple((x - y) * cols for x, y in zip(r, p))
            lengths = (squared(p, q, cols), squared(p, r, rows),
                       squared(first, second, cols * rows))
            total += 2 * abs(volume)
            count += 2 * cols * rows
        else:
            poly = (p, q, r)
            lengths = [squared(x, y, cols) for x, y in sides(poly)]
            total += abs(volume)
            count += cols**2
        require(sorted(lengths) == [t * t for t in expected], "wrong tile")
        if volume < 0:
            poly = poly[::-1]
        require(all(det(x, y, z) >= 0 for x, y in sides(target) for z in poly),
                "piece outside target")
        xs, ys = zip(*poly)
        boxes.append((min(xs), max(xs), min(ys), max(ys), poly))

    active = []
    for xmin, xmax, ymin, ymax, poly in sorted(boxes):
        active = [box for box in active if box[0] > xmin]
        for _, lo, hi, other in active:
            if ymin < hi and lo < ymax:
                require(separates(poly, other) or separates(other, poly), "overlap")
        active.append((xmax, ymin, ymax, poly))
    require(total == area, "incomplete cover")
    require(count == b * g * g, "count")
    return count

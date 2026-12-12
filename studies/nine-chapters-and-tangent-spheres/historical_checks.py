#!/usr/bin/env python3
"""Two old rules, checked against values this repository prints.

Part A. The Nine Chapters, chapter 9, problem 16: the circle inscribed in a
right triangle has diameter 2ab / (a + b + c). Applied to one triangle of the
incentre drawing (a square of side 2 with both diagonals) the rule returns the
ball diameter 2 sqrt(2) - 2 and the dot position t* = 2 - sqrt(2) that
research/1-mechanics.md starts from.

Part B. The tangent-sphere relation of Descartes, Soddy and Gosset,
(sum of signed curvatures)^2 = n * (sum of squared curvatures) (positive 1/r
for externally tangent balls, negative -1/R for an enclosing ball), for n + 1
mutually externally tangent unit balls and the ball externally tangent in their
hole (all curvatures positive), reduces to
(n + 1)(r + 1)^2 = 2n. For n = 2, 3, 4 it gives the hole/ball ratios printed
in research/2-chemistry.md for the triangle, the tetrahedron and the 5-cell.

Pure Python 3 standard library: int, fractions.Fraction, exact arithmetic in
Q(sqrt 2), integer square roots for certified decimal brackets. No floats, no
bare assert statements, no network. It reads three files of this repository
(two research notes and one certificate) and changes none.

Usage (from anywhere):
    python3 -I -B historical_checks.py                 # same as --check
    python3 -I -B historical_checks.py --check         # recompute, compare with certificate.json byte for byte
    python3 -I -B historical_checks.py --json          # print the canonical certificate
    python3 -I -B historical_checks.py --write         # write certificate.json next to this file
    python3 -I -B historical_checks.py --corrupt NAME  # must-fail control; exits 1
    python3 -I -B historical_checks.py --corrupt list  # names of the controls

Scope: arithmetic only. Who first stated what is in README.md with its
evidence. Every statement here is KNOWN mathematics, re-checked.
"""
from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

SCHEMA = "foundation-0.incentre-lattices.study.nine-chapters-and-tangent-spheres.v1"
CERT_NAME = "certificate.json"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SELF = "studies/nine-chapters-and-tangent-spheres/historical_checks.py"

MECHANICS_NOTE = "research/1-mechanics.md"
CHEMISTRY_NOTE = "research/2-chemistry.md"
RATIO_CERTIFICATE = "results/radius-ratio/certificate.json"

# The text's own example: legs 8 and 15 (so the long side is 17), diameter 6.
EXAMPLE_LEGS = (8, 15)
EXAMPLE_DIAMETER = 6

# The incentre drawing: a square of this side, centred at the origin, cut by both diagonals.
SQUARE_SIDE = 2

# What research/1-mechanics.md states, as text. The check fails if the note stops saying it.
MECHANICS_DOT = "t* = 2 − √2"
MECHANICS_BAR = "2R = 2√2 − 2"

# Rows of the table under Finding 4 of research/2-chemistry.md: (first cell, position inside the hole/ball cell).
SIMPLEX_ROWS = {
    2: ("triangle (2D)", 0),
    3: ("tetrahedron", 0),
    4: ("5-cell / tesseract / 16-cell / 24-cell (4D)", 0),
}
CUBE_ROWS = {
    2: ("square (2D)", 0),
    3: ("cube", 0),
    4: ("5-cell / tesseract / 16-cell / 24-cell (4D)", 1),
}
HOLE_BALL_COLUMN = 3

# Entries of results/radius-ratio/certificate.json, by the start of their name.
CERTIFICATE_SIMPLEX = {3: "tetrahedron -> ", 4: "5-cell -> "}
CERTIFICATE_CUBE = {3: "cube -> ", 4: "tesseract -> "}

PRINTED_PLACES = 4
BRACKET_DIGITS = 40
DIMENSIONS = tuple(range(2, 9))          # the range research/1-mechanics.md verifies
TANGENT_NUMERATOR_FACTOR = 2             # the "2" of (n + 1)(r + 1)^2 = 2n
RELATION_DIMENSION_SHIFT = 0             # the relation uses n itself; a control sets this to 1


class VerificationError(Exception):
    """Raised when any exact check fails."""


def req(cond: bool, label: str) -> None:
    if cond is not True:
        raise VerificationError(label)


def fstr(q: Fraction | int) -> str:
    q = Fraction(q)
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


# ---------------------------------------------------------------------------
# Exact arithmetic
# ---------------------------------------------------------------------------

class Qs2:
    """x + y*sqrt(2) with rational x, y."""

    __slots__ = ("x", "y")

    def __init__(self, x, y=0):
        self.x, self.y = Fraction(x), Fraction(y)

    def __add__(self, o):
        return Qs2(self.x + o.x, self.y + o.y)

    def __sub__(self, o):
        return Qs2(self.x - o.x, self.y - o.y)

    def __mul__(self, o):
        return Qs2(self.x * o.x + 2 * self.y * o.y, self.x * o.y + self.y * o.x)

    def __eq__(self, o):
        return isinstance(o, Qs2) and self.x == o.x and self.y == o.y

    def __hash__(self):
        return hash((self.x, self.y))

    def inverse(self) -> "Qs2":
        norm = self.x * self.x - 2 * self.y * self.y
        req(norm != 0, "inverse of zero in Q(sqrt 2)")
        return Qs2(self.x / norm, -self.y / norm)

    def scale(self, k) -> "Qs2":
        k = Fraction(k)
        return Qs2(self.x * k, self.y * k)

    def pair(self) -> list[str]:
        return [fstr(self.x), fstr(self.y)]

    def bracket(self, digits: int) -> tuple[Fraction, Fraction]:
        """Rational bounds lo <= x + y*sqrt(2) <= hi."""
        lo2, hi2 = sqrt_bracket(Fraction(2), digits)
        if self.y >= 0:
            return self.x + self.y * lo2, self.x + self.y * hi2
        return self.x + self.y * hi2, self.x + self.y * lo2


SQRT2 = Qs2(0, 1)


def sqrt_bracket(q: Fraction, digits: int) -> tuple[Fraction, Fraction]:
    """Rational bounds lo <= sqrt(q) <= hi with hi - lo = 1 / (den * 10^digits)."""
    q = Fraction(q)
    req(q >= 0, "square root of a negative number")
    scale = q.denominator * 10 ** digits
    root = isqrt(q.numerator * q.denominator * 10 ** (2 * digits))
    return Fraction(root, scale), Fraction(root + 1, scale)


def round_half_up(q: Fraction, places: int) -> int:
    """q * 10^places rounded to the nearest whole number, halves upward. Non-negative q only."""
    req(q >= 0, "rounding a negative number")
    scaled = q * 10 ** places
    return (2 * scaled.numerator + scaled.denominator) // (2 * scaled.denominator)


def certain_decimal(lo: Fraction, hi: Fraction, places: int) -> str:
    """The decimal with `places` places that every number in [lo, hi] rounds to."""
    req(lo <= hi, "empty bracket")
    a, b = round_half_up(lo, places), round_half_up(hi, places)
    req(a == b, "bracket straddles a rounding boundary")
    whole, frac = divmod(a, 10 ** places)
    return f"{whole}.{frac:0{places}d}"


def as_decimal(q: Fraction) -> str:
    """The exact decimal of a fraction whose denominator divides a power of ten."""
    q = Fraction(q)
    for places in range(0, 31):
        scaled = q * 10 ** places
        if scaled.denominator == 1:
            sign = "-" if scaled < 0 else ""
            whole, frac = divmod(abs(scaled.numerator), 10 ** places)
            return f"{sign}{whole}.{frac:0{places}d}" if places else f"{sign}{whole}"
    raise VerificationError("not a terminating decimal")


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    size = max(len(a), len(b))
    a = a + [Fraction(0)] * (size - len(a))
    b = b + [Fraction(0)] * (size - len(b))
    return [x - y for x, y in zip(a, b)]


# ---------------------------------------------------------------------------
# Reading this repository's own printed values
# ---------------------------------------------------------------------------

def read_text(relative: str) -> str:
    return (ROOT / relative).read_text(encoding="utf-8")


def table_cell(text: str, first_cell: str, column: int) -> str:
    """The given column of the one table row whose first cell is exactly `first_cell`."""
    rows = []
    for line in text.splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if cells and cells[0] == first_cell:
            rows.append(cells)
    req(len(rows) == 1, f"exactly one table row starts with {first_cell!r}")
    req(len(rows[0]) > column, f"row {first_cell!r} has a column {column}")
    return rows[0][column]


def printed_ratio(text: str, first_cell: str, position: int) -> str:
    parts = [p.strip() for p in table_cell(text, first_cell, HOLE_BALL_COLUMN).split("/")]
    req(len(parts) > position, f"row {first_cell!r} has a value at position {position}")
    return parts[position]


def load_ratio_certificate(text: str) -> dict:
    """Parse the certificate with every decimal read as an exact fraction."""
    data = json.loads(text, parse_float=Fraction, parse_int=int)
    req(isinstance(data, dict) and data.get("result") == "radius-ratio", "this is the radius-ratio certificate")
    return data


def certificate_entry(cert: dict, prefix: str) -> dict:
    found = [e for e in cert["cases_satisfying_theorem"] if str(e.get("name", "")).startswith(prefix)]
    req(len(found) == 1, f"exactly one certificate case starts with {prefix!r}")
    return found[0]


def within(value: Fraction, lo: Fraction, hi: Fraction, tolerance: Fraction) -> bool:
    """True when every number in [lo, hi] is within `tolerance` of `value`."""
    return value - tolerance <= lo and hi <= value + tolerance


# ---------------------------------------------------------------------------
# Part A. Nine Chapters 9.16 and the dot of the incentre drawing
# ---------------------------------------------------------------------------

def inscribed_diameter(a, b, c):
    """The rule as the text gives it: twice the product of the two short sides, over the sum of all three."""
    if isinstance(a, Qs2):
        return (a * b).scale(2) * (a + b + c).inverse()
    return Fraction(2 * a * b, a + b + c)


def primitive_right_triangles(limit: int) -> list[tuple[int, int, int]]:
    out = []
    for m in range(2, limit):
        for n in range(1, m):
            if (m - n) % 2 == 1 and gcd(m, n) == 1:
                out.append((m * m - n * n, 2 * m * n, m * m + n * n))
    return out


def pyramid_wall_distances(n: int, t: Qs2) -> tuple[Qs2, list[Qs2]]:
    """For the pyramid over the facet x1 = h of the cube [-h, h]^n with apex at the centre, and the
    point t*e1 on its axis: the distance to the base, and the distances to the 2(n - 1) walls
    x1 = +xj and x1 = -xj. A wall has normal (e1 -+ ej) of length sqrt(2)."""
    half = Fraction(SQUARE_SIDE, 2)
    point = [t] + [Qs2(0)] * (n - 1)
    base = Qs2(half) - point[0]
    walls = []
    for j in range(1, n):
        for sign in (1, -1):
            dot = point[0] - point[j].scale(sign)          # (e1 - sign*ej) . point
            walls.append(dot * SQRT2.inverse())
    return base, walls


def part_a(mechanics: str, chemistry: str) -> dict:
    a, b = EXAMPLE_LEGS
    c = isqrt(a * a + b * b)
    req(c * c == a * a + b * b, "the example is a right triangle with whole sides")
    req(inscribed_diameter(a, b, c) == EXAMPLE_DIAMETER, "the text's example: legs 8 and 15 give diameter 6")

    triangles = primitive_right_triangles(40)
    for x, y, z in triangles:
        req(inscribed_diameter(x, y, z) == x + y - z, "2ab/(a+b+c) equals a + b - c on a right triangle")

    # One triangle of the drawing: right angle at the centre O, hypotenuse on the side x = h.
    half = Fraction(SQUARE_SIDE, 2)
    leg = SQRT2.scale(half)                    # centre to corner
    hyp = Qs2(SQUARE_SIDE)
    req(leg * leg + leg * leg == hyp * hyp, "the drawing's triangle is a right triangle")
    diameter = inscribed_diameter(leg, leg, hyp)
    radius = diameter.scale(Fraction(1, 2))
    req(diameter == leg + leg - hyp, "both forms of the rule agree on the drawing's triangle")

    # Where the centre of that circle sits, without using symmetry: the weighted mean of the corners,
    # each weighted by the length of the opposite side. Corners O = (0, 0), A = (h, -h), B = (h, h).
    weight = (leg + leg + hyp).inverse()
    centre_x = (leg.scale(half) + leg.scale(half)) * weight
    centre_y = (leg.scale(-half) + leg.scale(half)) * weight
    req(centre_y == Qs2(0), "the incentre lies on the axis")
    t_star = centre_x
    req(Qs2(half) - t_star == radius, "the incentre is one radius from the hypotenuse")
    req(t_star * SQRT2.inverse() == radius, "the incentre is one radius from each diagonal")

    expected_t = Qs2(2, -1).scale(half)
    expected_r = Qs2(-1, 1).scale(half)
    req(t_star == expected_t, "the dot is at (2 - sqrt 2) times the half side")
    req(radius == expected_r, "the inscribed radius is (sqrt 2 - 1) times the half side")

    # The same point in the pyramid over a facet of the n-cube: the 2D rule fixes it in every dimension.
    pyramid_walls = {}
    for n in DIMENSIONS:
        base, walls = pyramid_wall_distances(n, t_star)
        req(len(walls) == 2 * (n - 1), "a facet of the n-cube has 2(n - 1) ridges")
        req(base == radius and all(w == radius for w in walls),
            f"in dimension {n} the point t* is one radius from the base and from every wall")
        pyramid_walls[str(n)] = len(walls)
    req((Qs2(1) + SQRT2.inverse()) * Qs2(2, -1) == Qs2(1), "t = 2 - sqrt 2 is the one solution of 1 - t = t / sqrt 2")

    # What the repository prints. These hold for the repository's setup, a square of side 2.
    req(MECHANICS_DOT in mechanics, f"{MECHANICS_NOTE} states {MECHANICS_DOT}")
    req(MECHANICS_BAR in mechanics, f"{MECHANICS_NOTE} states {MECHANICS_BAR}")
    req(t_star == Qs2(2, -1), "the rule returns the repository's t* = 2 - sqrt 2")
    req(diameter == Qs2(-2, 2), "the rule's diameter is the repository's bar length 2 sqrt 2 - 2")

    # The hole between the balls of one square: its radius over the ball radius.
    hole = t_star - radius
    req(hole == radius * radius, "the hole radius is the square of the ball radius")
    lo, hi = radius.bracket(BRACKET_DIGITS)
    printed = {}
    for n, (first_cell, position) in CUBE_ROWS.items():
        value = printed_ratio(chemistry, first_cell, position)
        req(value == certain_decimal(lo, hi, PRINTED_PLACES),
            f"{CHEMISTRY_NOTE} prints sqrt 2 - 1 to four places in the row {first_cell!r}")
        printed[str(n)] = value

    return {
        "source": "Nine Chapters on the Mathematical Art, chapter 9, problem 16",
        "rule": "diameter = 2ab / (a + b + c)",
        "example_legs": list(EXAMPLE_LEGS),
        "example_diameter": EXAMPLE_DIAMETER,
        "right_triangles_where_the_rule_equals_a_plus_b_minus_c": len(triangles),
        "drawing_square_side": SQUARE_SIDE,
        "drawing_inscribed_diameter_qs2": diameter.pair(),
        "drawing_inscribed_radius_qs2": radius.pair(),
        "drawing_dot_position_qs2": t_star.pair(),
        "walls_checked_per_dimension": pyramid_walls,
        "repository_statements_found": {MECHANICS_NOTE: ["t* = 2 - sqrt 2", "2R = 2 sqrt 2 - 2"]},
        "hole_over_ball_equals_ball_radius": True,
        "hole_over_ball_printed_in_chemistry_note": printed,
        "label": "KNOWN",
    }


# ---------------------------------------------------------------------------
# Part B. Touching balls: the simplex rows of the radius-ratio table
# ---------------------------------------------------------------------------

def simplex_circumradius_squared(n: int) -> Fraction:
    """n + 1 unit balls that all touch: centres sqrt(2)*e_i in R^(n+1). Returns the squared distance
    from their centroid to each centre, after checking that every pair of centres is 2 apart."""
    size = n + 1
    centres = [[Fraction(int(i == j)) for j in range(size)] for i in range(size)]     # in units of sqrt 2
    centroid = [Fraction(1, size)] * size
    for i in range(size):
        for j in range(i + 1, size):
            gap = sum((centres[i][k] - centres[j][k]) ** 2 for k in range(size))
            req(2 * gap == 4, "every two unit balls touch")
    radii = {2 * sum((centres[i][k] - centroid[k]) ** 2 for k in range(size)) for i in range(size)}
    req(len(radii) == 1, "the centroid is equally far from every centre")
    return radii.pop()


def cross_polytope_ratio_squared(n: int) -> Fraction:
    """The dots of one n-cube sit at +-t e_i: a cross-polytope. Returns (2D/e)^2 for edge e and
    circumradius D, which is (hole/ball + 1)^2."""
    points = []
    for i in range(n):
        for sign in (1, -1):
            points.append([Fraction(sign * int(i == k)) for k in range(n)])
    edges = set()
    for i, p in enumerate(points):
        for q in points[i + 1:]:
            if any(a + b != 0 for a, b in zip(p, q)):                 # not the antipode
                edges.add(sum((a - b) ** 2 for a, b in zip(p, q)))
    req(len(edges) == 1, "all edges of the cross-polytope are equal")
    return 4 * Fraction(1) / edges.pop()


def tangent_relation_defect(n: int) -> list[Fraction]:
    """n + 1 balls of curvature 1 and one of curvature 1/r. Returns the coefficients, lowest power
    first, of r^2 * ((sum of curvatures)^2 - n * (sum of squared curvatures))."""
    total = [Fraction(1), Fraction(n + 1)]                             # r * (n + 1 + 1/r)
    k = n + RELATION_DIMENSION_SHIFT
    squares = [Fraction(k), Fraction(0), Fraction(k * (n + 1))]         # r^2 * n * (n + 1 + 1/r^2)
    return poly_sub(poly_mul(total, total), squares)


def reduced_form(n: int) -> list[Fraction]:
    """Coefficients of (n + 1)(r + 1)^2 - 2n."""
    square = poly_mul([Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)])
    return poly_sub([Fraction(n + 1) * x for x in square], [Fraction(TANGENT_NUMERATOR_FACTOR * n)])


def first_dimension_at_least(threshold: Fraction) -> int:
    """Smallest n with sqrt(2n / (n + 1)) - 1 >= threshold, from 2 - 2/(n + 1) >= (threshold + 1)^2."""
    gap = 2 - (threshold + 1) ** 2
    req(gap > 0, "the threshold is below sqrt 2 - 1")
    bound = Fraction(2) / gap                                          # need n + 1 >= bound
    return -(-bound.numerator // bound.denominator) - 1


def part_b(chemistry: str, ratio_certificate: dict) -> dict:
    tolerance = Fraction(ratio_certificate["tolerance"])
    req(0 < tolerance < Fraction(1, 10 ** PRINTED_PLACES), "the certificate's tolerance is finer than four places")

    limit_lo, limit_hi = Qs2(-1, 1).bracket(BRACKET_DIGITS)             # sqrt 2 - 1
    rows = {}
    previous = None
    for n in range(2, 13):
        d2 = simplex_circumradius_squared(n)
        req((n + 1) * d2 == TANGENT_NUMERATOR_FACTOR * n, "(n + 1) D^2 = 2n from the coordinates")
        req(tangent_relation_defect(n) == reduced_form(n),
            "the tangent-sphere relation, cleared of fractions, is (n + 1)(r + 1)^2 - 2n")
        req(d2 == 2 - Fraction(2, n + 1) and d2 < 2, "(r + 1)^2 = 2 - 2/(n + 1), below 2")
        req(previous is None or d2 > previous, "the ratio grows with the dimension")
        previous = d2
        lo, hi = sqrt_bracket(d2, BRACKET_DIGITS)
        lo, hi = lo - 1, hi - 1                                        # the hole radius r = D - 1
        req(hi < limit_lo, "the simplex ratio stays below sqrt 2 - 1")
        rows[n] = (d2, lo, hi)

    printed = {}
    for n, (first_cell, position) in SIMPLEX_ROWS.items():
        _, lo, hi = rows[n]
        value = printed_ratio(chemistry, first_cell, position)
        req(value == certain_decimal(lo, hi, PRINTED_PLACES),
            f"{CHEMISTRY_NOTE} prints the tangent-sphere value in the row {first_cell!r}")
        printed[str(n)] = value

    certified = {}
    for n, prefix in CERTIFICATE_SIMPLEX.items():
        _, lo, hi = rows[n]
        entry = certificate_entry(ratio_certificate, prefix)
        req(entry["dim"] == n and entry["facets"] == n + 1, f"{prefix!r} is the simplex in dimension {n}")
        for key in ("hole_over_ball", "classical_radius_ratio"):
            req(within(Fraction(entry[key]), lo, hi, tolerance),
                f"{RATIO_CERTIFICATE} {key} for {prefix!r} is within its own tolerance of the tangent-sphere value")
        certified[str(n)] = as_decimal(entry["hole_over_ball"])

    cube = {}
    for n in DIMENSIONS:
        req(cross_polytope_ratio_squared(n) == 2, "(hole/ball + 1)^2 = 2 for the dots of the n-cube")
    for n, prefix in CERTIFICATE_CUBE.items():
        entry = certificate_entry(ratio_certificate, prefix)
        req(entry["dim"] == n and entry["facets"] == 2 * n, f"{prefix!r} is the cube in dimension {n}")
        req(within(Fraction(entry["hole_over_ball"]), limit_lo, limit_hi, tolerance),
            f"{RATIO_CERTIFICATE} hole_over_ball for {prefix!r} is within its own tolerance of sqrt 2 - 1")
        cube[str(n)] = as_decimal(entry["hole_over_ball"])

    # Where the simplex value first prints as the cube's 0.4142.
    limit_printed = certain_decimal(limit_lo, limit_hi, PRINTED_PLACES)
    threshold = Fraction(int(limit_printed.replace(".", "")) * 2 - 1, 2 * 10 ** PRINTED_PLACES)
    first = first_dimension_at_least(threshold)
    for n, expect in ((first - 1, False), (first, True)):
        lo, hi = sqrt_bracket(2 - Fraction(2, n + 1), BRACKET_DIGITS)
        req((lo - 1 >= threshold) is expect and (hi - 1 >= threshold) is expect,
            "the first dimension that prints as the cube's value is where the bound says")

    return {
        "relation": "(sum of signed curvatures)^2 = n * (sum of squared curvatures), n + 2 mutually tangent balls in n dimensions (positive 1/r for external tangency, negative -1/R for an enclosing ball)",
        "reduced_form": "(n + 1)(r + 1)^2 = 2n for n + 1 mutually externally tangent unit balls and the ball of radius r externally tangent in their hole (all curvatures positive)",
        "dimensions_checked": [2, 12],
        "r_plus_1_squared": {str(n): fstr(d2) for n, (d2, _, _) in rows.items()},
        "printed_in_chemistry_note": printed,
        "stored_in_radius_ratio_certificate": certified,
        "certificate_tolerance": as_decimal(tolerance),
        "limit": "sqrt 2 - 1, approached from below and never reached",
        "limit_to_four_places": limit_printed,
        "cube_family_stored_in_radius_ratio_certificate": cube,
        "cube_family_dimensions_checked": [DIMENSIONS[0], DIMENSIONS[-1]],
        "first_dimension_where_the_simplex_value_prints_as_the_limit": first,
        "label": "KNOWN",
    }


# ---------------------------------------------------------------------------
# Certificate
# ---------------------------------------------------------------------------

def canonical(obj) -> bytes:
    return (json.dumps(obj, sort_keys=True, ensure_ascii=True, separators=(",", ":")) + "\n").encode("ascii")


def no_floats(obj) -> None:
    if isinstance(obj, float):
        raise VerificationError("float in certificate")
    if isinstance(obj, dict):
        for k, v in obj.items():
            req(isinstance(k, str), "certificate keys are strings")
            no_floats(v)
    elif isinstance(obj, (list, tuple)):
        for v in obj:
            no_floats(v)


def build_certificate() -> dict:
    mechanics = read_text(MECHANICS_NOTE)
    chemistry = read_text(CHEMISTRY_NOTE)
    ratio_certificate = load_ratio_certificate(read_text(RATIO_CERTIFICATE))
    payload = {
        "schema": SCHEMA,
        "arithmetic": "python int and fractions.Fraction only",
        "label": "KNOWN mathematics, re-checked; nothing here is claimed as new",
        "attributions_checked_by_this_program": False,
        "repository_files_read": [MECHANICS_NOTE, CHEMISTRY_NOTE, RATIO_CERTIFICATE],
        "inputs": {SELF: hashlib.sha256(Path(__file__).resolve().read_bytes()).hexdigest()},
        "part_a_nine_chapters": part_a(mechanics, chemistry),
        "part_b_tangent_spheres": part_b(chemistry, ratio_certificate),
    }
    no_floats(payload)
    return {"payload": payload, "payload_sha256": hashlib.sha256(canonical(payload)).hexdigest()}


# ---------------------------------------------------------------------------
# Must-fail controls: each changes one input, and the run must then fail.
# ---------------------------------------------------------------------------

def _set(name: str, value) -> None:
    globals()[name] = value


CORRUPTIONS = {
    "example-answer": lambda: _set("EXAMPLE_DIAMETER", 7),
    "example-legs": lambda: _set("EXAMPLE_LEGS", (8, 14)),
    "square-side": lambda: _set("SQUARE_SIDE", 3),
    "dot-statement": lambda: _set("MECHANICS_DOT", "t* = 2 − √3"),
    "bar-statement": lambda: _set("MECHANICS_BAR", "2R = 2√2 − 1"),
    "tangent-factor": lambda: _set("TANGENT_NUMERATOR_FACTOR", 3),
    "relation-dimension": lambda: _set("RELATION_DIMENSION_SHIFT", 1),
    "simplex-rows-shifted": lambda: _set("SIMPLEX_ROWS", {3: SIMPLEX_ROWS[2], 4: SIMPLEX_ROWS[3], 2: SIMPLEX_ROWS[4]}),
    "cube-row-is-a-simplex-row": lambda: _set("CUBE_ROWS", {2: SIMPLEX_ROWS[2], 3: CUBE_ROWS[3], 4: CUBE_ROWS[4]}),
    "certificate-entry-swapped": lambda: _set("CERTIFICATE_SIMPLEX", {3: "5-cell -> ", 4: "tetrahedron -> "}),
    "printed-places": lambda: _set("PRINTED_PLACES", 5),
}


def main(argv: list[str]) -> int:
    args = argv[1:]
    usage = "usage: historical_checks.py [--check | --json | --write | --corrupt NAME]\n"
    corrupt = None
    if len(args) == 2 and args[0] == "--corrupt":
        if args[1] == "list":
            sys.stdout.write("\n".join(sorted(CORRUPTIONS)) + "\n")
            return 0
        if args[1] not in CORRUPTIONS:
            sys.stderr.write(usage)
            return 2
        corrupt, mode = args[1], "--corrupt"
    elif len(args) == 0:
        mode = "--check"
    elif len(args) == 1 and args[0] in ("--check", "--json", "--write"):
        mode = args[0]
    else:
        sys.stderr.write(usage)
        return 2
    path = HERE / CERT_NAME
    saved = dict(globals())
    try:
        if corrupt is not None:
            CORRUPTIONS[corrupt]()
        cert = build_certificate()
        data = canonical(cert)
        if corrupt is not None:
            sys.stdout.write(f"CONTROL NOT REJECTED corrupt={corrupt}: the changed input still passed\n")
            return 3
        if mode == "--json":
            sys.stdout.write(data.decode("ascii"))
            return 0
        if mode == "--write":
            path.write_bytes(data)
            sys.stdout.write(f"WROTE {CERT_NAME} payload_sha256={cert['payload_sha256']}\n")
            return 0
        if path.read_bytes() != data:
            raise VerificationError("committed certificate differs from recomputation")
    except (VerificationError, OSError, ValueError, KeyError, TypeError, ArithmeticError) as exc:
        tag = f" corrupt={corrupt}" if corrupt is not None else ""
        sys.stderr.write(f"FAIL HISTORICAL_CHECKS{tag} error={type(exc).__name__}: {exc}\n")
        return 1
    finally:
        if corrupt is not None:
            for key in ("EXAMPLE_DIAMETER", "EXAMPLE_LEGS", "SQUARE_SIDE", "MECHANICS_DOT", "MECHANICS_BAR",
                        "TANGENT_NUMERATOR_FACTOR", "RELATION_DIMENSION_SHIFT", "SIMPLEX_ROWS", "CUBE_ROWS",
                        "CERTIFICATE_SIMPLEX", "PRINTED_PLACES"):
                globals()[key] = saved[key]
    sys.stdout.write(f"PASS HISTORICAL_CHECKS parts=2 payload_sha256={cert['payload_sha256']}\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

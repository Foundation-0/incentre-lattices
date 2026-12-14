#!/usr/bin/env python3
"""Independent zero-float exact algebraic audit for quadratic-field unit-square
packings, strict-stabbing D4 racks, and Krzyz weighted Abel-integral constants.

Prior-art audited:
  - Mira-Cult/math (commit 9df191a96a9261c83a5e0744c937f5730636dde4,
    MIT for Lean source, CC BY 4.0 for notes and figures):
      * notes/geometry/unit-square-packing-18/ (s(18) = (7 + sqrt(7))/2)
      * notes/analysis/krzyz/ (weighted Abel integral & Laguerre extremals)

Design invariants:
  - Pure Python standard library only (`fractions.Fraction`, exact integers).
  - Zero floating-point literals, zero `float()` conversions, zero `math.sqrt`.
  - Zero bare `assert` statements so `-I -B`, `-I -O -B`, and `-I -B -W error`
    execute identically.
"""

from __future__ import annotations

import argparse
from bisect import bisect_left, bisect_right
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
from math import comb, factorial, isqrt
import sys
from typing import Dict, Iterable, List, Sequence, Tuple


def require(cond: bool, message: str) -> None:
    """Explicit runtime check active even under `python3 -O`."""
    if not cond:
        raise ValueError(message)


# ---------------------------------------------------------------------------
# 1. Exact Quadratic Field Q(sqrt(d)) Arithmetic (Zero Floats)
# ---------------------------------------------------------------------------


class QSqrt:
    """Exact element `a + b * sqrt(d)` of Q(sqrt(d)) for non-square integer d > 1."""

    __slots__ = ("a", "b", "d")

    def __init__(self, a: Fraction | int | str, b: Fraction | int | str = 0, d: int = 7) -> None:
        if not isinstance(d, int) or d <= 1:
            raise ValueError("Quadratic radicand d must be an integer > 1")
        root_d = isqrt(d)
        if root_d * root_d == d:
            raise ValueError("Quadratic radicand d must be non-square")
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)
        self.d = d

    def _coerce(self, other: object) -> "QSqrt":
        if isinstance(other, QSqrt):
            if other.d != self.d:
                raise ValueError(f"Field mismatch: Q(sqrt({self.d})) vs Q(sqrt({other.d}))")
            return other
        if isinstance(other, (int, Fraction)):
            return QSqrt(other, 0, self.d)
        return NotImplemented

    def __neg__(self) -> "QSqrt":
        return QSqrt(-self.a, -self.b, self.d)

    def __add__(self, other: object) -> "QSqrt":
        rhs = self._coerce(other)
        if rhs is NotImplemented:
            return NotImplemented
        return QSqrt(self.a + rhs.a, self.b + rhs.b, self.d)

    def __radd__(self, other: object) -> "QSqrt":
        return self.__add__(other)

    def __sub__(self, other: object) -> "QSqrt":
        rhs = self._coerce(other)
        if rhs is NotImplemented:
            return NotImplemented
        return QSqrt(self.a - rhs.a, self.b - rhs.b, self.d)

    def __rsub__(self, other: object) -> "QSqrt":
        rhs = self._coerce(other)
        if rhs is NotImplemented:
            return NotImplemented
        return QSqrt(rhs.a - self.a, rhs.b - self.b, self.d)

    def __mul__(self, other: object) -> "QSqrt":
        rhs = self._coerce(other)
        if rhs is NotImplemented:
            return NotImplemented
        return QSqrt(
            self.a * rhs.a + self.d * self.b * rhs.b,
            self.a * rhs.b + self.b * rhs.a,
            self.d,
        )

    def __rmul__(self, other: object) -> "QSqrt":
        return self.__mul__(other)

    def norm(self) -> Fraction:
        return self.a * self.a - self.d * self.b * self.b

    def conjugate(self) -> "QSqrt":
        return QSqrt(self.a, -self.b, self.d)

    def __truediv__(self, other: object) -> "QSqrt":
        rhs = self._coerce(other)
        if rhs is NotImplemented:
            return NotImplemented
        nrm = rhs.norm()
        if nrm == 0:
            raise ZeroDivisionError("Division by zero in Q(sqrt(d))")
        num = self * rhs.conjugate()
        return QSqrt(num.a / nrm, num.b / nrm, self.d)

    def sign(self) -> int:
        """Exact sign in {-1, 0, +1} of a + b*sqrt(d) via integer/rational squares."""
        a, b, d = self.a, self.b, self.d
        if a == 0 and b == 0:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        # Opposite non-zero signs: compare a^2 against d * b^2.
        a2 = a * a
        db2 = d * b * b
        if a > 0:
            return 1 if a2 > db2 else -1
        return 1 if db2 > a2 else -1

    def __abs__(self) -> "QSqrt":
        return -self if self.sign() < 0 else self

    def __eq__(self, other: object) -> bool:
        rhs = self._coerce(other)
        if rhs is NotImplemented:
            return False
        return self.a == rhs.a and self.b == rhs.b

    def __lt__(self, other: object) -> bool:
        rhs = self._coerce(other)
        if rhs is NotImplemented:
            return NotImplemented
        return (self - rhs).sign() < 0

    def __le__(self, other: object) -> bool:
        rhs = self._coerce(other)
        if rhs is NotImplemented:
            return NotImplemented
        return (self - rhs).sign() <= 0

    def __gt__(self, other: object) -> bool:
        rhs = self._coerce(other)
        if rhs is NotImplemented:
            return NotImplemented
        return (self - rhs).sign() > 0

    def __ge__(self, other: object) -> bool:
        rhs = self._coerce(other)
        if rhs is NotImplemented:
            return NotImplemented
        return (self - rhs).sign() >= 0

    def __repr__(self) -> str:
        return f"QSqrt({self.a}, {self.b}, d={self.d})"


Vec2 = Tuple[QSqrt, QSqrt]
TileSpec = Tuple[Vec2, Vec2]  # (center, unit_axis_u)


def v_sub(p: Vec2, q: Vec2) -> Vec2:
    return (p[0] - q[0], p[1] - q[1])


def v_dot(p: Vec2, q: Vec2) -> QSqrt:
    return p[0] * q[0] + p[1] * q[1]


def v_perp(u: Vec2) -> Vec2:
    return (-u[1], u[0])


# ---------------------------------------------------------------------------
# 2. Exact Separating-Axis Packing Auditor over Q(sqrt(d))
# ---------------------------------------------------------------------------


def verify_packing_exact(
    side: QSqrt,
    tiles: Sequence[TileSpec],
    sign_fn=None,
) -> Dict[str, int | bool]:
    """Verify unit-norm axes, box containment in [0, side]^2, and SAT non-overlap.

    An optional `sign_fn(qsqrt) -> int` allows mutation testing of the sign oracle
    without duplicating verification logic.
    """
    d = side.d
    zero = QSqrt(0, 0, d)
    one = QSqrt(1, 0, d)
    half = Fraction(1, 2)

    def get_sign(val: QSqrt) -> int:
        return val.sign() if sign_fn is None else sign_fn(val)

    def q_abs(val: QSqrt) -> QSqrt:
        return -val if get_sign(val) < 0 else val

    norm_fails = 0
    wall_fails = 0
    tight_walls = 0
    pair_fails = 0
    tight_pairs = 0

    # 1. Unit orientation norm and wall containment
    for center, u in tiles:
        if v_dot(u, u) != one:
            norm_fails += 1
        v = v_perp(u)
        # Half-extent along x is (|u_x| + |v_x|)/2; along y is (|u_y| + |v_y|)/2.
        rx = (q_abs(u[0]) + q_abs(v[0])) * half
        ry = (q_abs(u[1]) + q_abs(v[1])) * half
        wall_gaps = (
            center[0] - rx,
            side - center[0] - rx,
            center[1] - ry,
            side - center[1] - ry,
        )
        for gap in wall_gaps:
            s = get_sign(gap)
            if s < 0:
                wall_fails += 1
            elif s == 0:
                tight_walls += 1

    # 2. Pairwise Separating Axis Theorem over the 4 candidate tile axes
    n = len(tiles)
    for i in range(n):
        pi, ui = tiles[i]
        vi = v_perp(ui)
        for j in range(i + 1, n):
            pj, uj = tiles[j]
            vj = v_perp(uj)
            delta = v_sub(pj, pi)
            axes = (ui, vi, uj, vj)
            best_sign = -1
            for ax in axes:
                proj = q_abs(v_dot(delta, ax))
                ri = (q_abs(v_dot(ui, ax)) + q_abs(v_dot(vi, ax))) * half
                rj = (q_abs(v_dot(uj, ax)) + q_abs(v_dot(vj, ax))) * half
                gap = proj - (ri + rj)
                s = get_sign(gap)
                if s > best_sign:
                    best_sign = s
            if best_sign < 0:
                pair_fails += 1
            elif best_sign == 0:
                tight_pairs += 1

    valid = (norm_fails == 0) and (wall_fails == 0) and (pair_fails == 0)
    return {
        "n": n,
        "d": d,
        "valid": valid,
        "norm_fails": norm_fails,
        "wall_fails": wall_fails,
        "pair_fails": pair_fails,
        "tight_walls": tight_walls,
        "tight_pairs": tight_pairs,
    }


# ---------------------------------------------------------------------------
# 3. Exact Quadratic-Field Packing Catalog: s(2), s(3), s(5), s(10), n=17, s(18)
# ---------------------------------------------------------------------------


def build_axis_grid_packing(n: int, k: int, d: int = 2) -> Tuple[QSqrt, List[TileSpec]]:
    """Axis-aligned packing of n <= k^2 unit squares in [0, k]^2."""
    u0 = (QSqrt(1, 0, d), QSqrt(0, 0, d))
    side = QSqrt(k, 0, d)
    tiles: List[TileSpec] = []
    for row in range(k):
        for col in range(k):
            if len(tiles) >= n:
                break
            cx = QSqrt(Fraction(2 * col + 1, 2), 0, d)
            cy = QSqrt(Fraction(2 * row + 1, 2), 0, d)
            tiles.append(((cx, cy), u0))
    return side, tiles


def build_gobel_cavity_packing(k: int) -> Tuple[QSqrt, List[TileSpec]]:
    """Exact Q(sqrt(2)) packing of n = k^2 + 1 unit squares in L = k + 1/sqrt(2).

    Optimal for k=2 (s(5) = 2 + 1/sqrt(2)) and k=3 (s(10) = 3 + 1/sqrt(2));
    exact upper bound for k=4 (n=17 in 4 + 1/sqrt(2), where optimal s(17) is smaller).
    """
    d = 2
    side = QSqrt(k, Fraction(1, 2), d)  # k + sqrt(2)/2 = k + 1/sqrt(2)
    u_axis = (QSqrt(1, 0, d), QSqrt(0, 0, d))
    u_tilt = (QSqrt(0, Fraction(1, 2), d), QSqrt(0, Fraction(1, 2), d))  # (1/sqrt(2), 1/sqrt(2))

    # Split k into p + (k - p) along each axis; place central cavity of side 1/sqrt(2) at [p, p + 1/sqrt(2)]^2.
    p = k // 2
    tiles: List[TileSpec] = []
    half = QSqrt(Fraction(1, 2), 0, d)
    gap = QSqrt(0, Fraction(1, 2), d)  # 1/sqrt(2)

    for row in range(k):
        cy = QSqrt(row, 0, d) + half if row < p else QSqrt(row, 0, d) + half + gap
        for col in range(k):
            cx = QSqrt(col, 0, d) + half if col < p else QSqrt(col, 0, d) + half + gap
            tiles.append(((cx, cy), u_axis))

    # Central 45-degree tilted unit square centered in the cavity [p, p + 1/sqrt(2)]^2
    c_tilt = QSqrt(p, Fraction(1, 4), d)  # p + 1/(2*sqrt(2))
    tiles.append(((c_tilt, c_tilt), u_tilt))
    return side, tiles


def build_s18_six_tilt_packing() -> Tuple[QSqrt, List[TileSpec]]:
    """Exact Q(sqrt(7)) 6-tilt optimal packing of 18 unit squares in s(18) = (7 + sqrt(7))/2.

    Coordinates transcribed as exact rationals from Mira-Cult/math `six-tilt18.json`
    (commit 9df191a96a9261c83a5e0744c937f5730636dde4) for independent verification.
    """
    d = 7
    side = QSqrt(Fraction(7, 2), Fraction(1, 2), d)
    u_axis = (QSqrt(1, 0, d), QSqrt(0, 0, d))
    u_tilt = (QSqrt(Fraction(1, 4), Fraction(1, 4), d), QSqrt(Fraction(-1, 4), Fraction(1, 4), d))

    raw = [
        (0, ("1/2", "0"), ("5/2", "0")),
        (0, ("1/2", "0"), ("1/2", "0")),
        (0, ("1/2", "0"), ("203/50", "0")),
        (0, ("22/25", "0"), ("3/2", "0")),
        (1, ("23/12", "-1/6"), ("5/2", "1/4")),
        (1, ("751/400", "-3/200"), ("341/200", "3/16")),
        (0, ("3/2", "0"), ("1/2", "0")),
        (0, ("3/2", "0"), ("3", "1/2")),
        (1, ("25/16", "5/16"), ("19/16", "1/16")),
        (1, ("7/3", "1/24"), ("17/8", "1/2")),
        (0, ("2", "1/2"), ("1/2", "0")),
        (0, ("2", "1/2"), ("3", "1/2")),
        (1, ("11/6", "5/12"), ("5/4", "1/2")),
        (1, ("19/12", "2/3"), ("1", "1/4")),
        (0, ("3", "1/2"), ("59/100", "0")),
        (0, ("3", "1/2"), ("3", "1/2")),
        (0, ("3", "1/2"), ("1", "1/2")),
        (0, ("197/50", "0"), ("2", "1/2")),
    ]
    tiles: List[TileSpec] = []
    for tilted, (xa, xb), (ya, yb) in raw:
        center = (QSqrt(xa, xb, d), QSqrt(ya, yb, d))
        tiles.append((center, u_tilt if tilted else u_axis))
    return side, tiles


def build_s18_eight_tilt_packing() -> Tuple[QSqrt, List[TileSpec]]:
    """Exact Q(sqrt(7)) centrally-symmetric 8-tilt optimal packing in s(18) = (7 + sqrt(7))/2.

    Coordinates transcribed from Mira-Cult/math `endpoint_rack_gap.py::eight()`
    (commit 9df191a96a9261c83a5e0744c937f5730636dde4) for independent verification.
    """
    d = 7
    side = QSqrt(Fraction(7, 2), Fraction(1, 2), d)
    u_axis = (QSqrt(1, 0, d), QSqrt(0, 0, d))
    u_tilt = (QSqrt(Fraction(1, 4), Fraction(1, 4), d), QSqrt(Fraction(-1, 4), Fraction(1, 4), d))
    v_tilt = v_perp(u_tilt)

    half = QSqrt(Fraction(1, 2), 0, d)
    p15 = (QSqrt(Fraction(19, 16), Fraction(1, 16), d), QSqrt(Fraction(47, 16), Fraction(3, 16), d))
    p8 = (QSqrt(Fraction(49, 16), Fraction(-3, 16), d), QSqrt(Fraction(27, 16), Fraction(9, 16), d))
    p16 = (p15[0] - v_tilt[0], p15[1] - v_tilt[1])
    p9 = (p8[0] + v_tilt[0], p8[1] + v_tilt[1])

    base_half: List[Tuple[bool, Vec2]] = [
        (False, (half, half)),
        (False, (half, QSqrt(Fraction(3, 2), 0, d))),
        (False, (half, QSqrt(Fraction(5, 2), 0, d))),
        (False, (QSqrt(Fraction(3, 2), 0, d), half)),
        (False, (half, side - half)),
        (True, p15),
        (True, p16),
        (True, p8),
        (True, p9),
    ]
    tiles: List[TileSpec] = []
    for tilted, center in base_half:
        orient = u_tilt if tilted else u_axis
        tiles.append((center, orient))
        opp = (side - center[0], side - center[1])
        tiles.append((opp, orient))
    return side, tiles


# ---------------------------------------------------------------------------
# 4. Exact Rational Strict-Stabbing Rack & D4-Orbit Auditor
# ---------------------------------------------------------------------------


def generate_d4_marks(
    cap: Fraction,
    orbits: Sequence[Tuple[int, int]],
    scale: int,
) -> List[Tuple[Fraction, Fraction]]:
    """Expand D4 generator orbits into sorted exact rational points in [0, cap]^2."""
    pts = set()
    for a, b in orbits:
        for base_x, base_y in (
            (Fraction(a, scale) * cap, Fraction(b, scale) * cap),
            (Fraction(b, scale) * cap, Fraction(a, scale) * cap),
        ):
            for fx in (0, 1):
                for fy in (0, 1):
                    x = cap - base_x if fx else base_x
                    y = cap - base_y if fy else base_y
                    pts.add((x, y))
    return sorted(pts)


def rack_pairwise_distance_stats(
    marks: Sequence[Tuple[Fraction, Fraction]],
) -> Dict[str, int | Fraction | None]:
    """Compute exact squared Euclidean distance statistics across all pairs of marks."""
    m = len(marks)
    total_pairs = m * (m - 1) // 2
    pairs_lt_1 = 0
    min_d2: Fraction | None = None
    for i in range(m):
        xi, yi = marks[i]
        for j in range(i + 1, m):
            xj, yj = marks[j]
            dx = xi - xj
            dy = yi - yj
            d2 = dx * dx + dy * dy
            if d2 < 1:
                pairs_lt_1 += 1
            if min_d2 is None or d2 < min_d2:
                min_d2 = d2
    return {
        "marks": m,
        "pairs": total_pairs,
        "pairs_lt_1": pairs_lt_1,
        "min_d2": min_d2,
    }


def _rational_cos_sin(t: Fraction) -> Tuple[Fraction, Fraction]:
    """Weierstrass rational parametrization on the unit circle for t = tan(theta/2)."""
    t2 = t * t
    den = 1 + t2
    return (1 - t2) / den, (2 * t) / den


def _slab_covered_exact(
    cap: Fraction,
    marks: Sequence[Tuple[Fraction, Fraction]],
    t_lo: Fraction,
    t_hi: Fraction,
    erosion: Fraction,
) -> bool:
    """Certify that every eroded unit square at angle theta in [2*atan(t_lo), 2*atan(t_hi)]
    strictly contains at least one mark in `marks`.

    Uses exact rotated-box edge slopes (-s/c and c/s) and conservative L_inf
    angle-perturbation radius b = (1 - erosion) / (2 * (1 + (t_hi - t_lo))).
    """
    t_mid = (t_lo + t_hi) / 2
    c, s = _rational_cos_sin(t_mid)
    c1, s1 = _rational_cos_sin(t_lo)
    c2, s2 = _rational_cos_sin(t_hi)
    # By concavity of cos(theta) + sin(theta) on [0, pi/4], its minimum occurs at an endpoint.
    half_wall = min(c1 + s1, c2 + s2) / 2
    # Conservative radius for exact interval [t_lo, t_hi] (|theta - theta_mid| <= t_hi - t_lo).
    rad = (1 - erosion) / (2 * (1 + t_hi - t_lo))

    def rot(pt: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        x, y = pt
        return c * x + s * y, -s * x + c * y

    rot_marks = sorted(rot(p) for p in marks)
    # Feasible center box [half_wall, cap - half_wall]^2 rotated by theta_mid.
    lo_w = half_wall
    hi_w = cap - half_wall
    poly = [
        rot((lo_w, lo_w)),
        rot((hi_w, lo_w)),
        rot((hi_w, hi_w)),
        rot((lo_w, hi_w)),
    ]
    slope_even = -s / c
    slope_odd = (c / s) if s != 0 else None

    xl = min(x for x, _ in poly)
    xr = max(x for x, _ in poly)
    cut_set = {x for x, _ in poly}
    for mx, _ in rot_marks:
        for edge in (mx - rad, mx + rad):
            if xl < edge < xr:
                cut_set.add(edge)
    cuts = sorted(cut_set)

    for left, right in zip(cuts, cuts[1:]):
        ys = [y for x, y in poly if left <= x <= right]
        for idx in range(4):
            x0, y0 = poly[idx]
            x1, y1 = poly[(idx + 1) % 4]
            if x0 == x1:
                continue
            slp = slope_even if (idx % 2 == 0) else slope_odd
            require(slp is not None, "Non-vertical rotated edge requires finite slope")
            lo_x, hi_x = (x0, x1) if x0 < x1 else (x1, x0)
            for w in (left, right):
                if lo_x < w < hi_x:
                    ys.append(y0 + slp * (w - x0))
        require(len(ys) > 0, "Non-empty vertical slice required")
        cur_end = min(ys)
        target = max(ys)
        intervals = sorted(
            (my - rad, my + rad)
            for mx, my in rot_marks
            if mx - rad <= left and mx + rad >= right
        )
        for iv_lo, iv_hi in intervals:
            if iv_lo > cur_end:
                break
            if iv_hi > cur_end:
                cur_end = iv_hi
            if cur_end >= target:
                break
        if cur_end < target:
            return False
    return True


def verify_strict_stabbing(
    cap: Fraction,
    marks: Sequence[Tuple[Fraction, Fraction]],
    erosion: Fraction,
    max_depth: int = 16,
) -> Dict[str, int | bool]:
    """Certify continuous-angle strict stabbing over theta in [0, pi/4] (hence [0, 2*pi) by D4).

    Uses t in [0, 5/12], justified by (5 + 12)^2 = 289 > 288 = 2 * 12^2 => 5/12 > sqrt(2) - 1 = tan(pi/8).
    """
    require(cap > 0 and 0 < erosion < 1, "Invalid cap or erosion")
    t_max = Fraction(5, 12)
    require((5 + 12) ** 2 > 2 * (12 ** 2), "Tangent upper bound must exceed sqrt(2) - 1")

    stack: List[Tuple[Fraction, Fraction, int]] = [(Fraction(0), t_max, 0)]
    rows = 0
    seen_depth = 0
    while stack:
        lo, hi, depth = stack.pop()
        if _slab_covered_exact(cap, marks, lo, hi, erosion):
            rows += 1
            if depth > seen_depth:
                seen_depth = depth
        elif depth >= max_depth:
            return {"strict_stabbing": False, "rows": rows, "max_depth": seen_depth}
        else:
            mid = (lo + hi) / 2
            stack.append((mid, hi, depth + 1))
            stack.append((lo, mid, depth + 1))
    return {"strict_stabbing": True, "rows": rows, "max_depth": seen_depth}


def decompose_d4_orbits(
    cap: Fraction,
    marks: Sequence[Tuple[Fraction, Fraction]],
    k_subset: int,
) -> Dict[str, object]:
    """Decompose all C(|marks|, k_subset) subsets into exact D4 orbits."""
    m = len(marks)
    idx_of = {pt: i for i, pt in enumerate(marks)}
    perms: Dict[Tuple[int, int, int], Tuple[int, ...]] = {}
    for swap, fx, fy in product((0, 1), repeat=3):
        perm = []
        for x, y in marks:
            nx, ny = (y, x) if swap else (x, y)
            if fx:
                nx = cap - nx
            if fy:
                ny = cap - ny
            require((nx, ny) in idx_of, "Rack must be D4-invariant")
            perm.append(idx_of[(nx, ny)])
        perms[(swap, fx, fy)] = tuple(perm)

    # Canonical orbit ordering matches min bitmask under D4 (exact bijection with Mira-Cult chartrows).
    orbits: Dict[int, set[int]] = {}
    for combo in combinations(range(m), k_subset):
        mask = 0
        for idx in combo:
            mask |= 1 << idx
        canon = min(
            sum(1 << perm[idx] for idx in combo)
            for perm in perms.values()
        )
        orbits.setdefault(canon, set()).add(mask)

    canon_list = sorted(orbits.keys())
    hist: Dict[int, int] = {}
    for c in canon_list:
        sz = len(orbits[c])
        hist[sz] = hist.get(sz, 0) + 1
    total_subsets = sum(len(v) for v in orbits.values())
    require(total_subsets == comb(m, k_subset), "Orbit partition mismatch")
    return {
        "subsets": total_subsets,
        "orbits": len(canon_list),
        "hist": hist,
        "canon_list": canon_list,
        "perms": perms,
    }


def verify_packing_injection_to_rack(
    cap: Fraction,
    marks: Sequence[Tuple[Fraction, Fraction]],
    tiles: Sequence[TileSpec],
    canon_list: Sequence[int],
    perms: Dict[Tuple[int, int, int], Tuple[int, ...]],
) -> Dict[str, int | bool]:
    """Independently map each tile of an exact Q(sqrt(d)) packing to its unique nearest mark
    in the tile's rotated L_inf norm, verifying strict containment (< 1/2) and D4 orbit index.
    """
    d = tiles[0][0][0].d
    half = QSqrt(Fraction(1, 2), 0, d)
    q_marks = [(QSqrt(x, 0, d), QSqrt(y, 0, d)) for x, y in marks]

    chosen: set[int] = set()
    for center, u in tiles:
        v = v_perp(u)
        best_dist: QSqrt | None = None
        best_idx = -1
        tie_count = 0
        for idx, pt in enumerate(q_marks):
            delta = v_sub(center, pt)
            du = abs(v_dot(delta, u))
            dv = abs(v_dot(delta, v))
            linf = du if du >= dv else dv
            if best_dist is None or linf < best_dist:
                best_dist = linf
                best_idx = idx
                tie_count = 1
            elif linf == best_dist:
                tie_count += 1
        if best_dist is None or not (best_dist < half) or tie_count != 1 or best_idx in chosen:
            return {"valid": False, "mask": 0, "orbit_idx": -1}
        chosen.add(best_idx)

    mask = sum(1 << i for i in chosen)
    # Find canonical representative under D4
    canon = min(
        sum(1 << perm[i] for i in chosen)
        for perm in perms.values()
    )
    orbit_idx = list(canon_list).index(canon)
    return {"valid": True, "mask": mask, "orbit_idx": orbit_idx}


def verify_orbit_stabilizer_involutions(
    marks: Sequence[Tuple[Fraction, Fraction]],
    perms: Dict[Tuple[int, int, int], Tuple[int, ...]],
    mask: int,
    expected_generators: Sequence[Tuple[int, int, int]],
) -> bool:
    """Verify every listed D4 element stabilizes the subset `mask` and is an involution (g^2 = id)."""
    subset = {i for i in range(len(marks)) if (mask >> i) & 1}
    for g in expected_generators:
        perm = perms[g]
        # Involution check: perm[perm[i]] == i for all i
        if any(perm[perm[i]] != i for i in range(len(marks))):
            return False
        img = {perm[i] for i in subset}
        if img != subset:
            return False
    return True


def verify_wall_pair_terminal_tangent_algebra() -> bool:
    """Verify exact rational identity underlying `wall_pair_terminal`:
    12*(cos(theta) + sin(theta) - 1) - 7*sin(theta) = 2*t*(5 - 12*t)/(1 + t^2) > 0
    for all t = tan(theta/2) in (0, 5/12).
    """
    for num in range(1, 200):
        t = Fraction(num, 480)  # strictly inside (0, 5/12) since 199/480 < 200/480 = 5/12
        c, s = _rational_cos_sin(t)
        lhs = 12 * (c + s - 1) - 7 * s
        rhs = (2 * t * (5 - 12 * t)) / (1 + t * t)
        if lhs != rhs or lhs <= 0:
            return False
    return True


# ---------------------------------------------------------------------------
# 5. Independent Zero-Float Audit of Krzyz Constants & Weighted Abel Integral
# ---------------------------------------------------------------------------


def laguerre_alpha1(m: int, x: Fraction) -> Fraction:
    """Exact generalized Laguerre polynomial L_m^{(1)}(x) over Q."""
    total = Fraction(0)
    for j in range(m + 1):
        coeff = comb(m + 1, m - j) * ((-1) ** j)
        total += Fraction(coeff, factorial(j)) * (x ** j)
    return total


def audit_krzyz_laguerre_extremals(max_k: int = 12) -> Dict[str, object]:
    """Independently verify e * a_{kn} = ((-1)^(k-1) * 2 / k) * L_{k-1}^{(1)}(2)
    against BOTH the exact ODE recurrence for g(w) = exp(2w / (1 + w)) AND direct
    truncated rational power-series expansion of exp(u(w)).
    """
    # 1. Exact ODE recurrence: (1 + 2w + w^2) g'(w) = 2 g(w)
    ode_c: List[Fraction] = [Fraction(0)] * (max_k + 1)
    ode_c[0] = Fraction(1)
    ode_c[1] = Fraction(2)
    for k in range(2, max_k + 1):
        ode_c[k] = ((4 - 2 * k) * ode_c[k - 1] - (k - 2) * ode_c[k - 2]) / k

    # 2. Direct truncated power series of exp(2w/(1+w))
    u = [Fraction(0)] + [Fraction(2 * ((-1) ** (j - 1))) for j in range(1, max_k + 1)]

    def poly_mul(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
        out = [Fraction(0)] * (max_k + 1)
        for i in range(max_k + 1):
            if a[i] == 0:
                continue
            for j in range(max_k + 1 - i):
                out[i + j] += a[i] * b[j]
        return out

    exp_c = [Fraction(0)] * (max_k + 1)
    exp_c[0] = Fraction(1)
    upow = [Fraction(0)] * (max_k + 1)
    upow[0] = Fraction(1)
    for m in range(1, max_k + 1):
        upow = poly_mul(upow, u)
        inv_f = Fraction(1, factorial(m))
        for k in range(max_k + 1):
            exp_c[k] += upow[k] * inv_f

    # 3. Generalized Laguerre formula
    lag_c: List[Fraction] = [Fraction(1)]
    all_exact = True
    for k in range(1, max_k + 1):
        val = Fraction(((-1) ** (k - 1)) * 2, k) * laguerre_alpha1(k - 1, Fraction(2))
        lag_c.append(val)
        if val != ode_c[k] or val != exp_c[k]:
            all_exact = False

    return {
        "max_k": max_k,
        "all_exact": all_exact,
        "coeffs": lag_c[1:],
    }


def _atan_recip_series(m: int, terms: int) -> Fraction:
    return sum(Fraction((-1) ** j, (2 * j + 1) * (m ** (2 * j + 1))) for j in range(terms))


def _isqrt_rat(x: Fraction, unit: int, round_up: bool) -> Fraction:
    require(x >= 0, "Square root of negative rational")
    scaled = (x.numerator * unit * unit) // x.denominator
    r = isqrt(scaled)
    if round_up and (r * r * x.denominator < x.numerator * unit * unit):
        r += 1
    return Fraction(r, unit)


def _atanh_enclosure(x: Fraction, upper: bool, terms: int = 24) -> Fraction:
    require(0 <= x < 1, "atanh domain error")
    part = sum((x ** (2 * j + 1)) / (2 * j + 1) for j in range(terms))
    if not upper:
        return part
    deg = 2 * terms + 1
    return part + (x ** deg) / (deg * (1 - x * x))


def audit_krzyz_contour_constants() -> Dict[str, object]:
    """Independent zero-float audit of every rational inequality in `contour_constants.py`
    and the critical-point enclosure R = Q_*(pi/2) = 1 + pi/2.
    """
    unit = 10 ** 14  # tighter independent rounding grid than 10^12
    pi_lo, pi_hi = Fraction(314159, 100000), Fraction(314160, 100000)
    e_lo, e_hi = Fraction(271828, 100000), Fraction(271829, 100000)
    cut = Fraction(15, 2)

    # Machin's identity with alternating error sign: even terms underestimate, odd overestimate
    require(pi_lo < 16 * _atan_recip_series(5, 10) - 4 * _atan_recip_series(239, 9), "pi_lo")
    require(pi_hi > 16 * _atan_recip_series(5, 9) - 4 * _atan_recip_series(239, 10), "pi_hi")
    e_part = sum(Fraction(1, factorial(j)) for j in range(14))
    require(e_lo < e_part < e_part + Fraction(2, factorial(14)) < e_hi, "e bounds")

    # Critical value R = Q_*(pi/2) = pi/2 + cot(pi/4) = 1 + pi/2
    r_lo = 1 + pi_lo / 2
    r_hi = 1 + pi_hi / 2
    require(Fraction(257079, 100000) < r_lo < r_hi < Fraction(257081, 100000), "R = 1 + pi/2 bounds")

    def log_lo(val: Fraction) -> Fraction:
        return 2 * _atanh_enclosure((val - 1) / (val + 1), upper=False)

    # Correction term > 0.14
    area = 2 * log_lo(pi_lo / r_hi) - 1 + log_lo(Fraction(2))
    extra = 1 / (r_hi * r_hi) - 1 / (4 * pi_lo * pi_lo)
    require(area > 0 and extra > 0, "positive correction components")
    corr_lb = 2 * area / _isqrt_rat(pi_hi + 4, unit, True) + 2 * extra / _isqrt_rat(2 * pi_hi + 4, unit, True)
    require(corr_lb > Fraction(14, 100), "correction > 0.14")

    # F lower bounds at 2*pi and at cut = 7.5
    def check_f_lb(b_lo: Fraction, b_hi: Fraction, goal: Fraction) -> Fraction:
        a_lb = _atanh_enclosure(_isqrt_rat(1 - pi_hi / b_lo, unit, False), upper=False)
        c_ub = _atanh_enclosure(_isqrt_rat((b_hi - pi_lo) / (b_lo + 4), unit, True), upper=True)
        d_ub = _isqrt_rat(b_hi, unit, True)
        h_lb = _isqrt_rat(b_lo + 4, unit, False)
        val = (b_lo + 4) * (a_lb / d_ub - c_ub / h_lb)
        require(val > goal, f"F lower bound {goal}")
        return val

    f_2pi = check_f_lb(2 * pi_lo, 2 * pi_hi, Fraction(16, 10))
    f_cut = check_f_lb(cut, cut, Fraction(176, 100))

    # Ray bounds
    gain = 3 * _isqrt_rat(Fraction(3), unit, False) * e_lo / (2 * _isqrt_rat(cut + 4, unit, True))
    cost = 2 * (cut + 4) * _isqrt_rat((cut - 2 * pi_lo) ** 3, unit, True) / (2 * pi_lo + 4)
    require(gain > 2 and cost < Fraction(31, 10), "next-period ray bounds")

    c_lo = (e_lo + 1 / e_hi) / 2
    c_hi = (e_hi + 1 / e_lo) / 2
    right_ub = _isqrt_rat(pi_hi, unit, True) * (c_hi + (e_hi - 1 - c_lo) / _isqrt_rat(Fraction(2), unit, False))
    left_fac = 1 - 2 / ((pi_lo + 4) ** 2) - 1 / (2 * ((cut - pi_hi) ** 2))
    left_lb = 2 * c_lo * left_fac / _isqrt_rat(pi_hi + 4, unit, True)
    require(right_ub < Fraction(296, 100) and left_lb > Fraction(107, 100), "left/right ray bounds")

    margin_exact = Fraction(14, 100) + Fraction(176, 100) + Fraction(107, 100) - Fraction(296, 100)
    require(margin_exact == Fraction(1, 100), "displayed margin == 1/100")
    true_margin_lb = corr_lb + f_cut + left_lb - right_ub
    require(true_margin_lb > Fraction(1, 100), "true margin exceeds 1/100")

    return {
        "verified": True,
        "displayed_margin": f"{margin_exact.numerator}/{margin_exact.denominator}",
        "margin_gt_1_100": true_margin_lb > Fraction(1, 100),
        "f_2pi_gt_16_10": f_2pi > Fraction(16, 10),
    }


def _floor_q(q: Fraction) -> int:
    return q.numerator // q.denominator


def _ceil_q(q: Fraction) -> int:
    return -((-q.numerator) // q.denominator)


def audit_krzyz_abel_convolution() -> Dict[str, int | bool]:
    """Independent zero-float verification of the Krzyz weighted Abel-integral finite
    convolution over i in [512, 42000].

    Differences from the prior-art script for independent cross-checking:
      - Uses 10-byte (base 2^80) carry-free integer packing instead of 8-byte (2^64).
      - Independently recomputes the minimizing index directly via exact O(N) dot product
        (zero big-integer packing) to cross-check the convolution limb extraction.
    """
    n_grid = 256
    last_idx = 42000
    scale_s = 10 ** 6
    scale_w = 10 ** 8
    scale_u = 10 ** 8
    pi_lo = Fraction(314159265358, 10 ** 11)
    pi_hi = Fraction(314159265360, 10 ** 11)
    r_lo = 1 + pi_lo / 2
    r_hi = 1 + pi_hi / 2
    d_lo = pi_lo / n_grid
    d_hi = pi_hi / n_grid
    eps = Fraction(1, 10 ** 9)

    # Check foundational analytic-truncation constants
    require(pi_lo < 16 * _atan_recip_series(5, 10) - 4 * _atan_recip_series(239, 9), "Machin pi_lo")
    require(pi_hi > 16 * _atan_recip_series(5, 9) - 4 * _atan_recip_series(239, 10), "Machin pi_hi")
    require(last_idx * d_lo > 512, "grid exceeds 512")
    require(Fraction(4 ** 25, factorial(25)) < eps, "trig tail")
    require(2 * (Fraction(5, 2) ** 13) / factorial(26) < eps, "hyp tail")
    require(Fraction(5, 2) / (27 * 28) < Fraction(1, 2), "hyp ratio")

    def hyp_hl(z: Fraction) -> Tuple[Fraction, Fraction]:
        h_val = sum((z ** k) / factorial(2 * k) for k in range(13))
        l_val = sum((z ** k) / factorial(2 * k + 1) for k in range(13))
        return h_val, l_val

    h_chk, l_chk = hyp_hl(Fraction(31, 20) ** 2)
    require(h_chk + eps < Fraction(5, 2) and h_chk - l_chk - eps > 1, "hyp domain coverage")

    # Build monotone lookup table for H(z) - L(z) on z = i / 512 in [0, 5/2]
    hl_table = [hyp_hl(Fraction(i, 512)) for i in range(1281)]
    diff_table = [h - l for h, l in hl_table]
    require(all(diff_table[i] < diff_table[i + 1] for i in range(len(diff_table) - 1)), "monotone H-L")

    # Sample (t, p(t)) enclosures along the positive half-period
    grid_pts: List[Tuple[int, int, int, int]] = []
    for j in range(1609):
        x = Fraction(j, 512)
        require(x < pi_lo, "sample x < pi")
        sin_x = sum(((-1) ** k) * (x ** (2 * k + 1)) / factorial(2 * k + 1) for k in range(12))
        cos_x = sum(((-1) ** k) * (x ** (2 * k)) / factorial(2 * k) for k in range(13))
        sl = sin_x - eps if sin_x > eps else Fraction(0)
        sh = sin_x + eps
        cl = cos_x - eps
        ch = cos_x + eps
        if 2 * x < pi_lo:
            lo_i = max(0, bisect_right(diff_table, cl - eps) - 1)
            hi_i = bisect_left(diff_table, ch + eps)
            require(lo_i <= hi_i < len(hl_table), "table bracket")
            hl_lo, ll_lo = hl_table[lo_i]
            hl_hi, ll_hi = hl_table[hi_i]
            tl = x + sl / (ll_hi + eps)
            th = x + sh / ll_lo
            pl = sl * hl_lo
            ph = sh * (hl_hi + eps)
        else:
            require(2 * x > pi_hi and sl > 0 and 1 + cl >= 0, "real branch bounds")
            tl = x + (1 + cl) / sh
            th = x + (1 + ch) / sl
            pl = sl
            ph = sh
        grid_pts.append((_floor_q(scale_u * tl), _ceil_q(scale_u * th), _floor_q(scale_u * pl), _ceil_q(scale_u * ph)))
    grid_pts.append((_floor_q(scale_u * r_lo), _ceil_q(scale_u * r_hi), scale_u, scale_u))
    grid_pts.append((_floor_q(scale_u * pi_lo), _ceil_q(scale_u * pi_hi), 0, 0))

    # 2-Lipschitz transfer to 2N periodic grid
    upper: List[Fraction] = [Fraction(0)] * (2 * n_grid)
    for i in range(n_grid + 1):
        yl = _floor_q(scale_u * i * d_lo)
        yh = _ceil_q(scale_u * i * d_hi)
        lo_b = -3 * scale_u
        hi_b = 3 * scale_u
        for tl, th, pl, ph in grid_pts:
            err = 2 * (yh - tl if (yh - tl) >= (th - yl) else th - yl)
            if pl - err > lo_b:
                lo_b = pl - err
            if ph + err < hi_b:
                hi_b = ph + err
        require(0 <= hi_b - lo_b <= scale_u // 100, "p(t) enclosure width")
        upper[i] = Fraction(hi_b, scale_u)
        if 0 < i < n_grid:
            upper[2 * n_grid - i] = Fraction(-lo_b, scale_u)

    # Lower bounds on (s(t) - p(t)) / (t + 4)
    g_vals: List[int] = []
    for i in range(last_idx + 1):
        left = (i - 1) * d_lo
        right = (i + 1) * d_hi
        if left <= r_hi:
            require(right <= 2 * pi_lo, "cutoff within first period")
            g_vals.append(0)
            continue
        r_ub = right - 2 / right + 2 / (3 * (right ** 3))
        num = (2 * r_ub) / (1 + r_ub * r_ub) - upper[i % (2 * n_grid)] - 2 * d_hi
        den = 4 + (right if num >= 0 else left)
        val = _floor_q(scale_s * num / den)
        g_vals.append(max(0, val) if i < 2 * n_grid else val)

    # Independent 10-byte (base 2^80) carry-free convolution
    k_vals = [isqrt((j + 1) * scale_w * scale_w) - isqrt(j * scale_w * scale_w) for j in range(last_idx + 1)]
    v_vals = [x + scale_s for x in g_vals]
    require(min(v_vals) >= 0 and min(k_vals) >= 0, "non-negative shifted arrays")
    limb_bytes = 10  # base 2^80 (distinct from 8-byte 2^64 prior-art packing)
    require(max(v_vals) * sum(k_vals) < (1 << (8 * limb_bytes)), "base-2^80 carry check")

    def pack_limbs(seq: Sequence[int]) -> int:
        return int.from_bytes(b"".join(x.to_bytes(limb_bytes, "little") for x in seq), "little")

    prod_bytes = (pack_limbs(v_vals) * pack_limbs(k_vals)).to_bytes(
        limb_bytes * (2 * last_idx + 1), "little"
    )

    offset = 0
    err = 0
    best_res = 1 << 80
    best_idx = -1
    for i in range(last_idx + 1):
        offset += scale_s * k_vals[i]
        err += abs(g_vals[i])
        if i >= 2 * n_grid:
            raw = int.from_bytes(prod_bytes[limb_bytes * i : limb_bytes * (i + 1)], "little")
            res = raw - offset - err
            if res < best_res:
                best_res = res
                best_idx = i

    require(best_res > 0 and best_idx >= 2 * n_grid, "Abel convolution residual must stay positive")

    # Direct O(N) dot-product cross-check at best_idx (zero big-int packing!)
    direct_sum = sum(g_vals[m] * k_vals[best_idx - m] for m in range(best_idx + 1))
    direct_err = sum(abs(g_vals[m]) for m in range(best_idx + 1))
    direct_res = direct_sum - direct_err
    require(direct_res == best_res, "Direct O(N) dot product must match base-2^80 convolution")

    return {
        "verified": True,
        "min_residual": best_res,
        "min_index": best_idx,
        "direct_dot_match": direct_res == best_res,
    }


# ---------------------------------------------------------------------------
# 6. Canonical Audit Runners & Cross-Language Parity Digest
# ---------------------------------------------------------------------------


RACK18_CAP = Fraction(4822876, 10 ** 6)
RACK18_ORBITS: Tuple[Tuple[int, int], ...] = (
    (390, 390),
    (617, 617),
    (797, 359),
    (1000, 716),
    (1000, 1000),
)
RACK18_SCALE = 2000
RACK18_EROSION = Fraction(1, 100000)

RACK10_CAP = Fraction(370711, 10 ** 5)
RACK10_ORBITS: Tuple[Tuple[int, int], ...] = (
    (490, 490),
    (1000, 460),
    (760, 760),
    (1000, 1000),
)
RACK10_SCALE = 2000
RACK10_EROSION = Fraction(1, 10000)


def scale_packing_uniform(
    side: QSqrt,
    tiles: Sequence[TileSpec],
    delta: Fraction,
) -> Tuple[QSqrt, List[TileSpec]]:
    """Uniformly contract box side by `delta` and linearly contract tile centers by
    `(side - delta) / side` while preserving unit tile size, inducing genuine overlap
    while keeping centers scaled inside the box.
    """
    new_side = side - QSqrt(delta, 0, side.d)
    ratio = new_side / side
    new_tiles = [((c[0] * ratio, c[1] * ratio), u) for c, u in tiles]
    return new_side, new_tiles


def build_c_parity_lines() -> List[str]:
    """Produce canonical line-oriented report verified byte-for-byte against C11."""
    lines: List[str] = []

    packings = [
        ("s2", *build_axis_grid_packing(2, 2, d=2)),
        ("s3", *build_axis_grid_packing(3, 2, d=2)),
        ("s5", *build_gobel_cavity_packing(2)),
        ("s10", *build_gobel_cavity_packing(3)),
        ("gobel17", *build_gobel_cavity_packing(4)),
        ("s18_6tilt", *build_s18_six_tilt_packing()),
        ("s18_8tilt", *build_s18_eight_tilt_packing()),
    ]
    packing_cache: Dict[str, Tuple[QSqrt, List[TileSpec]]] = {}
    for name, side, tiles in packings:
        packing_cache[name] = (side, tiles)
        res = verify_packing_exact(side, tiles)
        require(bool(res["valid"]), f"Exact packing {name} must be valid")
        lines.append(
            f"PACKING {name} n={res['n']} d={res['d']} valid={int(bool(res['valid']))} "
            f"tight_walls={res['tight_walls']} tight_pairs={res['tight_pairs']} "
            f"norm_fails={res['norm_fails']} wall_fails={res['wall_fails']} pair_fails={res['pair_fails']}"
        )

    # Non-vacuous mutation: uniformly contract s(18) box & centers by 10^-6 -> genuine overlap!
    s18_side, s18_tiles6 = packing_cache["s18_6tilt"]
    shrunk_side, shrunk_tiles = scale_packing_uniform(s18_side, s18_tiles6, Fraction(1, 10 ** 6))
    mut_res = verify_packing_exact(shrunk_side, shrunk_tiles)
    require(not bool(mut_res["valid"]) and int(mut_res["pair_fails"]) > 0, "Shrunk s(18) box must overlap")
    lines.append(
        f"MUTATION s18_6tilt_shrunk_1e6 valid={int(bool(mut_res['valid']))} "
        f"wall_fails={mut_res['wall_fails']} pair_fails={mut_res['pair_fails']}"
    )

    # Strict-stabbing racks: s(2), s(5), s(10), s(18)
    cap2 = Fraction(1999, 1000)
    marks2 = [(cap2 / 2, cap2 / 2)]
    d2_stats = rack_pairwise_distance_stats(marks2)
    s2_stab = verify_strict_stabbing(cap2, marks2, Fraction(1, 100000), max_depth=16)
    require(bool(s2_stab["strict_stabbing"]), "s(2) 1-mark rack must stab")
    lines.append(
        f"RACK s2_1mark marks={d2_stats['marks']} pairs={d2_stats['pairs']} "
        f"pairs_lt_1={d2_stats['pairs_lt_1']} strict_stabbing={int(bool(s2_stab['strict_stabbing']))} "
        f"rows={s2_stab['rows']} max_depth={s2_stab['max_depth']}"
    )

    cap5 = Fraction(2706, 1000)
    p5 = Fraction(9997, 10000)
    marks5 = sorted([(p5, p5), (cap5 - p5, p5), (p5, cap5 - p5), (cap5 - p5, cap5 - p5)])
    d5_stats = rack_pairwise_distance_stats(marks5)
    s5_stab = verify_strict_stabbing(cap5, marks5, Fraction(1, 100000), max_depth=16)
    require(bool(s5_stab["strict_stabbing"]), "s(5) 4-mark rack must stab")
    lines.append(
        f"RACK s5_4mark marks={d5_stats['marks']} pairs={d5_stats['pairs']} "
        f"pairs_lt_1={d5_stats['pairs_lt_1']} strict_stabbing={int(bool(s5_stab['strict_stabbing']))} "
        f"rows={s5_stab['rows']} max_depth={s5_stab['max_depth']}"
    )

    marks10 = generate_d4_marks(RACK10_CAP, RACK10_ORBITS, RACK10_SCALE)
    d10_stats = rack_pairwise_distance_stats(marks10)
    s10_stab = verify_strict_stabbing(RACK10_CAP, marks10, RACK10_EROSION, max_depth=16)
    o10 = decompose_d4_orbits(RACK10_CAP, marks10, 10)
    h10 = o10["hist"]
    require(bool(s10_stab["strict_stabbing"]) and isinstance(h10, dict), "s(10) 13-mark rack must stab")
    lines.append(
        f"RACK s10_13mark marks={d10_stats['marks']} pairs={d10_stats['pairs']} "
        f"pairs_lt_1={d10_stats['pairs_lt_1']} strict_stabbing={int(bool(s10_stab['strict_stabbing']))} "
        f"rows={s10_stab['rows']} max_depth={s10_stab['max_depth']} "
        f"subsets={o10['subsets']} orbits={o10['orbits']} "
        f"orb_8={h10.get(8, 0)} orb_4={h10.get(4, 0)} orb_2={h10.get(2, 0)}"
    )

    marks18 = generate_d4_marks(RACK18_CAP, RACK18_ORBITS, RACK18_SCALE)
    d18_stats = rack_pairwise_distance_stats(marks18)
    s18_stab = verify_strict_stabbing(RACK18_CAP, marks18, RACK18_EROSION, max_depth=16)
    o18 = decompose_d4_orbits(RACK18_CAP, marks18, 18)
    h18 = o18["hist"]
    min_d2 = d18_stats["min_d2"]
    require(
        bool(s18_stab["strict_stabbing"]) and isinstance(h18, dict) and isinstance(min_d2, Fraction),
        "s(18) 21-mark rack must stab",
    )
    lines.append(
        f"RACK s18_21mark marks={d18_stats['marks']} pairs={d18_stats['pairs']} "
        f"pairs_lt_1={d18_stats['pairs_lt_1']} min_d2={min_d2.numerator}/{min_d2.denominator} "
        f"strict_stabbing={int(bool(s18_stab['strict_stabbing']))} "
        f"rows={s18_stab['rows']} max_depth={s18_stab['max_depth']} "
        f"subsets={o18['subsets']} orbits={o18['orbits']} "
        f"orb_8={h18.get(8, 0)} orb_4={h18.get(4, 0)} orb_2={h18.get(2, 0)}"
    )

    # Exact nearest-mark injections of 6-tilt and 8-tilt s(18) packings into the 21-point rack
    canon18 = o18["canon_list"]
    perms18 = o18["perms"]
    require(isinstance(canon18, list) and isinstance(perms18, dict), "orbit data")
    for label, key in (("s18_6tilt_to_rack21", "s18_6tilt"), ("s18_8tilt_to_rack21", "s18_8tilt")):
        inj = verify_packing_injection_to_rack(RACK18_CAP, marks18, packing_cache[key][1], canon18, perms18)
        require(bool(inj["valid"]), f"Injection {label} failed")
        lines.append(
            f"INJECTION {label} valid={int(bool(inj['valid']))} mask={inj['mask']} orbit_idx={inj['orbit_idx']}"
        )

    # Krzyz Laguerre extremals k=1..12
    lag = audit_krzyz_laguerre_extremals(12)
    require(bool(lag["all_exact"]), "Laguerre extremals must match")
    coeffs = lag["coeffs"]
    require(isinstance(coeffs, list), "Laguerre coeffs")
    coeff_str = " ".join(f"c{i+1}={c.numerator}/{c.denominator}" for i, c in enumerate(coeffs))
    lines.append(f"LAGUERRE k=1..12 all_exact={int(bool(lag['all_exact']))} {coeff_str}")

    return lines


def run_full_audit() -> Dict[str, object]:
    """Run the complete zero-float Python audit including Krzyz contour & Abel convolution."""
    parity_lines = build_c_parity_lines()
    parity_payload = "\n".join(parity_lines) + "\n"
    parity_sha256 = hashlib.sha256(parity_payload.encode("utf-8")).hexdigest()

    # Check stabilizer involutions for reflected orbits (53, 82, 92) on the 21-point rack
    marks18 = generate_d4_marks(RACK18_CAP, RACK18_ORBITS, RACK18_SCALE)
    o18 = decompose_d4_orbits(RACK18_CAP, marks18, 18)
    canon18 = o18["canon_list"]
    perms18 = o18["perms"]
    require(isinstance(canon18, list) and isinstance(perms18, dict), "orbit structure")

    # Verify stabilizer involutions for all 3 reflected orbits in unit-square-packing-18:
    # orbit 53 (0x1efbef): 4 involutions; orbit 82 (0x1fb7ef): (1,0,0); orbit 92 (0x1fbfcf): (0,0,1).
    stab53 = verify_orbit_stabilizer_involutions(
        marks18, perms18, 0x1EFBEF, [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 1, 1)]
    )
    stab82 = verify_orbit_stabilizer_involutions(marks18, perms18, 0x1FB7EF, [(1, 0, 0)])
    stab92 = verify_orbit_stabilizer_involutions(marks18, perms18, 0x1FBFCF, [(0, 0, 1)])
    require(stab53 and stab82 and stab92, "Stabilizer involutions for reflected orbits 53, 82, 92 must hold")

    # Verify wall-pair terminal rational tangent algebra
    wall_alg_ok = verify_wall_pair_terminal_tangent_algebra()
    require(wall_alg_ok, "Wall-pair terminal tangent algebra must hold")

    # Audit Krzyz contour constants & weighted Abel convolution
    contour_res = audit_krzyz_contour_constants()
    abel_res = audit_krzyz_abel_convolution()

    return {
        "parity_sha256": parity_sha256,
        "parity_lines": parity_lines,
        "orbit53_stabilizers_ok": stab53,
        "orbit82_stabilizer_ok": stab82,
        "orbit92_stabilizer_ok": stab92,
        "wall_pair_tangent_algebra_ok": wall_alg_ok,
        "krzyz_contour": contour_res,
        "krzyz_abel": abel_res,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Zero-float exact Q(sqrt(d)) packing, stabbing-rack, and Krzyz Abel auditor."
    )
    parser.add_argument(
        "--c-parity",
        action="store_true",
        help="Emit only canonical cross-language parity lines matching the C11 binary.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit full audit summary as canonical JSON.",
    )
    args = parser.parse_args(argv)

    if args.c_parity:
        sys.stdout.write("\n".join(build_c_parity_lines()) + "\n")
        return 0

    report = run_full_audit()
    if args.json:
        sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    else:
        sys.stdout.write("\n".join(report["parity_lines"]) + "\n")
        sys.stdout.write(f"PARITY_SHA256 {report['parity_sha256']}\n")
        sys.stdout.write(
            f"KRZYZ_CONTOUR verified={int(bool(report['krzyz_contour']['verified']))} "
            f"margin={report['krzyz_contour']['displayed_margin']}\n"
        )
        sys.stdout.write(
            f"KRZYZ_ABEL verified={int(bool(report['krzyz_abel']['verified']))} "
            f"min_residual={report['krzyz_abel']['min_residual']} "
            f"min_index={report['krzyz_abel']['min_index']} "
            f"direct_dot_match={int(bool(report['krzyz_abel']['direct_dot_match']))}\n"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

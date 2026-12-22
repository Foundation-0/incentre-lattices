#!/usr/bin/env python3
"""Exact checker for the cubic-envelope duality of the square incentre network.

Pure standard library: int and fractions.Fraction only. No floats, no bare assert
statements. Deterministic stdout.

For a trace-one 3x3 positive semidefinite S with eigenvalues s1 >= s2 >= s3 put
    E = e_2(S), F = det S, r^2 = 1 - 3E, D3 = det(3S - I) = 27F - 9E + 2,
    Delta4 = 2 (s2 - s3), tau = D3 / (2 r^3).
The moment envelope is |D3| <= 2 r^3. The upper arc tau = +1 is s1 > s2 = s3, the
lower arc tau = -1 is s1 = s2 > s3, and both arcs start at the cusp S = I/3 (r = 0).

Sections:
  1. generic identities on a rational grid (discriminant identity, arcs),
  2. the 4-terminal square network (Walsh-Hadamard eigenvectors, K_{1,4}, IncentreSq,
     Q_rect(a)),
  3. the regular heptagon cone (exact cyclotomic power sums),
  4. the exact rational table, and tamper controls that must be rejected.
"""
import sys
from fractions import Fraction as Q

CHECKS = 0
FAILURES = []
TAMPER_REJECTED = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)


def approx(q, digits=6):
    scale = 10 ** digits
    neg = q < 0
    aq = -q if neg else q
    val = (aq.numerator * scale + aq.denominator // 2) // aq.denominator
    whole, frac = divmod(val, scale)
    return ("-" if neg else "") + str(whole) + "." + str(frac).zfill(digits)


# ---------------------------------------------------------------------------
# Moment invariants from an exact eigenvalue triple
# ---------------------------------------------------------------------------

def invariants(s):
    """Invariants of a trace-one spectrum. Returns None if s is not a trace-one PSD triple."""
    if len(s) != 3 or sum(s) != 1 or min(s) < 0:
        return None
    s1, s2, s3 = sorted(s, reverse=True)
    e = s1 * s2 + s1 * s3 + s2 * s3
    f = s1 * s2 * s3
    r2 = 1 - 3 * e
    d3 = 27 * f - 9 * e + 2
    tau_sq = Q(0) if r2 == 0 else d3 * d3 / (4 * r2 ** 3)
    sgn = (d3 > 0) - (d3 < 0)
    if r2 == 0:
        locus = "apex"
    elif tau_sq == 1 and sgn == -1:
        locus = "lower arc"
    elif tau_sq == 1 and sgn == 1:
        locus = "upper arc"
    elif sgn == 1:
        locus = "D3>0 interior"
    elif sgn == -1:
        locus = "D3<0 interior"
    else:
        locus = "D3=0 interior"
    return {
        "s": (s1, s2, s3), "E": e, "F": f, "r2": r2, "D3": d3,
        "delta4": 2 * (s2 - s3), "tau_sq": tau_sq, "sgn": sgn, "locus": locus,
    }


# ---------------------------------------------------------------------------
# The 4-terminal square network
# ---------------------------------------------------------------------------

WALSH = (
    (Q(1, 2), Q(1, 2), Q(-1, 2), Q(-1, 2)),
    (Q(1, 2), Q(-1, 2), Q(1, 2), Q(-1, 2)),
    (Q(1, 2), Q(-1, 2), Q(-1, 2), Q(1, 2)),
)


def laplacian4(gh, gv, gd):
    """Terminals 0,1,2,3 around a square: sides (0,1),(2,3) conductance gh,
    sides (0,3),(1,2) conductance gv, diagonals (0,2),(1,3) conductance gd."""
    lap = [[Q(0)] * 4 for _ in range(4)]
    for (i, j), w in (((0, 1), gh), ((2, 3), gh), ((0, 3), gv), ((1, 2), gv), ((0, 2), gd), ((1, 3), gd)):
        lap[i][i] += w
        lap[j][j] += w
        lap[i][j] -= w
        lap[j][i] -= w
    return lap


def network_spectrum(gh, gv, gd):
    """Return (errors, s) where s is the trace-one spectrum of L^+ on the 3-dim
    Walsh-Hadamard space, after checking the eigenvectors exactly."""
    errors = []
    if min(gh, gv, gd) < 0 or gh + gv + gd <= 0:
        return ["conductances not admissible"], None
    lap = laplacian4(gh, gv, gd)
    lams = (2 * (gv + gd), 2 * (gh + gv), 2 * (gh + gd))
    for idx, v in enumerate(WALSH):
        lv = [sum(lap[i][j] * v[j] for j in range(4)) for i in range(4)]
        if lv != [lams[idx] * x for x in v]:
            errors.append("Walsh eigenvector %d fails" % idx)
    if min(lams) <= 0:
        return errors + ["Laplacian not positive on the Walsh space"], None
    inv = [1 / x for x in lams]
    tot = sum(inv)
    return errors, tuple(x / tot for x in inv)


def pair_sum_delta4(s):
    """Delta4 from the three cut sums 2(s_i + s_j): top gap of the sorted triple."""
    sums = sorted([2 * (s[1] + s[2]), 2 * (s[0] + s[2]), 2 * (s[0] + s[1])])
    return sums[2] - sums[1]


# ---------------------------------------------------------------------------
# Row verification (used for the real table and for the tamper controls)
# ---------------------------------------------------------------------------

def verify_row(row):
    """Recompute a table row from its source data and compare every claimed field.
    Returns a list of error strings (empty means the row is exactly right)."""
    errors = []
    kind = row["source"][0]
    if kind == "network":
        errs, s = network_spectrum(*row["source"][1:])
        errors.extend(errs)
    else:
        s = tuple(row["source"][1:])
    if s is None:
        return errors or ["no spectrum"]
    inv = invariants(s)
    if inv is None:
        return errors + ["spectrum is not trace-one PSD"]
    if kind == "network" and pair_sum_delta4(s) != inv["delta4"]:
        errors.append("Delta4 != 2(s2 - s3) via cut sums")
    claim = row["claim"]
    for key in ("s", "E", "F", "r2", "D3", "delta4", "tau_sq", "sgn", "locus"):
        if claim.get(key) != inv[key]:
            errors.append("%s: claimed %s, exact %s" % (key, claim.get(key), inv[key]))
    # envelope: D3^2 <= 4 r^6 and the exact defect identity
    if inv["D3"] ** 2 > 4 * inv["r2"] ** 3:
        errors.append("outside the cubic envelope")
    if 4 * inv["r2"] ** 3 - inv["D3"] ** 2 != 27 * _vandermonde_sq(inv["s"]):
        errors.append("discriminant identity fails")
    return errors


def _vandermonde_sq(s):
    return ((s[0] - s[1]) * (s[0] - s[2]) * (s[1] - s[2])) ** 2


def mk(name, source, s, e, f, r2, d3, d4, tau_sq, sgn, locus):
    return {
        "name": name, "source": source,
        "claim": {"s": s, "E": e, "F": f, "r2": r2, "D3": d3, "delta4": d4,
                  "tau_sq": tau_sq, "sgn": sgn, "locus": locus},
    }


# Hand-entered exact table (not computed by this script).
TABLE = [
    mk("K_{1,4} (a=1)", ("network", Q(1, 4), Q(1, 4), Q(1, 4)),
       (Q(1, 3), Q(1, 3), Q(1, 3)), Q(1, 3), Q(1, 27), Q(0), Q(0), Q(0), Q(0), 0, "apex"),
    mk("IncentreSq k=0", ("network", Q(5, 4), Q(5, 4), Q(1, 4)),
       (Q(5, 13), Q(5, 13), Q(3, 13)), Q(55, 169), Q(75, 2197), Q(4, 169),
       Q(-16, 2197), Q(4, 13), Q(1), -1, "lower arc"),
    mk("IncentreSq k=1", ("network", Q(7, 4), Q(7, 4), Q(5, 12)),
       (Q(21, 55), Q(21, 55), Q(13, 55)), Q(987, 3025), Q(5733, 166375), Q(64, 3025),
       Q(-1024, 166375), Q(16, 55), Q(1), -1, "lower arc"),
    mk("IncentreSq k=inf", ("network", Q(3), Q(3), Q(1)),
       (Q(3, 8), Q(3, 8), Q(1, 4)), Q(21, 64), Q(9, 256), Q(1, 64),
       Q(-1, 256), Q(1, 4), Q(1), -1, "lower arc"),
    mk("Q_rect a^2=5/4", ("network", Q(7, 4), Q(11, 4), Q(9, 4)),
       (Q(45, 121), Q(40, 121), Q(36, 121)), Q(4860, 14641), Q(64800, 1771561), Q(61, 14641),
       Q(182, 1771561), Q(8, 121), Q(8281, 226981), 1, "D3>0 interior"),
    mk("Q_rect a^2=2", ("network", Q(1), Q(5), Q(3)),
       (Q(6, 13), Q(4, 13), Q(3, 13)), Q(54, 169), Q(72, 2197), Q(7, 169),
       Q(20, 2197), Q(2, 13), Q(100, 343), 1, "D3>0 interior"),
    mk("Q_rect a^2=3", ("network", Q(0), Q(8), Q(4)),
       (Q(6, 11), Q(3, 11), Q(2, 11)), Q(36, 121), Q(36, 1331), Q(13, 121),
       Q(70, 1331), Q(2, 11), Q(1225, 2197), 1, "D3>0 interior"),
    mk("Heptagon cone (height 1)", ("frame", Q(1, 4), Q(1, 4), Q(1, 2)),
       (Q(1, 2), Q(1, 4), Q(1, 4)), Q(5, 16), Q(1, 32), Q(1, 16),
       Q(1, 32), Q(0), Q(1), 1, "upper arc"),
]


def clone(row):
    return {"name": row["name"], "source": row["source"], "claim": dict(row["claim"])}


# ---------------------------------------------------------------------------
# Section 1: generic identities on a rational grid
# ---------------------------------------------------------------------------

def run_generic_grid():
    print("=== 1. Generic identities on the rational spectrum grid (denominator 12) ===")
    den = 12
    n_pts = n_arc_up = n_arc_lo = 0
    for a in range(den + 1):
        for b in range(den + 1 - a):
            c = den - a - b
            s = (Q(a, den), Q(b, den), Q(c, den))
            inv = invariants(s)
            check(inv is not None, "grid point rejected")
            n_pts += 1
            u = [3 * x - 1 for x in s]
            d3_prod = u[0] * u[1] * u[2]
            check(inv["D3"] == d3_prod, "D3 != prod(3 s_i - 1) at %s" % (s,))
            check(sum(x * x for x in u) == 6 * inv["r2"], "sum u^2 != 6 r^2 at %s" % (s,))
            check(inv["F"] >= 0, "negative determinant")
            gap = 4 * inv["r2"] ** 3 - inv["D3"] ** 2
            check(gap == 27 * _vandermonde_sq(inv["s"]), "discriminant identity fails at %s" % (s,))
            check(gap >= 0, "outside envelope at %s" % (s,))
            two_equal = len(set(inv["s"])) < 3
            check((gap == 0) == two_equal, "arc iff two equal eigenvalues fails at %s" % (s,))
            if gap == 0 and inv["r2"] > 0:
                s1, s2, s3 = inv["s"]
                if inv["sgn"] == 1:
                    n_arc_up += 1
                    check(s1 > s2 == s3, "upper arc must be s1 > s2 = s3")
                    check(inv["delta4"] == 0, "Delta4 must vanish on the upper arc")
                else:
                    n_arc_lo += 1
                    check(inv["sgn"] == -1 and s1 == s2 > s3, "lower arc must be s1 = s2 > s3")
            # E depends on r only; the two arcs sit at 27F = 1 - 3r^2 -+ 2r^3
            check(inv["E"] == (1 - inv["r2"]) / 3, "E != (1 - r^2)/3")
    print("  %d grid spectra: D3 = prod(3s_i - 1) = 27F - 9E + 2, sum u_i^2 = 6 r^2," % n_pts)
    print("  4 r^6 - D3^2 = 27 prod (s_i - s_j)^2 >= 0, equality iff two eigenvalues coincide;")
    print("  %d points on the upper arc (s1 > s2 = s3, Delta4 = 0), %d on the lower arc (s1 = s2 > s3)." % (n_arc_up, n_arc_lo))

    # On the lower arc Delta4 = 2 r exactly; check with r rational.
    for r in (Q(1, 8), Q(2, 13), Q(1, 4), Q(1, 2)):
        lo = (Q(1, 3) + r / 3, Q(1, 3) + r / 3, Q(1, 3) - 2 * r / 3)
        up = (Q(1, 3) + 2 * r / 3, Q(1, 3) - r / 3, Q(1, 3) - r / 3)
        il, iu = invariants(lo), invariants(up)
        check(il is not None and iu is not None, "arc point rejected at r=%s" % r)
        check(il["r2"] == r * r and iu["r2"] == r * r, "r^2 mismatch")
        check(il["D3"] == -2 * r ** 3 and iu["D3"] == 2 * r ** 3, "D3 = -+2r^3 fails at r=%s" % r)
        check(il["delta4"] == 2 * r and iu["delta4"] == 0, "Delta4 on arcs fails at r=%s" % r)
        check(il["E"] == iu["E"], "arcs must share E at fixed r")
        check(iu["F"] - il["F"] == 4 * r ** 3 / 27, "F gap between arcs != 4 r^3/27")
    print("  Fixed r: arcs share E = (1 - r^2)/3, D3 = -+2r^3, F_up - F_lo = 4r^3/27, Delta4 = 0 (upper) vs 2r (lower).")


# ---------------------------------------------------------------------------
# Section 2: network families
# ---------------------------------------------------------------------------

def run_network_families():
    print("\n=== 2. Square network: K_{1,4}, IncentreSq, Q_rect(a) ===")
    # apex
    errs, s = network_spectrum(Q(1, 4), Q(1, 4), Q(1, 4))
    check(not errs, "K_{1,4} eigenvectors")
    inv = invariants(s)
    check(inv["r2"] == 0 and inv["D3"] == 0 and inv["delta4"] == 0, "K_{1,4} apex")
    print("  K_{1,4} (a=1): s = (1/3,1/3,1/3), D3 = 0, Delta4 = 0, r = 0 (cusp of both arcs).")

    # IncentreSq
    print("  IncentreSq: S_k = (5/3)^k, (gh, gv, gd) = ((3S+2)/4, (3S+2)/4, S/4)")
    print("    k   r_k=(S+1)/(8S+5)     D3=-2 r^3         Delta4=2r         locus")
    prev_r = None
    prev_d3 = None
    for k in range(0, 9):
        sk = Q(5, 3) ** k
        gh = gv = (3 * sk + 2) / 4
        gd = sk / 4
        errs, s = network_spectrum(gh, gv, gd)
        check(not errs, "IncentreSq k=%d eigenvectors" % k)
        inv = invariants(s)
        r_closed = (sk + 1) / (8 * sk + 5)
        check(inv["r2"] == r_closed ** 2, "IncentreSq r_k closed form, k=%d" % k)
        check(inv["tau_sq"] == 1 and inv["sgn"] == -1 and inv["locus"] == "lower arc", "IncentreSq k=%d not on lower arc" % k)
        check(inv["D3"] == -2 * r_closed ** 3, "IncentreSq D3 = -2r^3, k=%d" % k)
        check(inv["delta4"] == 2 * r_closed and pair_sum_delta4(s) == inv["delta4"], "IncentreSq Delta4 = 2r, k=%d" % k)
        check(r_closed - Q(1, 8) == Q(3, 8) / (8 * sk + 5), "r_k - 1/8 = 3/(8(8S+5)), k=%d" % k)
        check(inv["s"][0] == inv["s"][1] > inv["s"][2], "IncentreSq k=%d: s1 = s2 > s3" % k)
        if prev_r is not None:
            check(r_closed < prev_r and inv["D3"] > prev_d3, "IncentreSq monotone flow, k=%d" % k)
        prev_r, prev_d3 = r_closed, inv["D3"]
        if k <= 5:
            print("   %2d   %-18s %-17s %-17s %s" % (k, str(r_closed), str(inv["D3"]), str(inv["delta4"]), inv["locus"]))
    errs, s = network_spectrum(Q(3), Q(3), Q(1))
    inv = invariants(s)
    check(not errs and inv["D3"] == Q(-1, 256) and inv["delta4"] == Q(1, 4) and inv["tau_sq"] == 1 and inv["sgn"] == -1,
          "IncentreSq limit")
    print("   inf  1/8                -1/256            1/4               lower arc (limit conductances 3:3:1)")
    print("  r_k = (S+1)/(8S+5) decreases strictly to 1/8 and D3_k = -2 r_k^3 increases strictly to -1/256 (k = 0..8 checked).")

    # Q_rect
    print("  Q_rect(a): (gh, gv, gd) = (3 - a^2, 3a^2 - 1, a^2 + 1), 1 <= a^2 <= 3")
    print("    a^2        D3                      Delta4                tau^2")
    grid = [Q(1)] + [Q(1) + Q(j, 40) for j in range(1, 81)]
    n_q = 0
    for a2 in grid:
        errs, s = network_spectrum(3 - a2, 3 * a2 - 1, a2 + 1)
        check(not errs, "Q_rect eigenvectors at a^2=%s" % a2)
        inv = invariants(s)
        n_ = a2 * a2 + 4 * a2 + 1
        d3_closed = (2 * a2 + 1) * (a2 + 2) * (a2 - 1) ** 4 / n_ ** 3
        d4_closed = 2 * (a2 - 1) / n_
        check(inv["D3"] == d3_closed, "Q_rect D3 closed form at a^2=%s" % a2)
        check(inv["delta4"] == d4_closed and pair_sum_delta4(s) == d4_closed, "Q_rect Delta4 closed form at a^2=%s" % a2)
        if a2 == 1:
            check(inv["locus"] == "apex", "Q_rect(1) is K_{1,4}")
        else:
            check(inv["D3"] > 0 and inv["tau_sq"] < 1 and inv["delta4"] > 0 and inv["locus"] == "D3>0 interior",
                  "Q_rect strictly inside D3>0 at a^2=%s" % a2)
            check(inv["s"] == (a2 * (a2 + 1) / n_, 2 * a2 / n_, (a2 + 1) / n_), "Q_rect spectrum closed form at a^2=%s" % a2)
        n_q += 1
        if a2 in (Q(5, 4), Q(2), Q(3)):
            print("   %-9s %-23s %-21s %s" % (str(a2), str(inv["D3"]), str(inv["delta4"]), str(inv["tau_sq"])))
    print("  %d values of a^2 in [1,3] checked: D3 = (2a^2+1)(a^2+2)(a^2-1)^4/(a^4+4a^2+1)^3 > 0 for a^2 > 1," % n_q)
    print("  Delta4 = 2(a^2-1)/(a^4+4a^2+1) > 0, tau^2 < 1 strictly (the curve never touches either arc).")


# ---------------------------------------------------------------------------
# Section 3: regular heptagon cone, exact cyclotomic arithmetic
# ---------------------------------------------------------------------------

def power_sum_poly(k):
    """sum_{j=0}^{6} x^(k j) in Z[x]/(x^7 - 1), coefficient list of length 7."""
    out = [0] * 7
    for j in range(7):
        out[(k * j) % 7] += 1
    return out


def heptagon_gram(t):
    """Gram X^T X of rows (cos th_j, sin th_j, sqrt(t)), th_j = 2 pi j / 7, from exact power sums.
    Returns (errors, matrix)."""
    errors = []
    for k in (1, 2):
        # For k = 1, 2 the power sum is 1 + x + ... + x^6 = Phi_7(x), which vanishes at zeta.
        if power_sum_poly(k) != [1] * 7:
            errors.append("power sum P_%d is not Phi_7" % k)
    # sum cos = sum sin = 0, sum cos(2th) = sum sin(2th) = 0, so
    # sum cos^2 = sum sin^2 = 7/2, sum cos sin = 0, with seven rows.
    gram = [[Q(7, 2), Q(0), Q(0)], [Q(0), Q(7, 2), Q(0)], [Q(0), Q(0), 7 * t]]
    return errors, gram


def run_heptagon():
    print("\n=== 3. Regular heptagon cone: rows (cos th_j, sin th_j, sqrt(t)) ===")
    errs, gram = heptagon_gram(Q(1))
    check(not errs, "heptagon power sums")
    tr = gram[0][0] + gram[1][1] + gram[2][2]
    s = (gram[2][2] / tr, gram[0][0] / tr, gram[1][1] / tr)
    inv = invariants(s)
    check(inv["s"] == (Q(1, 2), Q(1, 4), Q(1, 4)), "heptagon spectrum")
    check(inv["E"] == Q(5, 16) and inv["F"] == Q(1, 32) and inv["r2"] == Q(1, 16), "heptagon (E, F, r^2)")
    check(inv["D3"] == Q(1, 32) and inv["D3"] == 2 * Q(1, 4) ** 3, "heptagon D3 = 2 r^3 with r = 1/4")
    check(inv["tau_sq"] == 1 and inv["sgn"] == 1 and inv["locus"] == "upper arc" and inv["delta4"] == 0, "heptagon on upper arc")
    print("  t = 1: S = diag(1/4,1/4,1/2), (E,F) = (5/16,1/32), r = 1/4, D3 = 1/32 = 2r^3: upper arc, Delta4 = 0.")
    print("  Same point for every clique number: the verifier does not re-derive the all-omega >= 3 weighted join (see REPORT).")

    print("    t          s (sorted)                 locus")
    for t in (Q(1, 4), Q(1, 2), Q(3, 4), Q(1), Q(101, 100), Q(3)):
        errs, gram = heptagon_gram(t)
        check(not errs, "heptagon power sums at t=%s" % t)
        tr = gram[0][0] + gram[1][1] + gram[2][2]
        inv = invariants((gram[2][2] / tr, gram[0][0] / tr, gram[1][1] / tr))
        check(inv["s"] == tuple(sorted((Q(1, 2) / (1 + t), Q(1, 2) / (1 + t), t / (1 + t)), reverse=True)), "heptagon spectrum at t=%s" % t)
        check(inv["tau_sq"] == 1 or inv["r2"] == 0, "heptagon height family has a repeated eigenvalue, t=%s" % t)
        if t > Q(1, 2):
            check(inv["locus"] == "upper arc", "t > 1/2 is the upper arc")
        elif t < Q(1, 2):
            check(inv["locus"] == "lower arc", "t < 1/2 is the lower arc")
        else:
            check(inv["locus"] == "apex", "t = 1/2 is the apex")
        print("   %-9s %-26s %s" % (str(t), str(tuple(str(x) for x in inv["s"])), inv["locus"]))
    print("  The axis-height family crosses the cusp at t = 1/2. The nonnegative-Gram range of the cone is t >= cos(pi/7) > 1/2")
    print("  (cited from the math0 report), so every doubly nonnegative heptagon cone lies on the upper arc.")


# ---------------------------------------------------------------------------
# Section 4: exact table and tamper controls
# ---------------------------------------------------------------------------

def run_table_and_tampers():
    global TAMPER_REJECTED
    print("\n=== 4. Exact rational table (hand-entered, recomputed from source data) ===")
    print("  %-26s %-14s %-14s %-12s %-8s %s" % ("row", "E", "F", "D3", "Delta4", "locus"))
    for row in TABLE:
        errs = verify_row(row)
        check(not errs, "table row %s: %s" % (row["name"], errs))
        c = row["claim"]
        print("  %-26s %-14s %-14s %-12s %-8s %s" % (row["name"], str(c["E"]), str(c["F"]), str(c["D3"]), str(c["delta4"]), c["locus"]))

    # Polar mirror: same E, opposite sign of D3, F related by 4 r^3 / 27.
    up = invariants((Q(1, 2), Q(1, 4), Q(1, 4)))
    lo = invariants((Q(5, 12), Q(5, 12), Q(1, 6)))
    check(up["E"] == lo["E"] == Q(5, 16), "mirror pair shares E = 5/16")
    check(up["D3"] == Q(1, 32) and lo["D3"] == Q(-1, 32), "mirror pair D3 = +-1/32")
    check(lo["F"] == Q(25, 864) and up["F"] - lo["F"] == 4 * Q(1, 4) ** 3 / 27, "mirror pair F values")
    print("  Mirror at E = 5/16 (r = 1/4): upper F = 1/32 (heptagon), lower F = 25/864, D3 = +1/32 vs -1/32.")

    print("\n=== Tamper controls (each altered table must be rejected) ===")
    base = {row["name"]: row for row in TABLE}
    tampers = []

    def add(label, row_name, mutate):
        row = clone(base[row_name])
        mutate(row)
        tampers.append((label, row))

    add("limit D3 -1/256 -> -1/255", "IncentreSq k=inf", lambda r: r["claim"].__setitem__("D3", Q(-1, 255)))
    add("limit Delta4 1/4 -> 1/3", "IncentreSq k=inf", lambda r: r["claim"].__setitem__("delta4", Q(1, 3)))
    add("IncentreSq k=1 locus lower -> upper", "IncentreSq k=1", lambda r: r["claim"].__setitem__("locus", "upper arc"))
    add("IncentreSq k=0 sign -1 -> +1", "IncentreSq k=0", lambda r: r["claim"].__setitem__("sgn", 1))
    add("heptagon F 1/32 -> 1/31", "Heptagon cone (height 1)", lambda r: r["claim"].__setitem__("F", Q(1, 31)))
    add("heptagon locus upper -> lower", "Heptagon cone (height 1)", lambda r: r["claim"].__setitem__("locus", "lower arc"))
    add("heptagon source frame height 1 -> not trace one", "Heptagon cone (height 1)", lambda r: r.__setitem__("source", ("frame", Q(1, 4), Q(1, 4), Q(1, 3))))
    add("Q_rect a^2=2 Delta4 2/13 -> 2/11", "Q_rect a^2=2", lambda r: r["claim"].__setitem__("delta4", Q(2, 11)))
    add("Q_rect a^2=3 tau^2 -> 1 (claims it touches an arc)", "Q_rect a^2=3", lambda r: r["claim"].__setitem__("tau_sq", Q(1)))
    add("Q_rect a^2=5/4 D3 negated", "Q_rect a^2=5/4", lambda r: r["claim"].__setitem__("D3", -r["claim"]["D3"]))
    add("K_{1,4} D3 0 -> 1/1000", "K_{1,4} (a=1)", lambda r: r["claim"].__setitem__("D3", Q(1, 1000)))
    add("K_{1,4} conductance perturbed (not an apex)", "K_{1,4} (a=1)", lambda r: r.__setitem__("source", ("network", Q(1, 4), Q(1, 4), Q(1, 5))))
    add("IncentreSq k=1 conductance gd 5/12 -> 1/3", "IncentreSq k=1", lambda r: r.__setitem__("source", ("network", Q(7, 4), Q(7, 4), Q(1, 3))))
    add("negative conductance", "Q_rect a^2=3", lambda r: r.__setitem__("source", ("network", Q(-1), Q(8), Q(4))))

    for label, row in tampers:
        errs = verify_row(row)
        rejected = len(errs) > 0
        check(rejected, "tamper NOT rejected: %s" % label)
        if rejected:
            TAMPER_REJECTED += 1
        print("  %s: %s" % ("rejected" if rejected else "ACCEPTED (BUG)", label))
    check(len(tampers) >= 8, "fewer than 8 tamper controls")


def main():
    run_generic_grid()
    run_network_families()
    run_heptagon()
    run_table_and_tampers()
    print()
    if FAILURES:
        print("CHECKS=%d FAILURES=%d" % (CHECKS, len(FAILURES)))
        for msg in FAILURES[:20]:
            print("FAIL:", msg)
        return 1
    print("all %d checks passed (%d tamper controls rejected)" % (CHECKS, TAMPER_REJECTED))
    return 0


if __name__ == "__main__":
    sys.exit(main())

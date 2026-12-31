#!/usr/bin/env python3
"""Exact spectral gap of the sin-circulant S_ij = sin(|i-j|*pi/k), theta = pi/k.

Operator, following the public mgpai22/math Section-3/5 formulation:
    lambda_r = sum_{j=0}^{k-1} sin(j*theta)*cos(2*r*j*theta)
             = (1/2)*(cot((2r+1)*theta/2) - cot((2r-1)*theta/2))
    eta_k    = min_{1<=r<k} (-lambda_r)

All arithmetic is exact: int / Fraction / quadratic-field pairs of Fractions,
plus integer polynomial arithmetic in Z[x]/(x^k+1) (x = e^{i*pi/k}).
No floats, no bare asserts.
"""
from fractions import Fraction as F

CHECKS = 0


def check(cond, msg):
    global CHECKS
    if not cond:
        raise SystemExit("FAIL: " + msg)
    CHECKS += 1


# ---------------------------------------------------------------- quadratic field
class QF:
    """a + b*sqrt(d), a,b in Q, d in {2,3,5,...} nonsquare."""

    __slots__ = ("a", "b", "d")

    def __init__(self, a, b, d):
        self.a = F(a)
        self.b = F(b)
        self.d = d

    def __add__(self, o):
        return QF(self.a + o.a, self.b + o.b, self.d)

    def __neg__(self):
        return QF(-self.a, -self.b, self.d)

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        return QF(self.a * o.a + self.d * self.b * o.b,
                  self.a * o.b + self.b * o.a, self.d)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b and self.d == o.d

    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt({self.d}))"

    def inv(self):
        n = self.a * self.a - self.d * self.b * self.b
        if n == 0:
            raise SystemExit("FAIL: zero divisor in QF")
        return QF(self.a / n, -self.b / n, self.d)

    def sign(self):
        """exact sign of a + b*sqrt(d) for nonsquare positive d."""
        if self.b == 0:
            return (self.a > 0) - (self.a < 0)
        if self.a == 0:
            return (self.b > 0) - (self.b < 0)
        sa = (self.a > 0) - (self.a < 0)
        sb = (self.b > 0) - (self.b < 0)
        if sa == sb:
            return sa
        # opposite signs: compare a^2 vs d*b^2 (equality impossible, d nonsquare)
        lhs, rhs = self.a * self.a, self.d * self.b * self.b
        if lhs == rhs:
            raise SystemExit("FAIL: rational sqrt of nonsquare")
        return sa if lhs > rhs else sb


def qf_lt(x, y):
    return (x - y).sign() < 0


# ---------------------------------------------------------------- exact trig tables
def trig_tables(k, d):
    """cos(j*pi/k), sin(j*pi/k) for j=0..2k-1 in Q(sqrt(d)), k in {3,4,6}."""
    if k == 3:  # Q(sqrt(3))
        s3 = QF(0, F(1, 2), 3)  # sqrt(3)/2
        cos = [QF(1, 0, 3), QF(F(1, 2), 0, 3), QF(F(-1, 2), 0, 3),
               QF(-1, 0, 3), QF(F(-1, 2), 0, 3), QF(F(1, 2), 0, 3)]
        sin = [QF(0, 0, 3), s3, s3, QF(0, 0, 3), -s3, -s3]
    elif k == 4:  # Q(sqrt(2))
        s2 = QF(0, F(1, 2), 2)  # sqrt(2)/2
        cos = [QF(1, 0, 2), s2, QF(0, 0, 2), -s2,
               QF(-1, 0, 2), -s2, QF(0, 0, 2), s2]
        sin = [QF(0, 0, 2), s2, QF(1, 0, 2), s2,
               QF(0, 0, 2), -s2, QF(-1, 0, 2), -s2]
    elif k == 6:  # Q(sqrt(3))
        s3 = QF(0, F(1, 2), 3)
        cos = [QF(1, 0, 3), s3, QF(F(1, 2), 0, 3), QF(0, 0, 3),
               QF(F(-1, 2), 0, 3), -s3, QF(-1, 0, 3), -s3,
               QF(F(-1, 2), 0, 3), QF(0, 0, 3), QF(F(1, 2), 0, 3), s3]
        sin = [QF(0, 0, 3), QF(F(1, 2), 0, 3), s3, QF(1, 0, 3),
               s3, QF(F(1, 2), 0, 3), QF(0, 0, 3), QF(F(-1, 2), 0, 3),
               -s3, QF(-1, 0, 3), -s3, QF(F(-1, 2), 0, 3)]
    else:
        raise SystemExit("FAIL: unsupported k")
    check(len(cos) == 2 * k and len(sin) == 2 * k, "table lengths")
    # self-verification: pythagoras, angle addition, double angle (all exact)
    for j in range(2 * k):
        check(cos[j] * cos[j] + sin[j] * sin[j] == QF(1, 0, d),
              f"pythagoras k={k} j={j}")
    for a in range(2 * k):
        for b in range(2 * k):
            c = (a + b) % (2 * k)
            check(cos[a] * cos[b] - sin[a] * sin[b] == cos[c],
                  f"cos addition k={k} ({a},{b})")
            check(sin[a] * cos[b] + cos[a] * sin[b] == sin[c],
                  f"sin addition k={k} ({a},{b})")
    return cos, sin


def cot_half_multiples(k, d, cos, sin):
    """cot(m*pi/(2k)) for m=0..2k-1 (m odd used; m=k gives cot(pi/2)=0)."""
    # cot(m*theta/2) = cos(m*theta/2)/sin(m*theta/2); tables are at multiples
    # of theta = pi/k = 2*(theta/2), so use half-angle via cos/sin of m*theta:
    # cot(x/2) = (1+cos x)/sin x  for x = m*theta.
    out = []
    for m in range(2 * k):
        if m == 0:
            out.append(None)  # cot(0) undefined, never used
            continue
        if m == k:
            out.append(QF(0, 0, d))  # cot(pi/2) = 0 (half-angle formula 0/0)
            continue
        c, s = cos[m % (2 * k)], sin[m % (2 * k)]
        if s == QF(0, 0, d):
            raise SystemExit("FAIL: unexpected zero sine")
        out.append((QF(1, 0, d) + c) * s.inv())
    return out


# ---------------------------------------------------------------- Radon identity
def radon_identity(k, d, cos, sin):
    """sum_p |cos((2i+p)pi/k) - cos((2j+p)pi/k)| = 2*cot(pi/(2k))*|sin((i-j)pi/k)|."""
    cot_half = QF(1, 0, d) + cos[1]
    cot_half = cot_half * sin[1].inv()  # cot(theta/2) = (1+cos theta)/sin theta
    for i in range(k):
        for j in range(k):
            lhs = QF(0, 0, d)
            for p in range(k):
                diff = cos[(2 * i + p) % (2 * k)] - cos[(2 * j + p) % (2 * k)]
                if diff.sign() < 0:
                    diff = -diff
                lhs = lhs + diff
            rhs = QF(2, 0, d) * cot_half
            sij = sin[abs(i - j)]
            if sij.sign() < 0:
                sij = -sij
            rhs = rhs * sij
            check(lhs == rhs, f"Radon identity k={k} i={i} j={j}")
    return cot_half


# ---------------------------------------------------------------- spectra
def spectrum(k, d, cos, sin, cotab):
    lams = []
    for r in range(k):
        acc = QF(0, 0, d)
        for j in range(k):
            acc = acc + sin[j] * cos[(2 * r * j) % (2 * k)]
        lams.append(acc)
        # closed form lambda_r = (cot((2r+1)theta/2) - cot((2r-1)theta/2))/2
        mp, mm = (2 * r + 1) % (2 * k), (2 * r - 1) % (2 * k)
        closed = (cotab[mp] - cotab[mm]) * QF(F(1, 2), 0, d)
        check(acc == closed, f"eigenvalue closed form k={k} r={r}")
    check(lams[0] == cotab[1], f"lambda_0 = cot(theta/2) k={k}")
    for r in range(1, k):
        check(lams[r].sign() < 0, f"lambda_r < 0 k={k} r={r}")
    # dihedral pairing lambda_r = lambda_{k-r}
    for r in range(k):
        check(lams[r] == lams[(k - r) % k], f"dihedral pairing k={k} r={r}")
    # trace = k*S_00 = 0
    tr = QF(0, 0, d)
    for x in lams:
        tr = tr + x
    check(tr == QF(0, 0, d), f"trace zero k={k}")
    return lams


def gap_of(lams, d):
    best = None
    arg = []
    for r in range(1, len(lams)):
        v = -lams[r]
        if best is None or qf_lt(v, best):
            best, arg = v, [r]
        elif v == best:
            arg.append(r)
    return best, arg


# ---------------------------------------------------------------- Z[x]/(x^k+1)
def px_pow(m, k):
    """x^m in Z[x]/(x^k+1): x^k = -1."""
    q, t = divmod(m, k)
    v = [0] * k
    v[t] = -1 if q % 2 else 1
    return v


def px_add(a, b):
    return [x + y for x, y in zip(a, b)]


def px_neg(a):
    return [-x for x in a]


def px_sub(a, b):
    return px_add(a, px_neg(b))


def px_mul(a, b, k):
    out = [0] * k
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            s = i + j
            if s >= k:
                out[s - k] -= ai * bj
            else:
                out[s] += ai * bj
    return out


def px_scale(c, a):
    return [c * x for x in a]


def general_k_checks(kmax):
    """Eigenvalue closed form + gap evaluations as integer polynomial
    identities in Z[x]/(x^k+1), x = e^{i*pi/k}.  Clearing denominators is
    sound because 1-x^m != 0 at x=e^{i*pi/k} for odd 1<=m<=2k-1."""
    for k in range(3, kmax + 1):
        one = px_pow(0, k)
        xk = px_pow(k, k)
        check(px_add(one, xk) == [0] * k, f"x^k=-1 k={k}")
        for r in range(k):
            mp, mm = 2 * r + 1, 2 * r - 1
            # LHS = sum_j (x^j - x^-j)(x^{2rj} + x^{-2rj}) * (1-x^{mp})(1-x^{mm})
            lhs_sum = [0] * k
            for j in range(k):
                t1 = px_sub(px_pow(j, k), px_pow(-j, k))
                t2 = px_add(px_pow(2 * r * j, k), px_pow(-2 * r * j, k))
                lhs_sum = px_add(lhs_sum, px_mul(t1, t2, k))
            den = px_mul(px_sub(one, px_pow(mp, k)),
                         px_sub(one, px_pow(mm, k)), k)
            lhs = px_mul(lhs_sum, den, k)
            # RHS = 2[(1+x^{mp})(1-x^{mm}) - (1+x^{mm})(1-x^{mp})]
            t1 = px_mul(px_add(one, px_pow(mp, k)),
                        px_sub(one, px_pow(mm, k)), k)
            t2 = px_mul(px_add(one, px_pow(mm, k)),
                        px_sub(one, px_pow(mp, k)), k)
            rhs = px_scale(2, px_sub(t1, t2))
            check(lhs == rhs, f"general eigenvalue identity k={k} r={r}")
            # geometric series step: (1-x^m)*sum_j x^{mj} = 1-x^{mk} = 2 (m odd)
            for m in (mp, mm % (2 * k)):
                if m % 2 == 0:
                    continue
                g = [0] * k
                for j in range(k):
                    g = px_add(g, px_pow(m * j, k))
                check(px_mul(px_sub(one, px_pow(m, k)), g, k)
                      == px_scale(2, one), f"geometric series k={k} m={m}")
        if k % 2 == 1:
            # odd k: cot((k-2)theta/2) = tan(theta), cot(k*theta/2) = 0
            # cleared: (1+x^{k-2})(x^2+1) = (x^2-1)(1-x^{k-2})
            x2 = px_pow(2, k)
            xkm2 = px_pow(k - 2, k)
            lhs = px_mul(px_add(one, xkm2), px_add(x2, one), k)
            rhs = px_mul(px_sub(x2, one), px_sub(one, xkm2), k)
            check(lhs == rhs, f"odd gap evaluation k={k}")
            check(px_add(one, px_pow(k, k)) == [0] * k, f"cot(pi/2)=0 k={k}")
        else:
            # even k: cot((k+1)theta/2) = -tan(theta/2),
            #         cot((k-1)theta/2) = +tan(theta/2)
            # cleared: -(1+x^{k+1})(x+1) = (x-1)(1-x^{k+1})
            #          (1+x^{k-1})(x+1) = (x-1)(1-x^{k-1})
            x1 = px_pow(1, k)
            for m, sgn in ((k + 1, -1), (k - 1, 1)):
                xm = px_pow(m, k)
                lhs = px_scale(sgn, px_mul(px_add(one, xm),
                                           px_add(x1, one), k))
                rhs = px_mul(px_sub(x1, one), px_sub(one, xm), k)
                check(lhs == rhs, f"even gap evaluation k={k} m={m}")


# ---------------------------------------------------------------- argmin combinatorics
def argmin_windows(kmax):
    """-lambda_r = (1/2)*int_{(2r-1)theta/2}^{(2r+1)theta/2} csc^2(t) dt;
    csc^2 symmetric about pi/2, strictly decreasing on (0,pi/2], so the
    minimizing window is the one whose center r*theta is closest to pi/2,
    i.e. minimizes |2r-k| over 1<=r<k."""
    for k in range(3, kmax + 1):
        dists = {r: abs(2 * r - k) for r in range(1, k)}
        m = min(dists.values())
        arg = sorted(r for r in dists if dists[r] == m)
        if k % 2 == 1:
            check(m == 1 and arg == [(k - 1) // 2, (k + 1) // 2],
                  f"odd argmin k={k}")
        else:
            check(m == 0 and arg == [k // 2], f"even argmin k={k}")


def main():
    results = {}
    for k, d in ((3, 3), (4, 2), (6, 3)):
        cos, sin = trig_tables(k, d)
        radon_identity(k, d, cos, sin)
        cotab = cot_half_multiples(k, d, cos, sin)
        lams = spectrum(k, d, cos, sin, cotab)
        eta, arg = gap_of(lams, d)
        results[k] = (eta, arg, lams)
        print(f"k={k}: lambda = {[str(v) for v in lams]}")
        print(f"k={k}: eta = {eta}  argmin r = {arg}")

    eta3, arg3, _ = results[3]
    eta4, arg4, _ = results[4]
    eta6, arg6, _ = results[6]
    d3, d2 = 3, 2
    # odd k=3: eta_3 = sqrt(3)/2 = (1/2)*tan(pi/3)
    check(eta3 == QF(0, F(1, 2), d3), "eta_3 = sqrt(3)/2")
    check(arg3 == [1, 2], "eta_3 double multiplicity r=(k±1)/2")
    check(eta3 * eta3 == QF(F(3, 4), 0, d3), "eta_3^2 = 3/4 in Q")
    # even k=4: eta_4 = sqrt(2)-1, NOT 1/2
    check(eta4 == QF(-1, 1, d2), "eta_4 = sqrt(2)-1")
    check(arg4 == [2], "eta_4 simple multiplicity r=k/2")
    check(eta4 != QF(F(1, 2), 0, d2), "eta_4 != 1/2 (odd formula fails)")
    check(eta4 * eta4 == QF(3, -2, d2), "eta_4^2 = 3-2*sqrt(2) not in Q")
    # refutation by rational squaring witness: sqrt(2)=3/2 => 2=9/4
    check(F(3, 2) * F(3, 2) != 2, "9/4 != 2")
    check(qf_lt(eta4, QF(F(1, 2), 0, d2)), "eta_4 < 1/2 strictly")
    # even k=6: eta_6 = 2-sqrt(3), NOT 1/(2*sqrt(3)) = sqrt(3)/6
    check(eta6 == QF(2, -1, d3), "eta_6 = 2-sqrt(3)")
    check(arg6 == [3], "eta_6 simple multiplicity r=k/2")
    check(eta6 != QF(0, F(1, 6), d3), "eta_6 != sqrt(3)/6 (odd formula fails)")
    check(eta6 * eta6 == QF(7, -4, d3), "eta_6^2 = 7-4*sqrt(3) not in Q")
    # refutation witness: 2-sqrt(3)=sqrt(3)/6 => sqrt(3)=12/7 => 3=144/49
    check(F(12, 7) * F(12, 7) != 3, "144/49 != 3")
    check(qf_lt(eta6, QF(0, F(1, 6), d3)), "eta_6 < sqrt(3)/6 strictly")
    # formal odd-form evaluations (NOT the even-k gaps)
    check(QF(F(1, 2), 0, d2) * QF(1, 0, d2) == QF(F(1, 2), 0, d2),
          "(1/2)*tan(pi/4) = 1/2 formally")
    # rational-squared invariant of the odd-form expression:
    # eta^2 = (1-c)/(4(1+c)), c = cos(2pi/k) in {-1/2, 0, 1/2}
    for c, want in ((F(-1, 2), F(3, 4)), (F(0), F(1, 4)), (F(1, 2), F(1, 12))):
        got = (1 - c) / (4 * (1 + c))
        check(got == want, f"odd-form eta^2 at c={c}")

    general_k_checks(60)
    argmin_windows(200)
    print(f"PASS: {CHECKS} exact checks "
          "(quadratic-field spectra k=3,4,6; Radon identity; "
          "Z[x]/(x^k+1) eigenvalue/gap identities k=3..60; "
          "window argmin k=3..200)")


if __name__ == "__main__":
    main()

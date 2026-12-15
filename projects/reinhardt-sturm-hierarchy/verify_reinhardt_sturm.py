"""Exact perimeter eliminations and Sturm certificates. Run with Python 3."""

import itertools
import json
import math
import os
from fractions import Fraction

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(OUT_DIR, "REINHARDT_STURM_CERT.json")

F0 = Fraction(0)
F1 = Fraction(1)

# ---------------------------------------------------------------- polynomials
# A polynomial is a list of Fraction coefficients, index = degree, trimmed.


def ptrim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def pdeg(p):
    return len(ptrim(list(p))) - 1


def padd(a, b):
    n = max(len(a), len(b))
    return ptrim(
        [(a[i] if i < len(a) else F0) + (b[i] if i < len(b) else F0) for i in range(n)]
    )


def pneg(a):
    return [-c for c in a]


def psub(a, b):
    return padd(a, pneg(b))


def pmul(a, b):
    if not a or not b:
        return []
    r = [F0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            r[i + j] += ca * cb
    return ptrim(r)


def pscale(a, s):
    return ptrim([c * s for c in a])


def pdivmod(a, b):
    a = list(a)
    b = list(b)
    db = len(b) - 1
    q = [F0] * max(0, len(a) - db)
    while len(a) - 1 >= db and a:
        shift = len(a) - 1 - db
        c = Fraction(a[-1], b[-1])
        q[shift] = c
        for i in range(len(b)):
            a[shift + i] -= c * b[i]
        ptrim(a)
    return ptrim(q), ptrim(a)


def pderiv(a):
    return ptrim([a[i] * i for i in range(1, len(a))])


def pgcd(a, b):
    a, b = ptrim(list(a)), ptrim(list(b))
    while b:
        _, r = pdivmod(a, b)
        a, b = b, r
    if a:
        lead = a[-1]
        a = [Fraction(c, lead) for c in a]
    return a


def pprimitive_int(a):
    # clear denominators, remove content -> integer-coefficient primitive poly
    den = 1
    for c in a:
        den = den * c.denominator // math.gcd(den, c.denominator)
    ints = [int(c * den) for c in a]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if g == 0:
        return [0]
    if ints[-1] < 0:
        g = -g
    return [v // g for v in ints]


def peval(a, x):
    r = F0
    for c in reversed(a):
        r = r * x + c
    return r


def sturm_chain(p):
    chain = [ptrim(list(p)), pderiv(p)]
    while pdeg(chain[-1]) > 0:
        _, r = pdivmod(chain[-2], chain[-1])
        if not r:
            break
        chain.append(pscale(pneg(r), abs(Fraction(pprimitive_int(r)[-1], 1) / r[-1])))
    return chain


def sign(x):
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


def variations(chain, x):
    signs = [sign(peval(p, x)) for p in chain]
    signs = [s for s in signs if s != 0]
    v = 0
    for i in range(1, len(signs)):
        if signs[i] != signs[i - 1]:
            v += 1
    return v


def roots_in(chain, a, b):
    # number of distinct real roots in open interval (a, b); endpoints must not be roots
    return variations(chain, a) - variations(chain, b)


def real_roots_total(chain):
    # V(-inf) - V(+inf) via leading-coefficient signs
    def v_inf(lead_signs):
        v = 0
        for i in range(1, len(lead_signs)):
            if lead_signs[i] != lead_signs[i - 1]:
                v += 1
        return v

    lp = [sign(p[-1]) for p in chain]
    lm = [sign(p[-1]) * (1 if len(p) % 2 == 1 else -1) for p in chain]
    return v_inf(lm) - v_inf(lp)


def refine_unique_root(p, a, b, width_num, width_den):
    # assumes exactly one root in (a, b); bisection to width < width_num/width_den
    target = Fraction(width_num, width_den)
    lo, hi = Fraction(a), Fraction(b)
    while hi - lo >= target:
        mid = (lo + hi) / 2
        if peval(p, mid) == 0:
            return mid, mid
        if sign(peval(p, lo)) != sign(peval(p, mid)):
            hi = mid
        else:
            lo = mid
    return lo, hi


def isqrt(n):
    return math.isqrt(n)


SCALE = 10**100


def sqrt_bracket(lo, hi):
    # given Fraction lo <= x <= hi (x >= 0), return Fractions a,b with
    # a <= sqrt(x) <= b and b - a < 1e-35
    n_lo = lo.numerator * lo.denominator * SCALE
    n_hi = hi.numerator * hi.denominator * SCALE
    a = Fraction(isqrt(n_lo) // lo.denominator, 10**50)
    b = Fraction((isqrt(n_hi) + hi.denominator) // hi.denominator, 10**50)
    return a, b


# ---------------------------------------------------------------- check log
CHECKS = []


def check(name, cond, detail):
    CHECKS.append({"name": name, "passed": bool(cond), "detail": detail})
    return bool(cond)


# ---------------------------------------------------------------- 16-gon
# P16(c) = 4096 c^12 - 2048 c^11 - 12288 c^10 + 6656 c^9 + 12800 c^8
#          - 7680 c^7 - 4992 c^6 + 3680 c^5 + 192 c^4 - 592 c^3 + 192 c^2 - 14 c - 1
P16 = [
    Fraction(-1),
    Fraction(-14),
    Fraction(192),
    Fraction(-592),
    Fraction(192),
    Fraction(3680),
    Fraction(-4992),
    Fraction(-7680),
    Fraction(12800),
    Fraction(6656),
    Fraction(-12288),
    Fraction(-2048),
    Fraction(4096),
]

# R_4^2 minimal poly: x^2 - 64 x + 512
R4SQ = [Fraction(512), Fraction(-64), Fraction(1)]
# P6*^2 = R_6^2 minimal poly: x^2 - 144 x + 1296
P6SQ = [Fraction(1296), Fraction(-144), Fraction(1)]
# R_8^2 = P_reg,16^2 minimal poly: y^4 - 512 y^3 + 81920 y^2 - 4194304 y + 33554432
R8SQ = [
    Fraction(33554432),
    Fraction(-4194304),
    Fraction(81920),
    Fraction(-512),
    Fraction(1),
]


def chebyshev_minpoly_cos_pi_over_2k(k):
    # min poly of cos(pi / 2^k) for k >= 2, via m_{j+1}(x) = m_j(2x^2 - 1)
    # m_2 = 2x^2 - 1 (cos pi/4)
    m = [Fraction(-1), Fraction(0), Fraction(2)]
    for _ in range(k - 2):
        # substitute 2x^2 - 1
        two_x2_minus_1 = [Fraction(-1), Fraction(0), Fraction(2)]
        # compose: m(2x^2-1)
        acc = []
        for i, c in enumerate(m):
            acc = padd(acc, pscale(ppow(two_x2_minus_1, i), c))
        m = acc
    return m


def ppow(base, n):
    r = [F1]
    for _ in range(n):
        r = pmul(r, base)
    return r


def subst_linear(poly, a, b):
    # return poly(a*x + b)
    lin = [b, a]
    acc = []
    for i, c in enumerate(poly):
        acc = padd(acc, pscale(ppow(lin, i), c))
    return acc


# R_16^2 = 512 (1 - cos(pi/16)); min poly in y from m_4 at x = 1 - y/512
M4 = chebyshev_minpoly_cos_pi_over_2k(4)  # cos(pi/16), degree 8
R16SQ = pprimitive_int(subst_linear(M4, Fraction(-1, 512), F1))
R16SQ_F = [Fraction(c) for c in R16SQ]


# All lists use ascending powers. The operations below stay in Z[t].
def exact(a, b):
    q, r = divmod(a, b)
    if r:
        raise ArithmeticError("inexact division")
    return q


def resultant(f):
    """Brown subresultants for degrees 32,31. The first sign is positive."""
    g = [i * f[i] for i in range(1, len(f))]
    c, scale = -g[-1], 1
    while len(g) > 1:
        a = f[:]
        for j in range(len(f) - len(g), -1, -1):
            lead = a.pop()
            a = [v * g[-1] for v in a]
            for i, v in enumerate(g[:-1]):
                a[i + j] -= lead * v
        h = [exact(v, scale) for v in ptrim(a)]
        if not h:
            return 0
        gap = len(g) - len(h)
        scale = -g[-1] * c**gap
        c = exact((-h[-1]) ** gap, c ** (gap - 1))
        f, g = g, h
    return -c


def mul(a, b):
    v = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i + j] += x * y
    return ptrim(v)


def add(*args):
    v = [0] * max(map(len, args))
    for a in args:
        for i, x in enumerate(a):
            v[i] += x
    return ptrim(v)


def scale(a, k):
    return [k * x for x in a]


def sq(a):
    return mul(a, a)


def norm(a, b, m):
    return add(sq(a), scale(mul(m, sq(b)), -1))


def chord(z):
    # r²=2, d²=64t²-U². Clear 64*t*U in A, B and z.
    U, V = [1, 0, 1], [1, 2, -1]
    m = add([0, 0, 64], scale(sq(U), -1))
    A, Z = [0, 0, 0, 64], scale([0] + U, 64 * z)
    # B = (U-rV/2)(16t+r(U+d)) after clearing.
    b = add(scale([0] + U, 16), scale(mul(V, U), -1))
    e = add(sq(U), scale([0] + V, -8))
    # (Z+A-B)^2 - 4ZA in basis 1,r,d,rd
    a, b, c, e = add(Z, A, scale(b, -1)), scale(e, -1), V, scale(U, -1)
    h = add(
        sq(a),
        scale(sq(b), 2),
        mul(m, add(sq(c), scale(sq(e), 2))),
        scale(mul(Z, A), -4),
    )
    j = scale(add(mul(a, b), mul(m, mul(c, e))), 2)
    k = scale(add(mul(a, c), scale(mul(b, e), 2)), 2)
    l = scale(add(mul(a, e), mul(b, c)), 2)
    # Norm first in d, then r.
    u = add(sq(h), scale(sq(j), 2), scale(mul(m, add(sq(k), scale(sq(l), 2))), -1))
    v = scale(add(mul(h, j), scale(mul(m, mul(k, l)), -1)), 2)
    return norm(u, v, [2])


def eliminate():
    # Degree <= 8*(32+31). Newton interpolation with common denominator.
    n = 504
    values = []
    for i in range(1, n + 2):
        f = chord(i)
        if len(f) != 33:
            raise ArithmeticError("degree drop")
        values.append(resultant(f))
    out, basis, weight = [], [1], math.factorial(n)
    for i in range(n + 1):
        out = add(out, scale(basis, weight * values[0]))
        values = [b - a for a, b in itertools.pairwise(values)]
        basis = mul(basis, [-i - 1, 1])
        if i < n:
            weight //= i + 1
    return pprimitive_int(out)


def equilateral():
    # Horizontal coordinate w, height c. The lower neighbour is (x*w,y).
    u = [0, F1]
    c = [F1, Fraction(-1, 2)]
    x = psub(pscale(c, 2), [F1])
    y = padd(psub(c, pscale(sq(c), 2)), [F1])
    m = psub([F1], sq(c))
    dy2 = sq(psub(c, y))
    D = padd(pmul(m, sq(psub([F1], x))), dy2)
    s = padd([F1], x)
    a = psub(pmul(D, padd([F1], pmul(m, sq(s)))), pmul(psub(pscale(u, 4), D), dy2))
    b = pscale(pmul(D, s), -2)
    q, rem = pdivmod(norm(a, b, m), sq([2, -4, 1]))
    check(
        "equilateral elimination",
        not rem and q == [1, -12, 46, -78, 57, -18, 2],
        pprimitive_int(q),
    )
    return list(map(Fraction, pprimitive_int(subst_linear(q, Fraction(1, 64), F0))))


GENERAL = [
    8563803984117479982232573393172818348276610047246959316838387256655872,
    -36757562971957762256433166768884793509267603912864060192884364027101184,
    66152337375333098717233438245411622983399457619149468736826967974739968,
    -66202009827628255733947076652696118184733299289788671027802646213820416,
    42033580403345828191224614534012438972659544181809655477758966164881408,
    -18953181950142721458054232615448184781228851292920395499757235462995968,
    6790786688361483921080280822642541944806188768497117715297100944637952,
    -2058218618695242650197271615605589498521465900890487961554567777222656,
    519661898036620827612298078628038297122538078160606821748651700781056,
    -105271885062338881752377059792380965744985216725352909959696593453056,
    17022846567049524499840649827179007136206891115523021868856676188160,
    -2300409752638978585592882084275762121478341006958876960731097464832,
    286657343740444279969083463862811708030275860108457118864141975552,
    -36368623222587641069111818667387388732204823767000547849301655552,
    4710488377079952771836133728493511544552402556895090911062523904,
    -576375293461315675942032249195563488574543633050881901599916032,
    62479370348335228971031421065092236129622542636279079783890944,
    -5852634224113275457409744736043691759211050964981756612050944,
    472940328670015419031704476959013624500278043685261018136576,
    -33204170232890601212009526399439211418502869355381160673280,
    2043943451881331447819048584603121094991258075349364244480,
    -111229883050697265095697776791662655429798099484617474048,
    5384698849214794614511096063213254330174249732122083328,
    -232798593505589953724659815997148521459619251942850560,
    9003894302377052774819990635603424836273155562536960,
    -311558095037500866248196651997764943419255015079936,
    9635371582576344208603139477144787322898164482048,
    -265914881136849371015171799699357177396926087168,
    6537352911881897599073318260145551517258088448,
    -142915937585753382520287017253466824236859392,
    2773474766447168322184997293630827538677760,
    -47694399655201711781649368889348291821568,
    725423774155626603530948947333269684224,
    -9738082617441544437635181820812197888,
    115086843866723348026033261837811712,
    -1193816644613689654665612818907136,
    10829446302748698450583070179328,
    -85517739615251895256392663040,
    584574334125421235902873600,
    -3434820210452081718329344,
    17195167136435692371968,
    -72517854035614629888,
    253889810916737024,
    -723588467449856,
    1633674266624,
    -2807592960,
    3446272,
    -2688,
    1,
]


def shift(q, n, d):
    # d^degree q((n+x)/d)
    out = []
    for i in reversed(range(len(q))):
        out = add(mul(out, [n, 1]), [q[i] * d ** (len(q) - 1 - i)])
    return out


def factor_degrees(f, p):
    """Distinct-degree factorization using gcd with X^(p^i)-X."""

    def rem(a, b):
        a = ptrim([v % p for v in a])
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            k = a[-1] * inv % p
            for j in range(1, len(b) + 1):
                a[-j] = (a[-j] - k * b[-j]) % p
            ptrim(a)
        return a

    def degree_gcd(g):
        a, b = f, rem(g, f)
        while b:
            a, b = b, rem(a, b)
        return len(a) - 1

    f = [v % p for v in f]
    if not f[-1] or degree_gcd(pderiv(f)):
        raise ValueError("bad reduction")
    x = [0, 1]
    h, degrees = x, []
    for i in range(1, len(f)):
        base, k, h = h, p, [1]
        while k:
            if k % 2:
                h = rem(mul(h, base), f)
            k //= 2
            if k:
                base = rem(sq(base), f)
        d = degree_gcd(add(h, [0, -1]))
        d -= sum(j for j in degrees if i % j == 0)
        degrees.extend([i] * exact(d, i))
        if sum(degrees) == len(f) - 1:
            return degrees
    raise ArithmeticError("incomplete factorization")


def minimal(name, poly, primes):
    full = [k for a in poly for k in (int(a), 0)][:-1]
    possible = set(range(1, len(full) // 2 + 1))
    data = {}
    for p in primes:
        data[p] = factor_degrees(full, p)
        sums = {0}
        for d in data[p]:
            sums |= {s + d for s in sums}
        possible &= sums
    check(name + " perimeter irreducible", not possible and full[-1] == 1, data)


class Box:
    """Closed rational interval for checking the two geometric branches."""

    def __init__(self, a, b=None):
        self.lo = Fraction(a)
        self.hi = self.lo if b is None else Fraction(b)

    def __add__(self, other):
        return Box(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        v = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Box(min(v), max(v))

    def __truediv__(self, other):
        if other.lo <= 0:
            raise ArithmeticError("nonpositive denominator")
        return self * Box(1 / other.hi, 1 / other.lo)

    def root(self):
        return Box(*sqrt_bracket(self.lo, self.hi))


def geometry(name, half, active):
    vertices = half + [(-x, y) for x, y in half[3:0:-1]]

    def delta(i, j):
        x, y = vertices[i]
        a, b = vertices[j % 8]
        return a - x, b - y

    for i in range(8):
        dx, dy = delta(i, i + 1)
        for j in range(i + 2, i + 8):
            x, y = delta(i, j)
            if (dx * y - dy * x).lo <= 0:
                raise ValueError("failed convexity")
        for j in range(i + 1, 8):
            x, y = delta(i, j)
            d = x * x + y * y
            if (i, j) in active:
                if not d.lo <= 1 <= d.hi:
                    raise ValueError("inconsistent diameter")
            elif d.hi >= 1:
                raise ValueError((name, i, j))
    check(
        name + " inactive distances and orientation", len(vertices) == 8, sorted(active)
    )


def check_equilateral(pair):
    zero, one, two = Box(0), Box(1), Box(2)
    u = Box(*pair) / Box(64)
    c = one - u / two
    w = (one - c * c).root()
    x, y = w * (two * c - one), c - two * c * c + one
    h = (c + y + (x - w) * (one - w - x) / (c - y)) / two
    D = (w - x) * (w - x) + (c - y) * (c - y)
    # The conjugate with -w cannot vanish, so the norm selects +w.
    s = one + w + x
    conjugate = D * s * s - (Box(4) * u - D) * (c - y) * (c - y)
    check(
        "positive chord branch",
        conjugate.lo > 0 and (one - w - x).lo > 0 and (Box(4) * u - D).lo > 0,
        "reflected factor strictly positive",
    )
    geometry(
        "equilateral",
        [(zero, zero), (x, y), (one / two, h), (w, c), (zero, one)],
        {(0, 3), (0, 4), (0, 5), (1, 5), (2, 6), (3, 7)},
    )


def trial():
    zero, one, two = Box(0), Box(1), Box(2)
    x = Box(21) / Box(50)
    a = one / two
    h = (one - x * x).root()
    k = (one - (x + a) * (x + a)).root()
    L = (Box(4) - a * a - (h - k) * (h - k)).root()
    m = (-x + (two * x + a) / L, (h + k) / L)
    geometry(
        "trial",
        [(zero, h - one), (x, zero), (a, k), m, (zero, h)],
        {(0, 4), (1, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (4, 7)},
    )
    lower = two * (
        (two - two * h).root() + (one - two * x).root() + two * (two - L).root()
    )
    check("trial lower bound", lower.lo**2 > Fraction(974, 100), str(lower.lo))


def general():
    E = eliminate()
    q, r = pdivmod(E, [Fraction(v * 64**i) for i, v in enumerate(GENERAL)])
    tail = shift(pprimitive_int(q), 1949, 12800)
    check(
        "stationary resultant",
        len(E) == 257 and len(GENERAL) == 49 and not r,
        "Q(64z) divides Res_t(H,H_t)",
    )
    check(
        "cofactor nonzero",
        abs(tail[0]) > sum(map(abs, tail[1:])),
        "constant dominates on |12800z-1949| <= 1",
    )
    # Rational trial x = 21/50 in the symmetric one-variable problem.
    trial()
    return list(map(Fraction, GENERAL))


def interval(pair):
    return list(map(str, pair))


def isolate(name, p, a, b):
    chain = sturm_chain(p)
    a, b = Fraction(a), Fraction(b)
    check(
        name + " isolation",
        peval(p, a) * peval(p, b) < 0 and roots_in(chain, a, b) == 1,
        {
            "coefficients": pprimitive_int(p),
            "interval": interval((a, b)),
            "variations": [variations(chain, x) for x in (a, b)],
        },
    )
    lo, hi = refine_unique_root(p, a, b, 1, 10**60)
    check(
        name + " refinement",
        a <= lo < hi <= b
        and hi - lo < Fraction(1, 10**60)
        and peval(p, lo) * peval(p, hi) < 0,
        interval((lo, hi)),
    )
    return lo, hi


def gap(r, p, g):
    if not g[1] < p[0] <= p[1] < r[0]:
        raise ValueError("overlapping perimeter bounds")
    return (r[0] - p[1]) / (r[1] - g[0]), (r[1] - p[0]) / (r[0] - g[1])


def digits(pair, n=40):
    a, b = [v * 10**n for v in pair]
    k = a // 1
    if b >= k + 1:
        raise ValueError("insufficient precision")
    s = str(k).zfill(n + 1)
    return s[:-n] + "." + s[-n:]


def main():
    eq, gen = equilateral(), general()
    minimal("equilateral", eq, [5])
    minimal("general", gen, [11, 19])
    r4 = isolate("R4 squared", R4SQ, 8, 10)
    r6 = isolate("R6 squared", P6SQ, 9, 10)
    e8 = isolate("equilateral 8 squared", eq, 9, 10)
    check_equilateral(e8)
    p8 = isolate("general 8 squared", gen, Fraction(974, 100), Fraction(975, 100))
    r8 = isolate("R8 squared", R8SQ, 9, 10)
    r16 = isolate("R16 squared", R16SQ_F, 9, 10)
    for k, poly in [(2, R4SQ), (3, R8SQ), (4, R16SQ_F)]:
        derived = subst_linear(
            chebyshev_minpoly_cos_pi_over_2k(k), Fraction(-1, 2 * 4**k), F1
        )
        check("double angle " + str(k), pprimitive_int(derived) == poly, 2**k)
    check(
        "regular 4 and 6",
        4**2 * Fraction(1, 2) == 8 < r4[0] and 6**2 * Fraction(1, 4) == 9 < r6[0],
        [8, 9],
    )
    check(
        "octagon order",
        r4[1] < e8[0]
        and e8[1] < p8[0]
        and p8[1] < r8[0]
        and r8[1] < Fraction(975, 100),
        "regular < equilateral < general < ceiling",
    )
    chain = sturm_chain(P16)
    counts = [roots_in(chain, -1, 1), real_roots_total(chain)]
    check("real roots", counts == [9, 10], counts)
    check("squarefree", pdeg(pgcd(P16, pderiv(P16))) == 0, pdeg(P16))
    check(
        "asymmetry",
        P16 != P16[::-1] and pdeg(pgcd(P16, subst_linear(P16, -1, 0))) == 0,
        "non-palindromic, coprime to reflection",
    )
    side = subst_linear(P16, Fraction(-1, 2), F1)
    check(
        "side squared substitution",
        pdeg(side) == 12 and pdeg(pgcd(side, pderiv(side))) == 0,
        pprimitive_int(side),
    )
    c, C = isolate("cosine 16", P16, Fraction(9808, 10000), Fraction(9809, 10000))
    e16 = 512 * (1 - C), 512 * (1 - c)
    check("16 order", r8[1] < e16[0] and e16[1] < r16[0], interval(e16))
    bounds = {}
    for name, pair in zip(
        ["R4", "R6", "eq8", "gen8", "R8", "eq16", "R16"], [r4, r6, e8, p8, r8, e16, r16]
    ):
        a, b = bounds[name] = sqrt_bracket(*pair)
        check(
            name + " square root",
            0 < a and a * a <= pair[0] and pair[1] <= b * b,
            interval((a, b)),
        )
    g8, g16 = bounds["R4"], bounds["R8"]
    a = gap(g16, bounds["eq8"], g8)
    b = gap(bounds["R16"], bounds["eq16"], g16)
    d = gap(g16, bounds["gen8"], g8)
    ratio = a[0] / b[1], a[1] / b[0]
    gaps = {
        "eq4": (F1, F1),
        "gen6": (F0, F0),
        "eq8": a,
        "eq16": b,
        "gen8": d,
        "eq8_over_eq16": ratio,
    }
    check(
        "residual fractions",
        all(0 < l <= h < 1 for l, h in (a, b, d)) and ratio[0] > 1,
        {k: interval(v) for k, v in gaps.items()},
    )
    cert = {
        "checks": CHECKS,
        "all_checks_passed": all(c["passed"] for c in CHECKS),
        "perimeter_prefixes": {k: digits(v) for k, v in bounds.items()},
        "eta_prefixes": {k: digits(v) for k, v in gaps.items()},
    }
    print("all_checks_passed:", json.dumps(cert["all_checks_passed"]))
    if not cert["all_checks_passed"]:
        raise ValueError([c["name"] for c in CHECKS if not c["passed"]])
    with open(CERT_PATH, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
        f.write("\n")


if __name__ == "__main__":
    main()

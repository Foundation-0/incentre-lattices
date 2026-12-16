"""Exact real cyclotomic arithmetic. All sine entries are divided by sin θ."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import hashlib
import json

counts = {}


def check(label, condition):
    if not condition:
        raise ValueError(label)
    counts[label] = counts.get(label, 0) + 1


def evaluate(p, x):
    value = 0
    for a in reversed(p):
        value = value*x + a
    return value


def isolate(p):
    # A sign change for every degree exhausts all roots, including multiplicity.
    grid = [F(j, 128) for j in range(-257, 258, 2)]
    boxes = [(l, h) for l, h in zip(grid, grid[1:])
             if evaluate(p, l)*evaluate(p, h) < 0]
    check("all roots separated", len(boxes) == len(p)-1)
    l, h = boxes[-1]
    for _ in range(72):
        mid = (l+h)/2
        if evaluate(p, mid) == 0:
            return mid, mid
        if evaluate(p, mid)*evaluate(p, l) < 0:
            h = mid
        else:
            l = mid
    return l, h


def polynomial(m):
    # U_m(x/2) - U_{m-1}(x/2), with x = 2 cos θ.
    a, b = [0]*(m+1), [1]+[0]*m
    for _ in range(m):
        a, b = b, [u-v for u, v in zip([0]+b[:-1], a)]
    return [u-v for u, v in zip(b, a)]


def verify(k):
    m = k//2
    p = polynomial(m)
    if k == 9:
        # Remove the imprimitive angle π/3 from the table.
        check("factor", p == [1, 2, -3, -1, 1])
        p = [-1, -3, 0, 1]
        check("division by x-1", [a-b for a, b in zip([0]+p, p+[0])] == polynomial(m))
    degree = len(p)-1
    lo, hi = isolate(p)

    class A(tuple):
        def __new__(cls, value):
            if isinstance(value, cls):
                return value
            if isinstance(value, (int, F)):
                value = [F(value)]
            v = list(value)
            while len(v) > degree:
                top = v.pop()
                for j in range(degree):
                    v[len(v)-degree+j] -= top*p[j]
            return tuple.__new__(cls, v+[0]*(degree-len(v)))

        def __add__(self, other):
            return A([a+b for a, b in zip(self, A(other))])

        __radd__ = __add__

        def __neg__(self):
            return A([-a for a in self])

        def __sub__(self, other):
            return self + (-A(other))

        def __rsub__(self, other):
            return A(other) + (-self)

        def __mul__(self, other):
            return multiply(self, A(other))

        __rmul__ = __mul__

        def bounds(self):
            l = h = 0
            for a in reversed(self):
                values = [l*lo, l*hi, h*lo, h*hi]
                l, h = min(values)+a, max(values)+a
            return l, h

        def positive(self):
            return self.bounds()[0] > 0

    @lru_cache(None)
    def multiply(a, b):
        v = [0]*(2*degree-1)
        for i, u in enumerate(a):
            for j, w in enumerate(b):
                v[i+j] += u*w
        return A(v)

    zero, one, x = A(0), A(1), A([0, 1])
    c = x*F(1, 2)
    I = range(k)
    s, cos = [zero, one], [one, c]
    for _ in range(2*k):
        s.append(x*s[-1]-s[-2])
        cos.append(x*cos[-1]-cos[-2])

    def C(i):
        return cos[i % (2*k)]

    def S(i):
        return s[i % (2*k)]

    def dot(a, b):
        return sum(u*v for u, v in zip(a, b))

    def apply(matrix, v):
        return [dot(row, v) for row in matrix]

    check("branch", c.positive() and (1-c).positive() and C(k) == -one)
    for i in I:
        check("sine symmetry", S(i) == S(k-i))
        for j in I:
            check("product to sum", 2*S(i)*C(j) == S(i+j)+S(i-j))
    matrix = [[S(abs(i-j)) for j in I] for i in I]
    modes = [[C(2*r*j) for j in I] if r <= m else
             [S(2*(k-r)*j) for j in I] for r in I]
    lam = [dot(matrix[0], [C(2*r*j) for j in I]) for r in I]
    eta = -lam[m]
    check("half angles", eta*x == one and lam[0]*(1-c) == one)
    check("positive constants", eta.positive() and lam[0].positive())
    for r in I:
        v = modes[r]
        check("norm", dot(v, v).positive())
        check("eigenvector", apply(matrix, v) == [lam[r]*a for a in v])
        check("reflection", lam[r] == lam[-r])
        check("telescoping", lam[r]*(C(2*r)-c) == one)
        if r:
            check("negative", (-lam[r]).positive())
            check("minimum", -lam[r] == eta if r in (m, m+1)
                  else (-lam[r]-eta).positive())
        if 0 < r <= m:
            check("monotonicity", (C(2*r-2)-C(2*r)).positive())
        for j in I:
            if r != j:
                check("orthogonality", dot(v, modes[j]) == zero)
            # Half Wronskian at the two ends of the cell.
            def flux(i):
                return (S(i-1)*C(2*r*i)-S(i)*C(2*r*(i-1)))*F(1, 2)
            check("local recurrence", flux(j+1)-flux(j) ==
                  S(j)*C(2*r*j)*(C(2*r)-c))
            check("Parseval matrix", sum(C(2*t*(r-j)) for t in I) ==
                  A(k if r == j else 0))
            check("kernel synthesis", sum(lam[t]*C(2*t*(r-j)) for t in I)
                  == k*matrix[r][j])

    def slack(w, coefficient):
        length = sum(w)
        norm = dot(w, w)-length*length*F(1, k)
        return length*length*lam[0]*F(1, k)-dot(w, apply(matrix, w))-coefficient*norm

    for j in I:
        # Reconstruct the centred column from unnormalised real modes.
        # The sine modes use sin(jθ)/sin θ, hence the extra sin² θ.
        for i in I:
            value = sum(modes[r][j]*modes[r][i]*(one if r <= m else 1-c*c)
                        for r in range(1, k))
            check("real synthesis", 2*value == A(k*(i == j)-1))
    for n in range(1, 25):
        flat = [A(n)]*k
        v = [a+b for a, b in zip(flat, modes[m])]
        check("matched mass", sum(v) == sum(flat))
        check("balanced", slack(flat, eta) == zero)
        check("extremal", slack(v, eta) == zero)
        check("sharpness", (-slack(v, eta+F(1, n))).positive())
        mutant = [a+b*F(1, n) for a, b in zip(v, modes[1])]
        check("perturbed mode", sum(mutant) == sum(flat) and
              (slack(mutant, eta) == zero if m == 1 else slack(mutant, eta).positive()))
        runs = [A((j*n+j*j) % (n+1)) for j in I]
        defect = slack(runs, eta)
        check("integer runs", defect == zero or defect.positive())

    if k == 5:
        # Convert a+b*x to (a+b/2)+(b/2)√5, independently multiply pairs.
        def pair(v):
            return v[0]+v[1]*F(1, 2), v[1]*F(1, 2)

        def product(v, w):
            a, b = v
            d, e = w
            return a*d+5*b*e, a*e+b*d

        root = 2*x-1
        for a in lam + s[:k]:
            for b in cos[:k] + lam:
                check("quadratic coordinates", product(pair(a), pair(b)) == pair(a*b))
        check("sqrt5", root*root == A(5) and root.positive())
        # (a,b) denotes a+b*u in the quadratic extension of Q(√5).
        rad = 5+2*root

        def mul(v, w):
            a, b = v
            d, e = w
            return a*d+b*e*rad, a*e+b*d

        u = (zero, one)
        tan = (zero, root-2)
        check("tower", mul(tan, tan) == (5-2*root, zero))
        check("sine normalisation", c*tan[1]*lam[0] == one)
        check("eta", eta*c*tan[1]*2 == tan[1])
        gap = (zero, one+tan[1]*F(1, 2))
        check("gap", gap[1]*2 == root)
        alpha = (15+7*root)*F(1, 200)
        check("area", 25*alpha*tan[1] == (1+c)*F(1, 2))
        check("area coordinates", pair(alpha) == (F(15, 200), F(7, 200)))
        check("quadratic", 2000*alpha*alpha-300*alpha == one)
        for y, b, d in [(tan, 10, 5), (mul((A(2), zero), gap), 50, 125)]:
            sq = mul(y, y)
            cube = mul(sq, y)
            check("quartic", mul(sq, sq)[0]-b*sq[0]+d == zero)
            check("power basis", sq[0][1]*(y[1][0]*cube[1][1]-y[1][1]*cube[1][0]) != 0)
    return dict(k=k, polynomial=p, largest_root=list(map(str, (lo, hi))),
                eigen_over_sin=[[str(a) for a in y] for y in lam])


if __name__ == "__main__":
    tables = [verify(k) for k in (3, 5, 7, 9, 11)]
    data = dict(tables=tables, checks=counts, total=sum(counts.values()))
    path = Path(__file__).with_name("ODD_POLYGON_SPECTRAL_STABILITY_CERT.json")
    payload = (json.dumps(data, sort_keys=True, indent=2)+"\n").encode()
    path.write_bytes(payload)
    print(data["total"], hashlib.sha256(payload).hexdigest())

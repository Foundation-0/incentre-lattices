"""Exact hull and graph checks. All coordinates refer to lower corners."""
from hashlib import sha256
import json
from collections import deque
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
import sys

checks = 0


def require(ok, context):
    global checks
    checks += 1
    if not ok:
        raise ValueError(context)


def area(points):
    def chain(seq):
        out = []
        for x, y in seq:
            while len(out) >= 2:
                a, b = out[-2]
                c, d = out[-1]
                if (c-a)*(y-b) > (d-b)*(x-a):
                    break
                out.pop()
            out.append((x, y))
        return out[:-1]

    pts = sorted(set(points))
    ring = chain(pts) + chain(reversed(pts))
    return sum(x*v-y*u for (x, y), (u, v) in zip(ring, ring[1:]+ring[:1]))


def plane(p, q, r):
    x, y, z = p
    a, b, c = q[0]-x, q[1]-y, q[2]-z
    d, e, f = r[0]-x, r[1]-y, r[2]-z
    i, j, k = b*f-c*e, c*d-a*f, a*e-b*d
    return i, j, k, i*x+j*y+k*z


def side(face, p):
    a, b, c, h = face
    return a*p[0]+b*p[1]+c*p[2]-h


def volume(points):
    """Incremental oriented boundary. Internal edges of the visible patch cancel."""
    pts = sorted(set(points))
    a, b = pts[0], pts[-1]
    c = max(pts, key=lambda p: sum(x*x for x in plane(a, b, p)[:3]))
    base = plane(a, b, c)
    d = max(pts, key=lambda p: abs(side(base, p)))
    if not side(base, d):
        return 0
    faces = {}
    for p, q, r, s in ((a,b,c,d), (a,b,d,c), (a,c,d,b), (b,c,d,a)):
        if side(plane(p,q,r), s) > 0:
            q, r = r, q
        faces[p,q,r] = plane(p,q,r)
    for t in pts:
        visible = [f for f, h in faces.items() if side(h, t) > 0]
        rim = set()
        for f in visible:
            del faces[f]
            p, q, r = f
            for u, v in ((p,q), (q,r), (r,p)):
                if (v,u) in rim:
                    rim.remove((v,u))
                else:
                    rim.add((u,v))
        for u, v in rim:
            faces[u,v,t] = plane(u,v,t)
    return sum(h[3] for h in faces.values())


def shift(p, i, t):
    return p[:i]+(p[i]+t,)+p[i+1:]


def graph(cells):
    axes = range(len(cells[0]))
    pool = set(cells)
    seen = {cells[0]}
    todo = deque(seen)
    edges = [[] for _ in axes]
    while todo:
        p = todo.popleft()
        for i in axes:
            for sign in (-1, 1):
                q = shift(p, i, sign)
                if q in pool:
                    if sign == 1:
                        edges[i].append(p)
                    if q not in seen:
                        seen.add(q)
                        todo.append(q)
    require(len(seen) == len(cells), cells)
    widths = [max(col)-min(col) for col in zip(*cells)]
    require(sum(widths)+1 == len(cells), cells)
    require([len(e) for e in edges] == widths, cells)
    arrows = [(i,j) for i in axes for j in axes
              if i != j and len({p[j] for p in edges[i]}) > 1]
    left = set(axes)
    order = []
    while left:
        sources = left - {j for i,j in arrows if i in left}
        if not sources:
            return widths, arrows, None
        order.extend(sorted(sources))
        left -= sources
    return widths, arrows, order


def bound(w):
    return (2+2*sum(w)+prod(w) if len(w) == 2 else
            6+6*sum(w)+3*(w[0]*w[1]+w[1]*w[2]+w[2]*w[0])+prod(w))


def inspect(cells):
    w, arrows, order = graph(cells)
    d = len(w)
    measure = area if d == 2 else volume
    vertices = [tuple(map(int.__add__, p, bit)) for p in cells
                for bit in product((0,1), repeat=d)]
    actual = measure(vertices)
    corner = measure(cells)
    pairs = [area((p[i],p[j]) for p in cells) for i in range(d) for j in range(i)]
    extrusion = factorial(d)*(1+sum(w))+corner+(3*sum(pairs) if d == 3 else 0)
    require(actual == extrusion, cells)
    require(actual <= bound(w) and (actual == bound(w)) == (order is not None), cells)
    q, r = divmod(len(cells)-1, d)
    best = bound([q+1]*r+[q]*(d-r))
    require(actual <= best and (actual == best) ==
            (order is not None and max(w)-min(w) <= 1), cells)
    return dict(cells=cells, widths=w, arrows=arrows, order=order, corner=corner,
                doubled_projections=pairs, scaled=actual, fixed=bound(w),
                maximum=best, volume=str(Fraction(actual, factorial(d))))


def census(d, limit):
    axes = range(d)
    layer = {((0,)*d,)}
    rows = []
    for n in range(1, limit+1):
        pending = set(layer)
        following = set()
        counts = dict(n=n, translations=0, free=0, cyclic=0, maximal=0)
        while pending:
            cells = min(pending) if len(pending) < 10 else next(iter(pending))
            widths = tuple(map(max, zip(*cells)))
            orbit = set()
            for flips in product((0,1), repeat=d):
                cols = [tuple(widths[i]-x if flips[i] else x for x in col)
                        for i, col in enumerate(zip(*cells))]
                for perm in permutations(cols):
                    orbit.add(tuple(sorted(zip(*perm))))
            pending.difference_update(orbit)
            result = inspect(cells)
            counts['free'] += 1
            counts['translations'] += len(orbit)
            counts['cyclic'] += result['order'] is None
            counts['maximal'] += result['scaled'] == result['maximum']
            if n == limit:
                continue
            for p in cells:
                for i in axes:
                    if p[i] == widths[i]:
                        following.add(tuple(sorted((*cells, shift(p,i,1)))))
                    if p[i] == 0:
                        following.add(tuple(sorted([p]+[shift(x,i,1) for x in cells])))
        rows.append(counts)
        layer = following
    return rows


def path(word, lengths):
    out = [(0,0)]
    for i, length in zip(word, lengths):
        for _ in range(length):
            out.append(shift(out[-1], i, 1))
    return out


def star(lengths, cut):
    center = (0,0,0)
    out = [center]
    for i in range(3):
        p = center
        for _ in range(lengths[i]):
            p = shift(p,i,1)
            out.append(p)
        if i == cut:
            p = center
        for _ in range(lengths[i+3]):
            p = shift(p,(i-1)%3,-1)
            out.append(p)
    return out


def run():
    examples = [inspect(c) for c in (
        [(0,1,0),(0,1,1),(1,0,1),(1,1,1),(1,1,2),(1,2,2),(2,0,1)],
        [(0,0,0),(0,0,1),(0,1,1),(0,2,1),(0,2,2),(1,2,2),(2,2,2),(2,2,3)])]
    require(examples[0]['corner'] == 7 and examples[0]['order'] is None, examples)
    require(examples[1]['scaled'] == examples[1]['maximum'], examples)
    families = []
    for lengths in product(range(1,4), repeat=4):
        a,b,c,d = lengths
        for word, sizes, missing in [((0,1,0,1), lengths, None),
                                     ((0,1,1,0), (a,b,d,c), (1,0)),
                                     ((1,0,0,1), (b,a,c,d), (0,1))]:
            row = inspect(path(word, sizes))
            require(set(row['arrows']) == {(0,1),(1,0)}-{missing}, row)
            require(row['fixed']-row['scaled'] == (min(a*d,b*c) if missing is None else 0), row)
            if max(lengths) == 1:
                families.append(row)
    for lengths in product(range(1,3), repeat=6):
        for cut in (None,0,1,2):
            row = inspect(star(lengths, cut))
            require(set(row['arrows']) == {((i-1)%3,i) for i in range(3) if i != cut}, row)
            require(row['fixed']-row['scaled'] == (
                min(prod(lengths[:3]),prod(lengths[3:])) if cut is None else 0), row)
            if max(lengths) == 1:
                families.append(row)
    data = dict(kurz=examples, unit_families=families, planar=census(2,9),
                spatial=census(3,8), path_cases=3*3**4, star_cases=4*2**6,
                checks=checks, failures=0)
    return (json.dumps(data, indent=2, sort_keys=True)+'\n').encode()


if __name__ == '__main__':
    cert = Path(__file__).with_name('PERFECT_POLYCUBE_OBSTRUCTION_CERT.json')
    payload = run()
    if sys.argv[1:] == ['--check']:
        if cert.read_bytes() != payload:
            raise SystemExit('certificate mismatch')
    elif len(sys.argv) == 1:
        cert.write_bytes(payload)
    else:
        raise SystemExit('expected no arguments or --check')
    print(f'PY_CHECKS={checks} PY_FAILURES=0')
    print(f'CERT_SHA256={sha256(payload).hexdigest()}')

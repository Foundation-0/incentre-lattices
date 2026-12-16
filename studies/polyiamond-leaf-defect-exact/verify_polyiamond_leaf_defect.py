"""Translation classes of triangular animals, followed by edge-subset enumeration."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys

OUTPUT = Path(__file__).with_name("POLYIAMOND_LEAF_DEFECT_CERT.json")
U, D = 0, 1
STEPS = ((0, -1), (-1, 0), (0, 0))
checks = Counter()


def check(label, condition):
    if not condition:
        raise ArithmeticError(label)
    checks[label] += 1


def adjacent(p):
    x, y, d = p
    sign = 1 - 2*d
    for dx, dy in STEPS:
        yield (x + sign*dx, y + sign*dy, 1-d)


def vertices(p):
    x, y, d = p
    return ((x+1, y), (x, y+1), (x+d, y+d))


def cross(p, q):
    return p[0]*q[1] - p[1]*q[0]


def chain(points):
    stack = []
    for p in points:
        while len(stack) > 1:
            a, b = stack[-2:]
            if cross(a, b) + cross(b, p) + cross(p, a) > 0:
                break
            stack.pop()
        stack.append(p)
    return stack[:-1]


@lru_cache(None)
def geometry(cells):
    points = sorted({v for p in cells for v in vertices(p)})
    hull = chain(points) + chain(reversed(points))
    area = sum(cross(hull[i-1], p) for i, p in enumerate(hull))
    lines = [(y, x, -x-y) for x, y in points]
    supports = (tuple(map(max, zip(*lines))),
                tuple(-min(col) for col in zip(*lines)))
    return area, supports, hull


def hex_area(lines):
    (y, x, neg_low), (neg_y, neg_x, high) = lines
    w, h = x + neg_x, y + neg_y

    def clipped(t):
        return (t*t - max(0, t-w)**2 - max(0, t-h)**2
                + max(0, t-w-h)**2)

    return clipped(high + neg_x + neg_y) - clipped(-neg_low + neg_x + neg_y)


def radius(lines, d, i):
    return sum(lines[1-d]) - lines[1-d][i] - lines[d][i]


def normalize(cells):
    a = min(x for x, _, _ in cells)
    b = min(y for _, y, _ in cells)
    return frozenset((x-a, y-b, d) for x, y, d in cells)


def graph(cells):
    return tuple((p, q, i) for p in sorted(cells) if p[2] == U
                 for i, q in enumerate(adjacent(p)) if q in cells)


def trees(cells):
    for edges in combinations(graph(cells), len(cells)-1):
        groups = {p: {p} for p in cells}
        for a, b, _ in edges:
            if b in groups[a]:
                break
            joined = groups[a] | groups[b]
            for p in joined:
                groups[p] = joined
        else:
            yield edges


def cost(m, r):
    return min(m, 2)*r - int(m >= 2)


def examine(cells, edges, stats):
    area, lines, hull = geometry(cells)
    check("support_hexagon", area <= hex_area(lines))
    incidence = {p: [] for p in cells}
    counts = [0]*3
    for a, b, i in edges:
        incidence[a].append(i)
        incidence[b].append(i)
        counts[i] += 1
    leaves = {p: (p[2], row[0]) for p, row in incidence.items() if len(row) == 1}
    mult = Counter(leaves.values())
    n = len(cells)
    down = sum(d for _, _, d in cells)
    q = sum(i*j for i, j in combinations(counts, 2))
    correction, rem = divmod((n-1)**2 - 1 + (n-2*down)**2, 4)
    check("integral", rem == 0)
    psi = n + q - correction
    gap = psi - area
    check("leaf", gap >= max(0, len(leaves)-6))
    stats["trees"] += 1
    stats["extra_contacts"] += int(len(graph(cells)) > n-1)
    stats["leaves"] += len(leaves)
    budgets = {}
    for d in (U, D):
        base, fixed, _ = geometry(frozenset(p for p in cells if p[2] != d))
        w = base
        loss = 0
        for i in range(3):
            m = mult[d, i]
            r = radius(fixed, d, i)
            w += cost(m, r)
            excess = max(0, m-2)
            missing = (down if d == U else n-down) - counts[i]
            loss += excess*missing + excess*(excess+1)//2
        check("classical", area <= w <= psi-loss)
        budgets[d] = w, fixed
    details = []
    gains = {}
    for p, (d, i) in sorted(leaves.items()):
        m = mult[d, i]
        smaller, after, _ = geometry(cells - {p})
        price = (down if d == U else n-down) + 1 - counts[i]
        gains[p] = price - (area-smaller)
        delta = lines[d][i] - after[d][i]
        check("support", delta in (0, 1) and all(
            lines[e][j] == after[e][j] for e in (U, D) for j in range(3)
            if (e, j) != (d, i)))
        slack = radius(after, d, i) + smaller - area
        check("corner", slack >= 0)
        w, fixed = budgets[d]
        r = radius(fixed, d, i)
        if m == 1 and lines[d][i] == fixed[d][i]:
            check("singleton", area < w and area-smaller < r)
        if m == 2 and after[d][i] == fixed[d][i]:
            check("survivor", smaller <= w-r)
            stats["survivor_savings"] += 1
        if m <= 2:
            check("qualified", slack <= w-area <= gap)
        if gap == 0:
            check("sharp", slack == 0)
        if slack > gap:
            stats["unqualified_failures"] += 1
        details.append(dict(cell=p, multiplicity=m, side=i+1, slack=slack,
                            remaining_area=smaller))
    for (d, i), m in mult.items():
        if m < 2:
            continue
        def height(p):
            x, y, _ = p
            return (1-2*d)*(y, x, -x-y)[i]
        low = min((p for p in leaves if leaves[p] == (d, i)), key=height)
        check("lower_fixed", geometry(cells - {low})[1] == lines)
        for other, (e, j) in leaves.items():
            if d != e and i != j:
                check("fork_gain", gains[low] + gains[other] >= 1)
    return dict(area=area, hull=hull, psi=psi, defect=gap, leaves=len(leaves),
                edge_counts=counts, leaf_data=details,
                up_degrees=sorted(len(row) for p, row in incidence.items() if p[2] == U),
                cells=sorted(cells))


def witness(cells):
    edges, = trees(cells)
    return examine(cells, edges, Counter())


def run():
    layer = {frozenset({(0, 0, d)}) for d in (U, D)}
    rows = []
    for n in range(2, 9):
        layer = {normalize(shape | {q}) for shape in layer
                 for p in shape for q in adjacent(p) if q not in shape}
        row = Counter(n=n, figures=len(layer))
        for shape in layer:
            for edges in trees(shape):
                examine(shape, edges, row)
        check("minimal", row["unqualified_failures"] == (6 if n == 8 else 0))
        rows.append(row)
    core = {(0, 0, U), (1, 0, U), (2, 0, U), (0, 1, U)}
    star = frozenset(core | {q for p in core for q in adjacent(p)})
    comb = frozenset({(0, 1, U), (0, 2, U)} |
                     {(1, y, U) for y in range(3)} | {(0, y, D) for y in range(3)})
    equality, obstruction = witness(star), witness(comb)
    check("equality", (equality["area"], equality["psi"], equality["leaves"],
                       equality["up_degrees"]) == (18, 19, 7, [3]*4))
    target = (1, 1, U)
    selected, = [p for p in obstruction["leaf_data"] if p["cell"] == target]
    check("obstruction", selected["multiplicity"] == 3 and selected["slack"] == 2
          and obstruction["defect"] == 1 and selected["remaining_area"] == obstruction["area"])
    cut = witness(star - {(-1, 1, D)})
    check("strict", cut["defect"] > cut["leaves"]-6)
    moved = witness((comb - {target}) | {(0, 0, U)})
    check("restored", all(p["slack"] <= moved["defect"] for p in moved["leaf_data"]))
    check("coverage", rows[-1]["unqualified_failures"] > 0 and checks["survivor"] > 0)
    return dict(enumeration=rows, equality=equality, obstruction=obstruction,
                cut=cut, moved=moved, checks=dict(checks), total=sum(checks.values()), failures=0)


if __name__ == "__main__":
    result = run()
    data = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    if sys.argv[1:] == ["--check"]:
        if OUTPUT.read_bytes() != data:
            raise SystemExit("certificate mismatch")
    elif sys.argv[1:]:
        raise SystemExit("expected no arguments or --check")
    else:
        OUTPUT.write_bytes(data)
    print(result["total"], "checks, 0 failures", sha256(data).hexdigest())

"""Recompute the certificate with the standard library. Use --emit for JSON."""

import ast
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import extensions
import geometry as geo
import lattice
import motion
import mutants
import oracle
import rigidity
import shell


class Checks:
    def __init__(self):
        self.total = self.cross = 0

    def equal(self, got, expected, context, independent=False):
        if got != expected:
            raise AssertionError((context, got, expected))
        self.total += 1
        self.cross += int(independent)

    def audit(self, points, gaussian=False):
        record = geo.audit(points, gaussian)
        self.equal(record, oracle.audit(points, gaussian), points, True)
        return record


def controls(check):
    witnesses = []
    for n, points in enumerate(geo.SMALL, 4):
        counts = geo.validate(points)
        check.equal(counts, oracle.validate(points), n, True)
        witnesses.append({"points": points, "histogram": {int(k): v for k, v in counts.items()}})
    check.equal(witnesses[-1]["histogram"], {1: 1, 3: 4, 4: 5, 7: 6, 13: 7, 19: 2, 21: 3}, "seed")
    square = ((0, 0), (-1, 0), (0, -1), (-1, 1), (1, 1), (-2, -1))
    check.equal(geo.validate(square, True), oracle.validate(square, True), "Gaussian six", True)
    cases = {
        "line": (((0, 0), (1, 0), (2, 0), (3, 0)), (4, 0)),
        "circle": (((0, 0), (2, 0), (0, 1), (1, -1)), (0, 1)),
        "forum": (geo.FORUM, (1, 2)),
        "regular hexagon": (shell.UNITS, (0, 15)),
        "wrong spectrum": (shell.SHARP, (0, 0)),
    }
    for name, (points, defects) in cases.items():
        h, c, q = check.audit(points)
        check.equal((c, q), defects, name)
        check.equal(sorted(h.values()) == list(range(1, len(points))),
                    name in ("line", "circle", "forum"), name)
        for fn in (geo.validate, oracle.validate):
            try:
                fn(points)
            except AssertionError:
                check.total += 1
            else:
                raise AssertionError(("accepted control", name))
    check.equal(dict(check.audit(shell.SHARP)[0]), dict(shell.hist(shell.SHARP)), "sharp", True)
    return {"eisenstein": witnesses, "gaussian_six": square,
            "rejected": {k: v for k, (_, v) in cases.items()}}


def rigidity_checks(check):
    results = {}
    for seed in (geo.SEED, geo.FORUM):
        n = len(seed)
        records = []
        releases = [None]
        if n == 8:
            releases.extend(combinations(range(n), 2))
        for edge in releases:
            split = () if edge is None else (edge,)
            rank, factor = rigidity.certify(seed, split)
            check.equal(factor is not None, True, (n, edge))
            primal, dual = motion.tangent(seed, edge)
            check.equal(primal, 2*n - 4, edge)
            if edge is None:
                check.equal(rank, {8: 81, 9: 114}[n], n)
            records.append({"free_edge": edge, "minor_rank": rank, "factor": factor,
                            "velocity_rank": primal, "gale_rank": dual})
        results[n] = {"points": seed, "top_colour": motion.top_colour(seed),
                      "certificates": records}
    return results


def extension_checks(check):
    seed = geo.SEED
    rational, groups = extensions.census(seed)
    reference, labels = oracle.census(seed)
    check.equal(rational, reference, "rational candidates", True)
    check.equal(groups, labels, "irrational candidates", True)
    check.equal(len(rational), 696, "rational")
    summary = oracle.summary(groups)
    check.equal(summary, {"irrational": 2092, "by_cost": {6: 2092},
                          "six_pairs": 0, "max_rational": 1}, "irrational")
    singles = [p for p in sorted(rational) if check.audit(seed + (p,))[1:] == (0, 0)]
    found = extensions.extensions(seed, singles)
    other = oracle.compatible_sets(seed, singles)
    check.equal(set(found), set(other), "marked supersets", True)
    for added, cost in found.items():
        check.equal(cost, other[added], added, True)
        if len(added) > 1:
            h, c, q = check.audit(seed + added)
            check.equal((len(h), c, q), (7 + cost, 0, 0), added)
    table = Counter((len(x), v) for x, v in found.items())
    check.equal(table, {(1, 2): 2, (1, 3): 3, (1, 4): 4, (1, 5): 19, (1, 6): 296,
                        (2, 3): 3, (2, 4): 4, (2, 5): 13, (2, 6): 6,
                        (3, 4): 1, (3, 5): 8, (3, 6): 10, (4, 6): 5}, "extension table")
    extra = ((-3, 4), (-1, 5), (1, 3), (4, 1), (5, -2))
    h, c, q = check.audit(seed + extra)
    check.equal((len(h), c, q), (14, 0, 0), "attainment at thirteen")
    return {"rational_candidates": len(rational), "irrational_before_position_test": summary,
            "rational_extension_counts": [[k, r, v] for (k, r), v in sorted(table.items())],
            "minimisers": {k: [[[str(a), str(b)] for a, b in x]
                                for x, cost in sorted(found.items()) if len(x) == k and cost == r]
                           for k, r in ((1, 2), (2, 3), (3, 4), (4, 6))},
            "added_for_thirteen": extra}


def bounded(check):
    results = []
    for n, limit, gaussian, total in ((5, 20, True, 34), (7, 40, True, 67),
                                      (8, 81, False, 2938), (9, 81, False, 4859)):
        records = Counter()
        hits = Counter()
        target = lattice.shape(geo.SEED if n == 8 else geo.FORUM)
        for points in lattice.spectra(n, limit, gaussian):
            h, c, q = check.audit(points, gaussian)
            check.equal(sorted(h.values()), list(range(1, n)), "spectrum")
            diameter = int(max(h))
            check.equal(geo.norm(points[1], gaussian), diameter, "diameter")
            records[diameter, c, q] += 1
            if c + q <= (3 if n == 9 else 0):
                check.equal(lattice.shape(points), target, "similarity")
                hits[diameter, c, q] += 1
        check.equal(sum(records.values()), total, ("rooted copies", n))
        expected = {8: {(21, 0, 0): 6, (63, 0, 0): 6}, 9: {(21, 1, 2): 2, (63, 1, 2): 2}}
        check.equal(hits, expected.get(n, {}), ("threshold", n))
        cutoff = limit if gaussian else 21
        prefix = {k: v for k, v in records.items() if k[0] <= cutoff}
        check.equal(prefix, oracle.palette_counts(n, cutoff, gaussian), ("palettes", n), True)
        results.append({"n": n, "lattice": "square" if gaussian else "triangular",
                        "diameter_squared_bound": limit, "rooted_spectra": total,
                        "palette_replay_bound": cutoff, "palette_replay_count": sum(prefix.values()),
                        "max_defects": 3 if n == 9 else 0,
                        "rooted_hits": [[*key, v] for key, v in sorted(hits.items())]})
    return results


def main():
    checks = Checks()
    for path in sorted(HERE.glob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        forbidden = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)
                     or (isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"))
                     or (isinstance(node, ast.Name) and node.id == "float")]
        checks.equal(forbidden, [], path.name)
    report = {"controls": controls(checks), "rigidity": rigidity_checks(checks),
              "extensions": extension_checks(checks), "shell": shell.run(),
              "sharp_example": shell.SHARP, "mutants_rejected": mutants.run(),
              "diameter_search": bounded(checks)}
    checks.equal(len(report["mutants_rejected"]), 17, "mutants")
    report["checks_total"] = checks.total
    report["crosschecks"] = checks.cross
    data = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    if sys.argv[1:] == ["--emit"]:
        sys.stdout.write(data)
    elif sys.argv[1:]:
        raise SystemExit("expected no arguments or --emit")
    elif data.encode() != (HERE / "ERDOS_217_CERT.json").read_bytes():
        raise AssertionError("certificate mismatch")
    else:
        print(f"PASS {checks.total} checks, {checks.cross} independent comparisons, 17 mutants rejected")


if __name__ == "__main__":
    main()

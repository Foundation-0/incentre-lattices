"""Recompute the finite certificate. No network, randomness or optional libraries."""

import ast
import json
import sys
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import circle
import lattices
import oracle
import progressions as ap
import scores
import weighted


def require(test, message):
    if not test:
        raise AssertionError(message)


def source_checks():
    for path in ROOT.glob("*.py"):
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            require(not isinstance(node, ast.Assert), "bare assertion")
            if isinstance(node, ast.Constant):
                require(not isinstance(node.value, (float, complex)), "inexact constant")


def boards():
    rows = []
    for n, hexagonal, size, k in [(5, False, 8, 6), (5, False, 9, 7),
                                  (6, False, 10, 6), (6, False, 11, 7),
                                  (7, False, 13, 7), (7, True, 12, 7)]:
        row = dict(side=n, hexagonal=hexagonal, polygon=k, threshold=size+1)
        for depth, key in [(size, "below"), (size+1, "at")]:
            pair, witness = lattices.census(n, hexagonal, depth, k)
            independent = oracle.grid(n, hexagonal, depth, k)
            require(pair == independent and pair[0] > 0, "board census")
            require((pair[1] > 0) == (depth == size), "transition")
            row[key] = pair
            if witness:
                points = [tuple(p) for p in witness]
                require(all(oracle.cross(*t) for t in combinations(points, 3)), "line")
                require(not oracle.contains_polygon(points, k), "polygon")
                row["witness"] = witness
        rows.append(row)
    return rows


def validate_word(word, size, colours):
    require(len(word) == size and len(set(word)) == colours, "length or palette")
    hist = oracle.profile(word)
    require(sum(hist[:2]) == 0, "interval progression")
    collisions = [ap.repeated(word, e) for e in ap.intervals(size)]
    require(hist[2:] == [collisions.count(1), collisions.count(0)], "pair histogram")
    return hist


def colourings():
    solutions, visits = ap.extensions()
    require(len(solutions) == 2 and len(ap.SEED) == 97, "repair count")
    validate_word(ap.SEED, 97, 8)
    repaired = []
    for slot, word in solutions:
        require(slot == 98 and word[-1] == '4', "insertion")
        edits = [[i, c] for i, (c, d) in enumerate(zip(word, ap.SEED), 1) if c != d]
        require(len(edits) == 4, "repair distance")
        repaired.append(dict(word=word, edits=edits, counts=validate_word(word, 98, 8)))
    words = ap.interval_words()
    profiles = [validate_word(words[k], n, k) for k, n in [(3, 12), (4, 22), (5, 35), (6, 53)]]
    records = ap.frontier(48)
    modular = []
    for k, p, m in records["records"] + [[102, 21727, 213]]:
        word = ap.power_word(p, m, k)
        counts = oracle.circular_bits(word)
        if p <= 991:
            require(oracle.cyclic(word) == counts, "bit planes")
        require(len(set(word)) == k and sum(counts) == p*(p-1) and not any(counts[:2]),
                "modular progression")
        modular.append([k, p, m, counts])
    chain = [[k, len(words[k])] for k in (3, 4, 6)] + [[8, len(solutions[0][1])]]
    chain.extend([k, 3*p] for k, p, _, _ in modular if k in (11, 16, 20, 26, 30, 48, 102))
    chain.append([5*48, len(words[5])*3217])
    require([48, 3217, 67] in records["records"], "final product")
    previous = 4
    for k, stop in chain:
        require(stop > previous and 4**6*k**13 <= 3**13*previous**6, "base interval")
        previous = stop
    require(previous >= 4*21727 and 102**13 > 21727**6 and 102**41 < 21727**19, "induction")
    return dict(repairs=repaired, nodes_by_edits_left=visits, input_profiles=profiles,
                cosets=records, modular=modular, chain=chain)


def controls(data, grids):
    killed = []

    def reject(name, action, reason):
        try:
            action()
        except AssertionError as exc:
            require(str(exc) == reason, name+" wrong diagnostic")
            killed.append(name)
            return
        raise AssertionError(name+" survived")

    def dependency(points, coefs):
        require(all(coefs) and sum(coefs) == 0 and
                all(sum(p[i]*c for p, c in zip(points, coefs)) == 0 for i in range(2)),
                "affine kernel")

    for row in grids:
        pts = row["witness"][:4]
        v = lattices.circuit(pts)
        dependency(pts, v)
        reject("minor sign "+str(len(killed)+1),
               lambda: dependency(pts, (-v[0],)+v[1:]), "affine kernel")

    good = data["repairs"][0]["word"]
    for i in range(6):
        swapped = good[:i]+good[i+1]+good[i]+good[i+2:]
        require(sorted(swapped) == sorted(good) and swapped != good, "matched counts")
        reject("swap "+str(i+1), lambda: validate_word(swapped, 98, 8), "interval progression")
    reject("append only", lambda: validate_word(ap.SEED+'4', 98, 8), "interval progression")
    reject("premature cutoff", lambda: weighted.check_cutoff(21), "deficit cost")
    reject("merge zero at 71", lambda: ap.power_word(71, 7, 10), "invalid cosets")
    reject("even subgroup", lambda: ap.power_word(71, 10, 7), "invalid cosets")
    reject("composite base", lambda: ap.power_word(21729, 213, 102), "domain")
    bad = ap.power_word(71, 7, 11)
    bad[0] = 1
    require(oracle.cyclic(bad)[1] > 0, "zero must be fresh")
    square = [(0, 0), (0, 4), (4, 0), (4, 4)]
    interior = square[:3]+[(1, 1)]
    for points, expected in [(square, True), (interior, False)]:
        v = lattices.circuit(points)
        dependency(points, v)
        require((sum(x > 0 for x in v) == 2) == expected and
                oracle.contains_polygon(points, 4) == expected, "four-point controls")
    require(len(killed) >= 12, "mutant count")
    return dict(rejected=killed, zero_merged=oracle.cyclic(bad),
                unedited=oracle.profile(ap.SEED+'4'), reversed=validate_word(good[::-1], 98, 8))


def main():
    source_checks()
    grids = boards()
    small = {str(s): [circle.test_capacity(s, r) for r in range(3, s+1)] for s in range(3, 10)}
    pts = lattices.two_blocks()
    require(len(pts) == 32 and oracle.chain_maximum(pts) == 6, "cup-cap capacity")
    example = dict(ordinates=[y for _, y in pts], convex_counts=lattices.balanced_counts(pts))
    require(example["convex_counts"][6] > 0, "hexagon")
    data = colourings()
    result = dict(grids=grids, two_blocks=example, circular_visits=small, comparison=weighted.check_cutoff(),
                  colourings=data, controls=controls(data, grids), score_checks=scores.exercise())
    rendered = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if sys.argv[1:] != ["--emit"]:
        require(len(sys.argv) == 1, "expected no arguments or --emit")
        require(rendered.encode() == (ROOT/"ERDOS_107_160_CERT.json").read_bytes(), "certificate")
    sys.stdout.write(rendered)


if __name__ == "__main__":
    main()

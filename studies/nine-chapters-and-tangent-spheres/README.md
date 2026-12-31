# The Nine Chapters rule and touching balls

Two old statements, each checked exactly against numbers this repository already prints.

**Status: study, 3 December 2026. Label: KNOWN mathematics, re-checked (finite checks, exact arithmetic). Nothing here is claimed as new and nothing claims priority. No person has reviewed it. It changes no result, label, checker or certificate of the repository; it only reads three files.**

## A. A rule from the Nine Chapters returns the dot

The *Nine Chapters on the Mathematical Art*, the classical Chinese mathematical text, asks in chapter 9, problem 16, for the circle inscribed in a right triangle with short sides 8 and 15. It answers 6 and gives the rule:

> diameter = twice the product of the two short sides, divided by the sum of all three sides.

The incentre drawing is a square with both diagonals. Each of its four triangles is a right triangle, so the rule applies. For the repository's setup, a square of side 2:

| Quantity | What the rule gives | Where the repository states it |
|---|---|---|
| Diameter of the inscribed circle | 2√2 − 2 | `research/1-mechanics.md`: "Every bar has length 2R = 2√2 − 2" |
| Distance of its centre from the centre of the square | 2 − √2 | `research/1-mechanics.md`: "t* = 2 − √2" |
| Hole between the balls of one square, over the ball radius | √2 − 1 | `research/2-chemistry.md`, Finding 4: 0.4142 in the square, cube and tesseract rows |

Three further facts are checked.

- The centre found by the rule is the same distance, √2 − 1, from the base and from every one of the 2(n − 1) walls of the pyramid over a facet of the n-cube, for n = 2 to 8. So the two-dimensional rule fixes the dot in every dimension checked.
- For a square of side 2 the hole between the balls has radius (√2 − 1)², so hole over ball is √2 − 1: the ratio equals the ball radius.
- The rule agrees with the shorter form "sum of the two short sides minus the long side" on 315 right triangles with whole sides.

## B. The tangent-sphere relation returns the simplex rows of the radius-ratio table

When n + 2 balls in n dimensions are mutually tangent, their signed curvatures (positive 1/r for externally tangent balls, and negative −1/R for an enclosing ball tangent internally to the others) satisfy

> (sum of the signed curvatures)² = n × (sum of the squared curvatures).

For example, in n = 2 an enclosing circle tangent to three mutually tangent unit circles has radius 1 + 2/√3 and enters with negative curvature −1/(1 + 2/√3). Take n + 1 externally tangent balls of radius 1 and the small ball of radius r externally tangent to all of them in the hole between them; every curvature is positive (1 and 1/r), and the relation reduces to

> (n + 1)(r + 1)² = 2n.

| n | (r + 1)² | r to four places | Row of the table under Finding 4, `research/2-chemistry.md` | `results/radius-ratio/certificate.json` |
|---|---|---|---|---|
| 2 | 4/3 | 0.1547 | triangle (2D): 0.1547 | not in the certificate |
| 3 | 3/2 | 0.2247 | tetrahedron: 0.2247 | 0.22474487 |
| 4 | 8/5 | 0.2649 | 5-cell: 0.2649 | 0.26491106 |

The check derives the reduced form two ways for n = 2 to 12: from the relation above, and from the coordinates of n + 1 touching unit balls. The two agree. The stored certificate values lie within the certificate's own tolerance of 0.000001.

Written as (r + 1)² = 2 − 2/(n + 1), the same equation shows where the simplex family goes. The ratio rises with the dimension toward √2 − 1 and never reaches it. The cube family sits at exactly √2 − 1 in every dimension, which is the value from part A. The simplex value first prints as 0.4142 in dimension 11,124.

## How this relates to the repository's theorem

`results/radius-ratio/PROOF.md` proves hole/ball = 2D/e − 1 for the polytope of dots, with edge e and circumradius D. For a simplex of dots that formula is the equation in part B. So part B adds no mathematics to the theorem. It is a second route to three rows, and it applies only to the simplex rows, because only there does every ball touch every other. The arithmetic is exact, where `radius_ratio.py` uses linear programming with a tolerance.

Part A is likewise the classical inradius of a right triangle. What it adds is the observation that the repository's founding value is the direct output of a rule in one of the oldest surviving mathematical texts.

## Evidence for each statement

| Statement | Evidence |
|---|---|
| Every number and identity above | **Computed** by `historical_checks.py` in exact arithmetic. In the repository's terms: VERIFIED (finite check) for the ranges stated, of KNOWN mathematics. |
| The values quoted from this repository | **Read from the files** by the check at run time. If a quoted value or sentence changes, the check fails. |
| The Nine Chapters problem, its answer and its rule | **Source-checked** on 3 December 2026 for the study this note comes from, in the Chinese text at https://zh.wikisource.org/wiki/九章算術. The check does not read that text. |
| The relation for four touching circles: Descartes, 1643, restated by Soddy, 1936 | **Source-checked** for the same study, at https://en.wikipedia.org/wiki/Descartes%27s_theorem and https://en.wikipedia.org/wiki/Soddy%27s_hexlet. |
| Its forms for spheres (Soddy, 1936) and for n dimensions (Gosset, 1937) | **Recalled**, not checked. |
| The Nine Chapters was compiled by about the first century CE | **Recalled**, not checked. |
| The form "sum of the short sides minus the long side" is in Liu Hui's commentary of 263 | **Recalled**, not checked. |
| 0.155, 0.225 and 0.414 are the textbook radius-ratio limits of crystal chemistry (Goldschmidt; Pauling's rules) | **Recalled**, not checked. `research/2-chemistry.md` already compares its values with these limits. |

No prior-work search was made for the observation in part A that this construction's dot is the Nine Chapters incircle. "Not searched" is not "new": the inradius of a right triangle is elementary.

Source study: [Foundation-0/hist0ria, pull request 1](https://github.com/Foundation-0/hist0ria/pull/1) (`excavations/other-houses`, check 3, and `excavations/transformed-fits`, case F8).

## Files

| File | What it is |
|---|---|
| `historical_checks.py` | The check. Python standard library only: whole numbers, exact fractions, exact arithmetic in Q(√2), certified decimal brackets. No floating point. |
| `test_historical_checks.py` | Known answers and must-fail controls. Prints nothing when everything passes. |
| `certificate.json` | What the check produces, with a SHA-256 of the payload and of the script. |

## Run it

From the repository root. No packages are needed.

```bash
python3 -I -B studies/nine-chapters-and-tangent-spheres/historical_checks.py --check
python3 -I -B studies/nine-chapters-and-tangent-spheres/test_historical_checks.py
python3 -I -B studies/nine-chapters-and-tangent-spheres/historical_checks.py --corrupt list
python3 -I -B studies/nine-chapters-and-tangent-spheres/historical_checks.py --corrupt square-side
```

The first recomputes everything and compares the result byte for byte with `certificate.json`; it prints one line starting `PASS HISTORICAL_CHECKS`. The second prints nothing on success. The last is a must-fail control: it changes one input and must exit with status 1. There are eleven such controls, and the test file runs them all. Everything passes in the same way under `python3 -I -O -B` and `python3 -I -B -W error`, and finishes in about a second.

## Limits

- The check is arithmetic. It does not check who first stated what; the table above says how each attribution was obtained.
- Finite ranges: dimensions 2 to 8 for the walls of the pyramid and for the cube family, 2 to 12 for the simplex family. The general statements are elementary but are not proved here.
- It is not part of `make verify`, and it is not listed in `certificates/` or `commitment/`.
- The certificate binds the hash of `historical_checks.py`. After an edit to the script, run it with `--write`.

## AI assistance

Written and checked by Claude Fable 5.2, an AI model by Anthropic, under direction. No person has verified it.

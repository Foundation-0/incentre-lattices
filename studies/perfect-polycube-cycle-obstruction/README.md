# Cycle obstructions for perfect polycubes

Ahraz Arifuddin

A face-connected set of unit cubes is **tight** when the coordinate widths of
its lower corners sum to the number of cubes minus one. Color each adjacency
by its axis. Draw an arrow from color i to color j when two i-edges occur at
different j-heights. A source therefore fixes one height for each other
active color, so a cut perpendicular to the source separates whole colors.

For a tight set, perfection requires every coordinate projection of the
corner hull to attain the product of the corresponding widths after scaling
by the factorial of the projection dimension. The examples below show why
both the planar and spatial tests matter. The last column compares the hull
of the **cubes** with its fixed-width bound, both scaled by six.

| Kurz example | Widths | Dependency | Doubled areas (xy, yz, zx) | Sixfold corner volume | Sixfold cube volume / bound |
| --- | --- | --- | --- | --- | --- |
| p. 55, six cells | 2, 1, 2 | x ↔ z, z → y | 2, 2, 3 | 4 | 61 / 64 |
| p. 55, seven cells | 2, 2, 2 | x → y → z → x | 4, 4, 4 | 7 | 85 / 86 |
| p. 56, eight cells | 2, 2, 3 | z → x, z → y | 4, 6, 6 | 12 | 108 / 108 |

The six-cell example loses one unit of doubled area, which costs three
units in the last column. The seven-cell example loses one unit entirely
in the corner volume. The eight-cell path attains the maximum even though
no layer spans both transverse directions.

## Proof scope

The Lean package proves source elimination for finite axis lists and
factorization of the recursive join valuation for every projection mask.
It proves the balanced-width bounds in dimensions two and three and checks
the displayed examples by integer determinants and supporting planes.
Moving one endpoint of the seven-cell star breaks one arrow and restores
the bound in each of three ways. Two analogous controls repair the
alternating five-cell path in the plane.

The general identification of the join valuation with geometric hull
volume and the unrestricted classification of perfect polycubes remain
outside this formalization. The audit lists all 157 theorems.

## Finite verification

The verifier independently computes the hull of all cube vertices and
compares it with the extrusion formula from the corner hull and its
projections. It grows tight sets by adding a cell beyond a bounding face,
identifying translations, axis permutations and reflections. It checks
419 planar classes through nine cells and 1,516 spatial classes through
eight cells. In this census, acyclicity predicts fixed-width equality,
and adding balance predicts maximality.

The verifier also checks 243 four-run paths with run lengths 1–3 and
256 three-arm stars with segment lengths 1–2, including matched controls.
The certificate records the census totals, unit cases and the seven- and
eight-cell examples. The six-cell example is checked separately in Lean.

Run from this directory with Python 3 and Lean 4.36.0.

```sh
python3 -I -B verify_perfect_polycube_obstruction.py --check
sha256sum -c SHA256SUMS
cd lean
lake build
lake env leanchecker --fresh PerfectPolycubeCycleObstruction
lake env leanchecker --fresh PerfectPolycubeCycleObstruction.Audit
```

## Sources

- Sascha Kurz, [*Polyominoes with maximum convex hull: a diploma thesis and beyond*](https://arxiv.org/abs/2612.18485v1), §§II.5 and II.11, problem 1. The examples are on pp. 55–56.
- [mgpai22/math, *Counting polycubes of maximum convex hull volume*](https://github.com/mgpai22/math/tree/main/math-sprint/results/perfect-polycubes), research draft. The height-dependency graph, acyclicity criterion and source-cut argument follow this work.

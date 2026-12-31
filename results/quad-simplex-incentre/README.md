# Quadrilateral and simplex subdivision invariants

This note collects exact identities for cutting a quadrilateral along its diagonals, and for cutting a triangle, tetrahedron or d-simplex by joining an inner point to its vertices, once or repeatedly. The incentre is one choice of that point.

Labels: PROVEN for the statements in [`formal/IncentreQuadSimplex.lean`](../../formal/IncentreQuadSimplex.lean), VERIFIED for the finite exact checks in [`quad_simplex_check.py`](quad_simplex_check.py). Most of the mathematics is KNOWN. No literature search was made for this note, so nothing here is claimed as new.

Notation: `n = d + 1`, `W` is the sum of the weights `w_i`, `S(XYZ)` is signed area, and the inner point is `P = (sum w_i V_i) / W`. Cell `i` replaces vertex `V_i` by `P`.

## Proved in Lean

| Theorems | Statement | Status |
|---|---|---|
| `quad_defect` | for any five points, `S(ABP) S(CDP) - S(BCP) S(DAP) = S(ACP) S(BDP)` | elementary identity; prior art not searched |
| `quad_cross_ratio`, `inter_on_diagonals`, `quad_cross_ratio_any_four_points` | the two products agree if `P` lies on line AC or on line BD, in particular at the intersection of the diagonals | KNOWN |
| `area2_affine`, `triangle_partition`, `triangle_ray_slide`, `tetra_partition` | affine scaling of area; signed partition of a triangle or tetrahedron by any point; the effect of sliding `P` towards a vertex | KNOWN |
| `simplex_cevian`, `simplex_partition`, `simplex_ray_slide` | for every d, cell `i` has volume `(w_i / W) Vol`, and the cells sum to `Vol`. Sliding `P` by `t` towards `V_v` keeps the total and scales every cell other than `v` by `1 - t` | KNOWN |
| `inertia_conservation`, `fractal_inertia` | the solid second moments of the cells sum to that of the parent, for every d, level k and choice of weights | KNOWN in substance |
| `fractal_cell_count`, `fractal_cell_volume`, `fractal_weight_moment`, `fractal_volume_moment`, `barycentric_uniform` | `(d+1)^k` cells at level k; volume ratio `prod w / W^k`; p-th volume moment `(sum w_i^p / W^p)^k Vol^p`; equal cells of ratio `1/(d+1)^k` at the centroid | KNOWN |
| `scatter_contraction`, `fractal_scatter_contraction` | centroid subdivision multiplies the mean vertex scatter by `(d^2+d-1)/(d+1)^2` per level: 5/9, 11/16, 19/25, 29/36, 41/49 for d = 2..6 | prior art not searched |
| `det_alt`, `det_simplex_partition`, `det_barycentric_uniform`, `det3_eq_area2` | the Laplace determinant is alternating and multilinear for every n, so the volume statements above apply to it | KNOWN |
| `orthoscheme_count`, `cube_cells_closed`, `cube_cells_recurrence`, `path_volume`, `orthoscheme_unit_volume` | `d!` axis orders; `d! (d+1)^k` cells after k levels; path simplices keep the volume of their edge matrix; determinant 1 or -1 for every order when d <= 4 | KNOWN |

`quad_defect` also gives the converse of the cross-ratio law: if the two products agree, then `S(ACP) S(BDP) = 0`, so `P` lies on one of the diagonal lines. That last step is not a separate Lean theorem.

The file uses core Lean only, with no imports and no `sorry`. It has 127 theorems, counting lemmas. The 31 main ones carry a `#guard_msgs in #print axioms` check that stops compilation if any axiom is used. CI audits all 127.

## Checked in Python only

- The quadrilateral identities on 7 named and 200 pseudo-random convex quadrilaterals, and the defect identity on 400 five-point samples.
- Ray slides at `t` = 1/7, 1/2 and 5/6 for d = 2..6.
- Cells built from coordinates up to level k = 5, 5, 4, 3, 2 for d = 2, 3, 4, 5, 6. Up to k = 5 in each of these dimensions, only the products of weights are checked.
- The matrix that replaces row `i` of the identity by the normalised weights has eigenvalues 1 (d times) and `w_i`. The mean of these matrices has eigenvalues 1 and `d/(d+1)` (d times). Checked for d = 2..6.
- Every orthoscheme of the unit d-cube has determinant 1 or -1, for d = 2..6.

The script makes 3,455 checks. Some are bookkeeping: 60 guards on the angle-doubling step, 25 factorial recurrences, 12 rational side lengths and 3 audits of its own source.

## Incentre against centroid in the plane

- The incentre cells have areas in the ratio `a : b : c`, so they are equal only for an equilateral triangle. KNOWN; checked on 4 triangles.
- Let `m` be the smallest angle of a triangle. Any interior point splits that angle, so some cell has an angle of at most `m/2`. The incentre cells have angles such as `A/2`, `B/2` and `90 + C/2` degrees, so the incentre attains `m/2`. After k levels its smallest angle is exactly `m/2^k`, the best possible for this kind of subdivision. This is a written argument, not in Lean; the first level is checked on 4 triangles.
- For the centroid, the cell kept on the longest side `c` has height `h/3^k`. With `S` the area of the triangle, the smallest angle `x` over all level-k cells satisfies `cot x >= 3^k c^2 / (4S)`, so it shrinks at least as fast as `3^-k`. Written argument, not in Lean; checked for k <= 5 on 4 triangles.

## Limits

- The Lean statements are over the integers with denominators cleared. Rational points follow by scaling. Real coordinates are not treated.
- The angle results and the eigenvalues are not in Lean, nor is the determinant of the cube orthoschemes for d > 4.
- `orthoscheme_count` counts the generated list of axis orders. Lean does not prove that the corresponding simplices tile the cube.
- Nothing here bears on the rigidity, packing or folding results in the other folders.

## Reproduce

```
lean formal/IncentreQuadSimplex.lean      # Lean 4.36.0 or 4.37.1; no output means success
python3 -I -B results/quad-simplex-incentre/quad_simplex_check.py
python3 -I -O -B results/quad-simplex-incentre/quad_simplex_check.py
python3 -I -B -W error results/quad-simplex-incentre/quad_simplex_check.py
```

The script needs only the standard library. All three modes print the same bytes, with SHA-256 `9b73557a57870de6880c6a7105e7454c04e6d075f0e5c7482213ad8a08260e9d`. This folder is not part of `make verify` or the certificate index; `.github/workflows/verify-quad-simplex.yml` runs these checks.

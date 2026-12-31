# Leaf defect on the triangular lattice

Ahraz Arifuddin

Count leaves in the chosen spanning tree. Let A be the convex hull area in unit triangles, u and d the two cell counts, and a, b, c the tree edge counts by direction. Write

    2Ψ = 3(u + d) + 2(ab + bc + ca) − u² − d²
    D  = Ψ − A.

The leaf bound is D ≥ ν − 6. The 13-cell example has four degree-three up cells, seven leaves, A = 18 and Ψ = 19. Cutting the left upper leaf leaves six leaves and D = 1.

At a leaf of multiplicity at most two, the apex slack is at most D. Multiplicity counts leaves with the same orientation and edge direction. In Kurz’s eight-cell example, deleting the middle of three parallel leaves preserves area 10. The slack is 2 and D = 1. Moving that leaf to the other end of the bottom edge gives area 11 and zero slack at every leaf.

## Proof and scope

The Lean package uses only Init. In a mixed pair of directions the two potential increments sum to k + 3, where k counts edges in the third direction. The lower repeated apex leaves its support fixed. The two area increments therefore sum to at most k + 2. At least one deletion pays for a lost leaf. The separated case follows from the two truncated quadratic bounds.

For a level singleton, the translated unit side on the maximum x + y line contributes zero to the determinant sum. Its allowance is one. This gives the unit saving in `lemma_three`.

The general theorems take geometric certificates. `leaf_inequality` uses a `Reduction` with support and area traces at each deletion and two covers at a separated node. `apex_bound` and `apex_sharp` use a `Pruning` and the latter also uses a cover. Constructing these certificates from every arbitrary embedded spanning tree remains outside the formal proof. `minimal_obstruction` derives the eight-cell lower bound from the frame counts.

`Witness.lean` checks the concrete examples directly by peeling degree-one cells, checking supporting half-planes and summing determinants. The six support lines alone can overestimate convex hull area.

## Reproduction

Run `verify_polyiamond_leaf_defect.py` with `--check` here. Omit `--check` to regenerate the certificate. The independent integer enumeration keeps translations equivalent and distinguishes rotations and reflections. It checks all 1,248 spanning trees from two through eight cells. Six leaf incidences violate the unrestricted apex bound, all at size eight.

Build the default target in `lean/`. The audit prints the dependencies of all 140 theorems. Each list is empty. Replay both `PolyiamondLeafDefect` and `PolyiamondLeafDefect.Audit` with the fresh kernel checker. The file manifest is `SHA256SUMS`.

## References

- Kurz, [arXiv:2612.18485v1](https://arxiv.org/abs/2612.18485v1), Part II, §II.8, pp. 73–85 and 109.
- mgpai22/math, [Two bounds for leaves of polyiamonds](https://github.com/mgpai22/math/tree/92e9a438a857552e271f8089a962e31e03314288/math-sprint/results/polyiamond-leaves), especially [REVIEW.md, lines 16–22](https://github.com/mgpai22/math/blob/92e9a438a857552e271f8089a962e31e03314288/math-sprint/results/polyiamond-leaves/REVIEW.md#L16-L22).

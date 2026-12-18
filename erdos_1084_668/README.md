# Missing contacts and movable unit distances

A point with eleven neighbours at the minimum distance in three dimensions
can contribute just one missing direction to the kissing count. How much
of a finite packing's surface can that one direction account for?

For [Erdős 1084](https://www.erdosproblems.com/1084), the separation
condition makes it possible to answer this locally. For
[Erdős 668](https://www.erdosproblems.com/668), bringing two points
closer than one is allowed. A whole layer can move through other layers
while keeping every unit bar. Counting the graphs loses that motion.

## Contacts in separated sets

**PROVEN in the accompanying arguments, subject to the cited theorems.**
Let $f_d(n)$ be the maximum number of unit pairs among $n$ sites at
mutual distances at least one. For every $n\ge1$, put
$D_d(n)=\tau_d n/2-f_d(n)$ and $p=1-1/d$. Then

$$
c\,n^p < D_d(n)\le C\,n^p.
$$

| Dimension | Kissing number | $c$ | $C$ |
|---|---:|---:|---:|
| 3 | 12 | 7/2 | 30 |
| 4 | 24 | 16/5 | 84 |
| 8 | 240 | 71667/10000 | 1440 |
| 24 | 196560 | 200841/10000 | 2948400 |

* [Three dimensions](contact3.md). An intersection graph of small caps
  with just one edge missing from a triangulation leaves a single
  quadrilateral. Its perimeter rules out a large exposed patch.
* [The general comparison and dimensions 4, 8 and 24](surface.md).
  Rotating a kissing configuration gives a short proof of the cap ratio
  in Bezdek's preprint. A pair of harmonic polynomials lets us count
  area at a smaller radius. The lower bounds on the limit inferior of
  $D_d(n)/n^p$ improve to 86016/10000 and 323570/10000 at 8 and 24.
* [Lattice constructions](lattice.md). Projecting a ball along a shortest
  vector counts a missing edge at the end of each occupied line.
  A generic translated zonotope gives exact counts on an infinite
  sequence. The sharp lattice asymptotics apply inside a fixed lattice.

**KNOWN.** Harborth's planar formula is $\lfloor3n-\sqrt{12n-3}\rfloor$.
[Bezdek and Khan](https://arxiv.org/pdf/1601.00145) give the general
surface-order upper estimate in Corollary 7.2, and
[Bezdek and Reid](https://arxiv.org/abs/1210.5756) give the unrestricted
three-dimensional coefficient 926/1000. [Strachan](https://arxiv.org/abs/2609.31331)
gives the FCC asymptotic coefficient $6\sqrt[3]2$ and small-order
results. The unrestricted sharp constants and the existence of the
corresponding limits are left open.

## Congruence in the plane

**VERIFIED finite classification using a published graph list.**
[The table and proof](plane.md) start with
[Alexeev, Mixon and Parshall, Theorem 1(c)](https://arxiv.org/pdf/2412.11914v2).
At 6, 8, 9, 10, 11, 12 and 21 points there are continuum many
maximisers up to congruence. At 14, 17, 18, 19 and 20 points the counts
are 3, 14, 35, 6 and 2 respectively. All other orders through 21
have just one. At 18 points one graph gives two distinct classes with
the same distance multiset. Only 34 of the 35 classes can be separated
by that test. The per-site sums distinguish the remaining pair.

[Extending the 21-point sets](extension.md) gives exactly 45 classes
with 60 unit distances and a degree-three site on 22 points.
[The infinite construction](motion.md) gives arbitrarily highly connected
graphs with independent motions and vanishing relative loss. Whether the
number of exact maximisers tends to infinity remains open.

## Exact replay

Use Python 3.11 or later in this directory. No packages are required.

```sh
python3 -I -B verify.py | cmp - CERT.json
python3 -I -O -B verify.py | cmp - CERT.json
python3 -I -B -W error verify.py | cmp - CERT.json
```

The JSON contains the rational bounds, shell counts, graph rows and
coordinates. The separate `distinct_spectra` index lists only witnesses
with different spectra at each order. [The oracle](oracle.py) reads
the proposed data in a fresh process. It multiplies radicals in real
Cartesian coordinates and checks every pair of the exported planar
sets. It also computes bar ranks modulo 100019 after checking the
square roots and denominators. This gives a lower bound on rank. The
motion proof supplies the reverse inequality. It checks the affine
strain restriction on the six-site flex and compares cubic grids to
$d(m-1)m^{d-1}$ at side $m$.

[The area checks](area_oracle.py) bound the lens again by midpoint
integration. [The harmonic checks](harmonics.py) integrate against
sphere moments and [the volume checks](weyl_oracle.py) solve Cartan
systems. [The mutation tests](mutants.py) change one formula in memory
at a time. Only an explicit failed check counts as a rejection.
The replay verifies arithmetic, witnesses and internal consistency.
The geometric proofs and completeness of the input graph list
require separate review.

The questions grew out of [folds](https://github.com/Foundation-0/incentre-lattices/pull/106),
[boundary deletion](https://github.com/Foundation-0/incentre-lattices/pull/128),
[internal displacements](https://github.com/Foundation-0/incentre-lattices/pull/119),
[Voronoi volumes](https://github.com/Moissanite-Labs/siliquant/pull/1),
[kissing bounds](https://github.com/Foundation-0/ground0/pull/49)
and [prestress tests](https://github.com/aska-physical/fibral-rigidity/pull/11).
The distinction between a tangent motion and a finite motion also appears
in [Ma and coauthors](https://arxiv.org/abs/2612.21204). Here each
claimed flex has an explicit parametrisation. No theorem depends on
an unmerged change in another project.

# What can be added to eight points?

Eight points can determine seven distances with multiplicities $1,\ldots,7$. If we keep the equalities between those edges, how many distances must the ninth point introduce? What if we let one of the original edges take any length?

For the eight points below the answer is **two** in either case. The calculation gives the following minima in the whole real plane. We require general position throughout, meaning no three collinear and no four concyclic.

| Total points | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Distinct distances with this pattern present | 7 | 9 | 10 | 11 | 13 | 14 | at least 14 |

Consequently no planar crescent of size 9 through 14 contains this pattern, even with one edge released. A crescent here means the configuration in [Erdős problem 217](https://www.erdosproblems.com/217), where the multiplicities of the distinct distances, in some order, are $1,\ldots,n-1$.

There is also a [sharp obstruction independent of the eight points](shell.md). **If nine points in general position on the triangular lattice have exactly eight pairs at a squared distance represented by exactly six lattice vectors, they determine at least nine distances.** The proof has no diameter bound and imposes no multiplicities on the other distances.

Both results use finite exact calculations (**VERIFIED**). Neither covers arbitrary planar sets. I make no priority claim.

## The eight points

Use the basis $1,\omega$ with $\omega=e^{i\pi/3}$, so $N(a,b)=a^2+ab+b^2$. Number the following sites from zero, in order.

```
(0,0) (-2,1) (-1,-1) (0,2) (2,0) (-2,-1) (1,-3) (3,-2)
```

| Squared length | 1 | 3 | 4 | 7 | 13 | 19 | 21 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Occurrences | 1 | 4 | 5 | 6 | 7 | 2 | 3 |

Colour the 28 edges by squared length. An occurrence of this pattern means an injection of the eight vertices preserving equality within each colour. Distinct colours may coalesce. Releasing an edge means removing it from its class and giving it its own variable. We allow similarities including reflections.

### Why the shape is forced

Write $x_i$ for the unknown squared lengths and $s_i$ for their displayed values, repeating a value when a class splits. Index variables from zero in increasing order of $s_i$, putting a released edge after the rest of its class. With $d_{ab}$ the corresponding variable and $d_{aa}=0$, form the doubled Gram matrix based at vertex zero,

$$
B_{ab}=d_{0a}+d_{0b}-d_{ab},\qquad a,b>0.
$$

Planarity forces every three-row, three-column minor to vanish. The principal minors alone would discard useful equations. `rigidity.py` uses all pairs of triples whose union contains at most four indices, taking just one of each transposed pair. Integer elimination on coefficients of cubic monomials gives rank 81 for the original pattern.

For every $h$ the span contains

$$
F(x)(s_0 x_h - s_h x_0).
$$

Usually $F=x_i x_j$, which is positive for distinct sites. The certificate records $(i,j)$ for each such case. Two releases need a further step. For edges $(2,4)$ and $(5,7)$ the recorded six indices $(i,j,k,a,b,c)$ give $F=x_i(x_j-x_k)$. Add all quadratic monomial multiples of $x_j-x_k$ to the row space. It then contains $x_i$ times

$$
2(uv+vw+wu)-u^2-v^2-w^2
$$

for the three squared sides $u,v,w$ of triangle $(a,b,c)$, respectively $(0,1,6)$ and $(0,3,7)$. This expression is sixteen times squared area, so the merger is impossible. Thus all distances are forced up to scale. The Gram matrix then fixes the points up to isometry after rescaling. This covers all 28 releases, including the already unique edge.

### Counting possible additions in the real plane

Let $S$ be any marked set of $k$ sites in general position, with $s$ old squared lengths. A point adding at most $k-2$ new lengths to $S$ saves at least two of its $k$ incident edges. Each old length saves one. A group of $m$ edges of the same new length saves $m-1$.

* Two old lengths, possibly equal, place the point on two circles about distinct sites.
* One old length and a tie put it on a circle and a perpendicular bisector.
* Two ties put it on two distinct bisectors. This includes a three-way tie.

Two different pairs cannot have the same bisector. For pairs sharing a site, reflection fixes the partner uniquely. Two disjoint pairs reflected in the same line are concyclic or collinear. Thus every case is finite, with at most $2\binom{k}{2}s^2+2ks\binom{k}{2}+\binom{\binom{k}{2}}{2}$ candidates before removing duplicates. One saving alone can leave infinitely many possibilities. For the displayed seed one may take a point on the unit circle about the origin. Length one is old but none of the other seven sites is on that circle. The finitely many lines and circles forbidden by general position each meet it in at most two points.

For our eight sites two savings allow six new lengths, hence thirteen in all. `extensions.py` solves the intersections in the oblique basis. `oracle.py` projects onto lines in coordinates $(a+b/2,b/2)$ with metric $\operatorname{diag}(1,3)$. For an irrational $r+t\sqrt{D}$ with $r,t$ rational we store $(r,t|t|D)$. Equality of these pairs is exact since the rational part is half the quadratic trace.

Both enumerations give 696 rational points outside the seed and 2,092 irrational points before testing general position. Each irrational point uses six new lengths, at most one rational. No two have the same set of six. Every admissible rational point needs at least two new lengths, so **no extension by two or more points with this budget can contain an irrational point**.

The following counts are for unordered sets added to the fixed, marked seed. They include distances between added points. The last entry in the first row counts rational additions only. The other entries cover the real plane.

| Added points | 0 new | 1 new | 2 new | 3 new | 4 new | 5 new | 6 new |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 0 | 0 | 2 | 3 | 4 | 19 | 296 rational |
| 2 | 0 | 0 | 0 | 3 | 4 | 13 | 6 |
| 3 | 0 | 0 | 0 | 0 | 1 | 8 | 10 |
| 4 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| 5 or more | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

For example the ninth point can be $(-4,1)$ or $(-3,4)$. At twelve points there are five choices of four additions. No fifth addition fits. Adding $(-3,4),(-1,5),(1,3),(4,1),(5,-2)$ to the seed attains fourteen lengths on thirteen points.

### What the linearisation sees

Let $Z$ have columns given by the signed three-point area minors on vertices $0,1,2,k$ for each $k>2$, padded with zeros. They span the affine dependencies. Differentiating the squared-distance matrix $D$ along a motion gives $Z^\top\dot D Z=0$, since each term of the derivative has a constant or coordinate factor on one side. In `motion.py` these equations on colour speeds have rank one less than the number of variables, leaving only scaling. The equal-length derivative equations on the point velocities independently have rank 12. Their kernel consists of the four infinitesimal similarities. These ranks hold after every single release. The global conclusion uses the cubic calculation above.

The signless Laplacian checks one specific family of motions directly. Under $z\mapsto z+t\alpha z^2$ the logarithmic length derivative on edge $ij$ is $h_i+h_j$ with $h_i=\Re(\alpha z_i)$. If $M$ is the unsigned edge incidence matrix of one colour with $m$ edges, then $Q=M^\top M$ and $d=M^\top\mathbf1$ is its degree vector. The sum of squared differences between all pairs of these derivatives is

$$
h^\top(mQ-dd^\top)h.
$$

Restricted to the two coordinate columns of the eight sites, the sevenfold colour gives the matrix with diagonal 126 and off-diagonal $-56$, of determinant 12,740. Thus this colour alone excludes every nonzero quadratic motion of that form. This is a restriction on one family of velocities. The full velocity rank uses all colours.

## How close can nine lattice points come?

[IheartTesla](https://www.erdosproblems.com/forum/thread/217#post-8735) gave nine points with the exact multiplicities, one collinear triple and two concyclic quadruples. Count each triple and each genuine circle quadruple once, so that four collinear points contribute four triples and no circle.

For **squared diameter at most 81** in the triangular lattice the minimum sum of those counts is **three**. Every minimiser is similar to the posted example. In the same range every eight-point crescent is similar to the eight sites above. Both shapes occur at squared diameters 21 and 63. The nine-point equality pattern itself also forces similarity throughout the plane, without a general-position hypothesis. Its cubic rank is 114 with a positive monomial factor, so the three violations persist under any realisation of those equalities.

`lattice.py` translates one endpoint of a diameter to zero and rotates or reflects its other endpoint into $0\le b\le a$. Every remaining site lies in the intersection of the two closed disks of that diameter as radius. All coordinates fit the box used in the code since $2N(a,b)\ge a^2+b^2$. Enumerate subsets in increasing index order, intersecting the available sites with each new disk and discarding partial sets with too many colours. Each rooted output is checked for the full spectrum and compared up to similarity by sending an ordered diameter to $0,1$ in both orientations. Counts of rooted copies in the certificate can include several choices of diameter.

The independent search chooses the allowed lengths first and enumerates cliques. It repeats the triangular search through squared diameter 21 and both square-lattice controls in full. Those controls exclude five points through squared diameter 20 and seven through 40. For all outputs through the full bounds, a separate implementation checks collinearity by the triangle equality and circles by Ptolemy equality after removing the line case.

## Prior work and replay

Pomerance's five points and Palásti's constructions through eight are recorded on the [problem page](https://www.erdosproblems.com/217). [Burt et al., Remark 3.1](https://arxiv.org/pdf/1509.07220) report a search of 91 sites. [sallerk](https://www.erdosproblems.com/forum/thread/217#post-8674) reports a larger exclusion of general-position examples through squared diameter 400. The count of violations asks a different question.

[Chen et al.](https://arxiv.org/abs/1610.07836) classify strict patterns through six points. [Wang](https://arxiv.org/abs/2611.03688) reports a computational exclusion for nine points in the plane using low-distance cores and polynomial elimination. A [subsequent preprint](https://hexagonmath.org/2612.02041v1) claims eventual nonexistence. I have not reproduced those proofs. None of the computations here assumes either conclusion.

The signless incidence identity appears in [the crystal calculation](https://github.com/Foundation-0/incentre-lattices/pull/119), the triangular coordinates in [the hull](https://github.com/Foundation-0/incentre-lattices/pull/126) and [leaf calculations](https://github.com/Foundation-0/incentre-lattices/pull/128), and the complementary signs in [the Gale calculation](https://github.com/Foundation-0/continuum/pull/81). [Ma et al.](https://arxiv.org/abs/2612.21204) give a particularly useful warning about distinguishing infinitesimal motions from deformations in spherical codes. Here the colour constraints are equalities.

From this directory with Python 3.11 or later, run

```sh
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```

Each run recomputes `ERDOS_217_CERT.json` and compares every byte. Pass `--emit` to write the recomputation to standard output. The 25,006 checks count the comparisons in `verify.py`, including 9,039 independent comparisons. The 17 changes to algebraic expressions in `mutants.py` are applied in memory. Each must change a checked result or trigger a rejection.

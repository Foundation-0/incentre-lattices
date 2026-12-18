# When the extremal graph can move

The 18-point problem has 16 extremal graphs, 34 multisets of pairwise distances
and 35 incongruent maximisers. The difference between 34 and 35 survives even
if we keep the graph alongside the multiset. We lose which point saw which
distances.

Let $C(n)$ count sets attaining the maximum number of unit distances in the
Euclidean plane, up to all isometries. There is no separation condition in
[Erdős 668](https://www.erdosproblems.com/668).
Write $c$ for the cardinality of the continuum.

**Finite classification.** Using the extremal graph enumeration in
[Alexeev, Mixon and Parshall, Theorem 1 and Appendix A](https://arxiv.org/pdf/2412.11914v2),
the counts through 21 points are as follows. The last column gives the
contribution of each successive graph in their
[ancillary file](https://arxiv.org/src/2412.11914v2/anc/graph6.txt).
Rows are numbered from zero, starting with the empty graph.

| $n$ | $C(n)$ | Rows | Classes per graph |
|---|---|---|---|
| 0 to 5 | 1 each | 0 to 5 | 1 each |
| 6 | $c$ | 6–9 | $c$, 1, 1, 1 |
| 7 | 1 | 10 | 1 |
| 8 | $c$ | 11–13 | $c$, $c$, 1 |
| 9 | $c$ | 14 | $c$ |
| 10 | $c$ | 15 | $c$ |
| 11 | $c$ | 16–17 | 1, $c$ |
| 12 | $c$ | 18 | $c$ |
| 13 | 1 | 19 | 1 |
| 14 | 3 | 20–21 | 1, 2 |
| 15 | 1 | 22 | 1 |
| 16 | 1 | 23 | 1 |
| 17 | 14 | 24–30 | 1, 4, 2, 2, 2, 2, 1 |
| 18 | 35 | 31–46 | 2, 4, 2, 1, 2, 4, 4, 2, 1, 2, 1, 2, 2, 2, 2, 2 |
| 19 | 6 | 47–49 | 2, 2, 2 |
| 20 | 2 | 50 | 2 |
| 21 | $c$ | 51–55 | $c$, 2, 2, 2, 2 |

For every injective realisation in this table with at least two vertices, the
space of infinitesimal motions preserving the unit bars has dimension four
on rows contributing $c$, and three everywhere else. The extra motion
integrates to an actual flex. Nothing here decides whether $C(n)$ tends to
infinity.

## From graphs to two directions

We take the list of graphs and the upper bounds on edge counts as inputs.
The unmodified `graph6.txt` has SHA-256
`4f7da8729d4818712e8718daabce29fb7f423cd7abec07eb195f0a04d6601a49`.
Running `python3 -I -B classify.py` verifies that digest and computes the
table. It does not rerun the forbidden-subgraph enumeration.

Identify the plane with the complex numbers. Put $\omega=e^{i\pi/3}$.
An oriented unit edge gives a direction. Reversing it adds three sixth-turns.
Going to the other outgoing edge at a vertex of a triangle adds one or
subtracts one. And if $i,j,l,k$ is a four-cycle, $p_j-p_i=p_l-p_k$.
Indeed $j,k$ exhaust the intersections of the unit circles about $i,l$,
whose common chord has midpoint $(p_i+p_l)/2$. This uses injectivity.

Join directed edges by these three relations. Within a component every
direction is a sixth root of unity times the direction of one chosen edge.
The routine `directions` fixes that edge to exponent zero, propagates the
one-choice steps, tries both signs of each undetermined triangle step and
checks every relation between already assigned edges. Every extension must
take one of the offered choices. A connected component cannot be left
partly assigned when there are no more choices.

Take the largest two components, breaking ties by first ordered pair, or
just the one if there is only one. Rotate the first seed to 1, let the
second seed be $z$ on the unit circle and translate vertex 1 to zero.
Integrating the chosen edges along paths gives

$$
p_j=a_j+z b_j,\qquad a_j,b_j\in\mathbb Z[\omega].
$$

The finite check here matters. For every surviving assignment, all path
sums agree coefficient by coefficient, and the chosen edges reach all
vertices except vertex 0 on rows 24 and 30. The code stops on an inconsistent
formal cycle because it could constrain $z$ at a special angle. It never
silently discards that possibility.

## The remaining bars

For a difference $A+zB$ put $w=A\overline B$ and
$t=1-|A|^2-|B|^2$. A unit bar imposes

$$
2\operatorname{Re}(w\overline z)=t.
$$

All constant equations are checked. Where a nonconstant equation occurs,
the first one has $|w|^2=9$ and $t=-5$ in every branch. The two intersections are

$$
z=\frac{w(-5\pm i\sqrt{11})}{18}.
$$

Test both against the entire graph. With a single component there is no
relative angle to solve for.

On the two incomplete rows the remaining point has precisely two neighbours
$P,Q$. Put $d=|P-Q|^2$. Row 30 has $d=1$ and row 24 has
$d=4\pm\sqrt{33}/3$. Reject $d>4$. For $0<d<4$ try both points

$$
\frac{P+Q}{2}\pm\frac{i(P-Q)}{2}\sqrt{\frac{4-d}{d}}.
$$

For the shorter chord of row 24 the radical is $T/37$, with
$T=\sqrt{407+148\sqrt{33}}$. For row 30 it is $\sqrt3$.
Every resulting placement is checked for coincident vertices and for
equivalence between adjacency and squared distance one on every pair.

If two components remain free of any nonconstant bar equation, every bar
is preserved for all angles. The code verifies distinct coefficient pairs
and at least one pair with $w\ne0$. Collisions therefore exclude only
finitely many angles. Any additional unit pair at an injective angle
would violate the input upper bound. The varying squared distance is a
nonconstant sinusoid, so each specified value occurs at most twice per
revolution. In particular, each **multiset** of squared distances occurs
only finitely often. This gives continuum many distinct spectra, and the
space of all finite placements already has cardinality at most $c$.
The two samples per flexible row use rational points in the triangular
basis, with $z=(m+i\sqrt3)/(m-i\sqrt3)$.

## Detecting congruence

Each site in the output contains eight rational strings in the ordered basis

$$
(1,\sqrt{33},i\sqrt3,i\sqrt{11}),\quad
iT(1,\sqrt{33},i\sqrt3,i\sqrt{11}).
$$

Finite cases use the common denominator 2664 internally. Squared distances
are compared as coefficient tuples in
$(1,\sqrt{33},\sqrt3 T,\sqrt{11}T)$.
These are independent over the rationals. Otherwise $\sqrt3 T$ would
belong to $\mathbb Q(\sqrt{33})$ because
$\sqrt{11}T=(\sqrt{33}/3)\sqrt3 T$. Yet its square has a negative
conjugate, which is impossible in a real quadratic field.

For each vertex sort its squared distances to all vertices, then sort the
list of these rows. Sorting uses coefficient tuples, so no numerical
comparison of radicals is needed. Different profiles certify incongruence.
On a profile match the code requires a bijection preserving every entry
of the distance matrix, trying all profile-compatible images recursively.
Such a bijection suffices because translating corresponding first points
to zero gives identical Gram matrices by polarisation, hence an isometry
of their spans extending to the plane. The code checks that finite rows
at a fixed order have disjoint profiles. Graphs on different rows are also
distinguished by the cited enumeration.

Row 38 has two classes with the same 153 squared distances counted with
multiplicity. Both realise the same graph with 46 edges. Sum squared distances
from each of the two degree-three vertices. The resulting unordered pairs are

$$
\left\{\frac{107-4\sqrt{33}}3,\frac{187+4\sqrt{33}}3\right\},
\qquad
\left\{\frac{107+4\sqrt{33}}3,\frac{187-4\sqrt{33}}3\right\}.
$$

Any congruence would preserve this pair. The `solutions` field keeps both
classes for the classification. The separate `distinct_spectra` list
contains only the first as a witness, indexed by graph row and option
starting from zero. This is the only spectral collision among the 99
exported representatives and samples at their respective orders.

## Why the tangent calculation agrees

An infinitesimal motion of a unit bar with vector $u$ changes it by
$i\lambda u$ for some real $\lambda$. These angular rates agree around
a triangle, since the three vectors sum to zero and any two are independent.
Around a four-cycle the oriented vectors are $u,v,-u,-v$. Here $u,v$ are
independent, since collinearity would identify two vertices. Differentiating
the vector sum therefore equates the angular rates on opposite sides.
Reversal also preserves the rate.

Subtract a rigid motion so vertex 1 is fixed and the first seed has zero
rate. The same integration along the chosen edges now gives velocities
$i\lambda z b_j$ with at most one free rate. For a constrained angle the
line cuts the circle transversely because $4|w|^2-t^2=11>0$, forcing
$\lambda=0$. A remaining degree-two vertex is fixed to first order because
its bars are independent when $0<d<4$. On the free rows differentiation of
the actual rotation gives the remaining motion with nonzero second-seed
rate. This accounts for all infinitesimal motions, including the three
independent rigid motions before normalisation.

## Related calculations

[OEIS A385657](https://oeis.org/A385657) counts abstract graphs.
[Engel and coauthors](https://arxiv.org/abs/2406.15317) discuss disjoint
Minkowski sums and Alexeev, Mixon and Parshall describe the motion on
6 and 21 points. The [July 2026 working report](https://erdosproblemaday.com/report/668)
gives continuum families on 6, 8, 9, 12 and 21 points.
[Gupta's notes](https://github.com/mnn31/erdos-notes/blob/6121af6f490d65db87401368c818f36498e15a15/results/0668/WRITEUP.md)
cover uniqueness at 13, 15 and 16, and discuss motion on 9, 10 and 12.
[The follow-up](https://github.com/mnn31/erdos-notes/blob/6121af6f490d65db87401368c818f36498e15a15/results/0668-2/WRITEUP.md)
gives the two classes at 20. The calculation above uses one procedure
across the full graph table.

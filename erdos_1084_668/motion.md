# Many independent angles close to the planar maximum

Let $u(n)$ be the unrestricted maximum number of unit pairs on $n$
planar points. A single movable point already gives continuum many
spectra with $u(n-1)+1$ pairs for $n\ge3$. Rotate it at unit distance
from a fixed site of a maximiser and exclude finitely many angles.
Deleting a minimum-degree vertex from an $n$-point maximiser shows
the loss is at most $2u(n)/n-1$. Can a graph still move if it takes
many vertex deletions to disconnect it?

**Claim.** Given any $w(n)\to\infty$, there are arbitrarily large $k$
and orders $n=n_k$ with a $k$-vertex-connected graph admitting a
$k$-parameter open family of realisations, finite-to-one even after
passing to distance multisets, with at least

$$
u(n)\left(1-\frac{\min(w(n),2\sqrt n)}{n}\right)
$$

unit pairs. The graphs have exactly their prescribed unit pairs
throughout the open family.

## A core that survives deletions

Fix $k\ge2$. The ratio $u(m)/m$ is unbounded, since a generic unit
translation of an $m$-point maximiser gives a disjoint copy with
$m$ matching edges, so $u(2m)\ge2u(m)+m$. Choose a strict record
$N>2k$ of $u(j)/(j-k)$ over $2k\le j\le N$ with value $\rho>2k$.
Such records occur arbitrarily late.

In every maximiser $P$ at $N$, deletion of one vertex shows its degree
is greater than $\rho$. If a separator of size $s<k$ left two nonempty
parts $A,B$ with no cross edge, then $|A|+s,|B|+s>2k$ by minimum
degree. Counting the separator twice can only increase the estimate,

$$
u(N)\le u(|A|+s)+u(|B|+s)<\rho(N+s-2k)<u(N).
$$

Thus the core is $k$-connected. This is an effective sequence if desired.
For $w(n)=2\sqrt n$ take the first such record above the previous
order and the threshold below. The finite edge counts and algebraic
witnesses can be found by real closed field decision on the distance
equations, noncoincidences and nonedge inequalities. No efficient
search is implied.

## Attach at $k$ sites

Choose $k$ sites $S\subset P$ spanning a star, and let
$H=\{\sum_{j\in J}v_j:J\subseteq\{1,\ldots,k\}\}$ where the unit
vectors have independently variable angles. Use the set

$$
P\cup (S+H),\qquad t=k(2^k-1),\qquad n=N+t.
$$

The zero layer already lies in $P$. For generic angles every other
label is distinct. A squared distance between two labels has the
form $|a+\sum \epsilon_j v_j|^2$, with coefficients in $\{0,\pm1\}$.
Two or more nonzero coefficients give a nonzero mixed Fourier term,
and one gives a nonconstant function unless $a=0$. Thus the only
identities are within-layer distances and unit edges along a single
cube coordinate at the same site. Removing the finitely many proper
zero sets for collisions or accidental unit pairs leaves a nonempty
open set. No separation condition is imposed.

Each cube fibre stays connected after fewer than $k$ deletions.
Indeed split a cube into two halves joined by a matching. If each half
loses fewer than $k-1$ sites, induction from the single edge applies
and some matching edge survives. Otherwise the intact half connects
all remaining sites via their mates. Each adjacent pair of fibres
along the star retains an edge of its $2^k$-edge matching. The resulting
connected block still meets the connected remainder of $P$ since
at least one site of $S$ survives.

For distinct $p,q\in S$, the distances $|p+v_j-q|$ determine each
angle up to at most two choices once the distance is specified.
A finite multiset therefore has only finitely many parameter preimages.
This gives continuum many different spectra and $k$ independent motions
after fixing the core.

Finally take $N>t^2$ so late that $w(N+t)\ge2t$. The average over
$N$-subsets of an $n$-point maximiser gives
$u(N)\ge N(N-1)u(n)/(n(n-1))\ge (1-2t/n)u(n)$.
Our family keeps the entire core, proving the claim.

## What fails for exact maximisers

Even two full copies give only $2u(m)+m$ at a generic angle.
The doubling inequality points the wrong way to conclude extremality.
The record argument guarantees connectivity and a small relative loss.
It gives no equality at the enlarged orders. Likewise, a single affine
strain cannot explain all these motions. Already two equilateral
triangles joined by three parallel unit bars move by rotating the
joining vector. The first triangle fixes an affine motion up to rigid
motion since the quadratic form of a symmetric strain vanishing on
three distinct lines is zero. The relative translation survives that
test on the individual bars. Row 6 of [the finite table](plane.md)
and its rank check give this control explicitly.

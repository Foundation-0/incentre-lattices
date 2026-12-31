# Counting the ends of lattice lines

Let $L$ be a lattice scaled to minimum length one with covolume $v$
and $\tau$ shortest vectors. Choose one member of each opposite pair,
giving $S$. For a convex cut, each occupied line parallel to $u\in S$
contains one unbroken interval of sites, since $u$ is primitive.
There is exactly one missing forward edge on each such line. Thus
$D=\tau n/2-m$ counts the occupied lines summed over $S$.

## Every order

Put $\lambda=(\kappa_d/v)^{1/d}$ and $t=n^{1/d}/\lambda$.
In each lattice below the covering radius is at most one. In fact if
the shell has kissing size, any direction has inner product greater
than $1/2$ with some shortest vector, since otherwise one could add it.
A point in the Voronoi cell of zero therefore has norm at most one.

Take the $n$ nearest sites to a point off all pair bisectors. The ball
of radius $t$ about it is covered by cells centred within $t+1$, so
there are at least $n$ sites within that radius by volume.
The projection onto $u^\perp$ is a lattice of covolume $v$ (extend
$u$ to a basis), with covering radius at most one by projection.
The cells of the projected sites of our cut fit inside radius $t+2$.
This proves

$$
D\le \frac{\tau}2\min\{n,\kappa_{d-1}(t+2)^{d-1}/v\}.
$$

For an all-order rational version take the following $U>\lambda$ and $L_0$.

| Lattice | $v$ | $U$ | $L_0$ | $\tau L_0/2$ |
|---|---|---:|---:|---:|
| FCC | $1/\sqrt2$ | 181/100 | 5 | 30 |
| $D_4$ | $1/2$ | 178/100 | 7 | 84 |
| $E_8$ | $1/16$ | 169/100 | 12 | 1440 |
| Leech | $2^{-24}$ | 155/100 | 30 | 2948400 |

If $n^{1/d}\le L_0$ use the first term. Otherwise, after division by
$n^{1-1/d}$, the second term inside the minimum is at most
$U(\kappa_{d-1}/\kappa_d)(1+2U/L_0)^{d-1}<L_0$.
The comparison uses the ball volume recurrence
$\kappa_j=2\pi\kappa_{j-2}/j$ and the same rational bounds on $\pi$
as in [the area argument](surface.md). These constants allow considerable slack.

## Exact cuts on a subsequence

In lattice coordinates put $Z=\sum_{u\in S}[0,u]$ and $V=\operatorname{vol} Z$.
For **every integer $a\ge1$**, a generic translate of $aZ$ gives

$$
n=Va^d,\qquad m=\frac{\tau}2 n-dVa^{d-1}.
$$

Here is a counting proof. A generically translated integral zonotope
contains its lattice volume in sites. To see this, subdivide into
parallelotopes on subsets of its generators. One such subdivision
comes by adding segments in order. An increase in dimension extrudes
the whole old subdivision. At fixed dimension retain the old body
and extrude the facets facing the new vector, subdividing the facets
recursively since each is a translated zonotope on the generators
parallel to it. Lines along the added vector show the interiors do
not overlap. A generic translation misses the lattice on every tile
boundary. Each full tile then contains one point of every coset of its
edge lattice, and the index is its absolute determinant.

Fix $u$. A site and its forward translate both lie in the cut precisely
when the site lies in the corresponding zonotope with the segment
$[0,au]$ shortened to $[0,(a-1)u]$. This follows on each parallel
line by shortening the interval at its upper end. Choose one translation
generic for all these finite subdivisions, including any lower-dimensional
cuts which then contain no sites. The volume loss equals the partial
derivative in the length multiplier of $u$, because volume is affine
in that multiplier by slicing. Sum the derivatives at equal multipliers
$a$ to get $(d/da)(Va^d)$.

For the first three rows the shortest vectors generate the lattice.
[Barber and Erde, Theorem 1](https://arxiv.org/pdf/1707.04411)
therefore identify the **optimal asymptotic coefficient inside the
fixed lattice** as $dV^{1/d}$. Their signed generator zonotope is a
translate of $2Z$ and the outgoing boundary has size $2D$.
[De Concini and Procesi, §2.4](https://doi.org/10.1007/978-0-387-78963-7_2)
give the volume recurrence for these root systems.

| Root system | Weyl group order | $V$ |
|---|---:|---:|
| $A_3\cong D_3$ | 24 | 16 |
| $D_4$ | 192 | 318 |
| $E_8$ | 696729600 | 438191214480 |

Specifically, centring the zonotope gives the Weyl orbit polytope of
half the sum of positive roots. Maximising any linear functional
selects the endpoints according to the signs of its evaluations on
roots. In the dominant chamber a facet normal must vanish on all but
one simple root, say the omitted index is $i$. The parallel generators
form the positive system with $i$ deleted. The facet height in simple
root coordinates is the $i$th coordinate of the half-sum, and the
facet orbit size is the Weyl group index of the deletion. Summing
height times facet volume times orbit size and dividing by rank gives
the recurrence. The coordinate system makes the omitted-coordinate
height compatible with the deletion's lattice volume.

[lattices.py](lattices.py) enumerates positive roots by reflections.
Simple reflections preserve positivity except at their own simple
root, and successive height reductions take any positive root to a
simple one. The order calculation uses transitivity on roots in a
connected simply laced component, with stabiliser of its dominant
root generated by the simple reflections fixing it. Components
orthogonal to that root remain in the stabiliser.
[weyl_oracle.py](weyl_oracle.py) instead uses the classical Weyl orders
and solves the Cartan system with right hand side all ones for the
half-sum. We leave the 24-dimensional volume as a determinant sum,
$\sum_{B\subset S,\ |B|=24}|\det B|$ in lattice coordinates, by
the zonotope volume formula.

## Replaying the first ball

For $D_3,D_4$ take integer vectors of even coordinate sum. The minimum
squared length is two, realised by signed pairs of ones. For $E_8$
take twice $D_8$ and its translate by the all-ones vector. The index
is 256, with norms squared at least eight off zero. Equality gives
signed pairs of twos or signs on all eight coordinates with an even
number of negatives. Divide each lattice by its minimum length.

In 24 coordinates use the extended binary Golay construction. The
12 shifts of the polynomial with exponents $0,1,5,6,7,9,11$ over the
binary field, extended by parity, give 4096 words with weights
$0,8,12,16,24$ and multiplicities $1,759,2576,759,1$ in the direct
enumeration. Take integer vectors with common parity $b\in\{0,1\}$,
$(x-b\mathbf1)/2$ reducing to a word modulo two, and
$\sum x_i\equiv4b\pmod8$. This is a lattice since the all-ones word
absorbs the carry. Of $4^{24}$ residues, $2\cdot4096$ are permitted
and the last sum condition halves their lifts, giving index $2^{36}$.

On even vectors a nonzero word costs at least $8\cdot4=32$ in squared
norm. With zero word a single four is forbidden. On odd vectors the
all-sign case has sum divisible by eight, so at least one magnitude
is three or larger. Equality at 32 therefore gives signed pairs of
fours, eight twos with even sign parity on an octad, or one minus
three among ones with signs flipped on any codeword. The sum condition
holds in the last case since flipping the word changes the sum by
a multiple of eight.

| Dimension | Points including origin | Contacts per shell site within shell | Total pairs at minimum distance |
|---|---:|---:|---:|
| 3 | 13 | 4 | 36 |
| 4 | 25 | 8 | 120 |
| 8 | 241 | 56 | 6960 |
| 24 | 196561 | 4600 | 452284560 |

Why is one row sufficient? At 3 and 4 signed permutations are transitive.
At 8 and 24, equality in [the harmonic bound](surface.md) forces
every off-diagonal inner product to be a root of $f$ and every harmonic
sum through its degree to vanish. Consequently the first moments of
the inner products from **any** fixed shell site agree with uniform
spherical moments through that degree. The distinct allowed values,
including 1, are at most seven in number, so the Vandermonde system
determines all multiplicities. The oracle directly checks every pair
through dimension eight, using the alternative extended Hamming model
at eight. At 24 it checks all pairs on a signed-pair section and all
twelve moment equations on the full histogram. It never loops over
the roughly nineteen billion shell pairs.

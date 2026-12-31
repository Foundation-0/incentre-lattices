# From a local kissing deficit to surface area

Let a finite set of $n$ points at mutual distances at least one have
$m$ unit pairs. Write $\tau$ for the kissing number in its dimension,
$D=\tau n/2-m$ for the number of missing pairs relative to the bulk
count, $p=(d-1)/d$ and $\kappa_d$ for the volume of the unit ball.
At each point the directions $X$ to its $k$ contacts have mutual
inner products at most $1/2$. Define

$$
E_s(X)=\{u\in S^{d-1}: u\cdot x\le s\text{ for all }x\in X\}.
$$

For the union $U_r$ of radius $r$ balls about the points, an exposed
direction must belong to $E_{1/(2r)}(X)$, by squaring the distance to
each neighbour. This ignores the extra occlusion by noncontacts.
If, at every site, the normalised spherical measure satisfies
$\sigma(E_{1/(2r)})\le C(\tau-k)/\tau$, then

$$
\left(\frac{|U_r|}{\kappa_d}\right)^p
\le \frac{|\partial U_r|}{d\kappa_d}
\le r^{d-1} C\frac{2D}{\tau}. \tag{1}
$$

The first step is Euclidean isoperimetry. For the second, sum the
spherical patches, since the pairwise sphere intersections are null
in surface area and $\sum(\tau-k)=2D$.

## Rotate a full kissing configuration

At $r=1$ take a uniformly random rotation of any optimal kissing code
$K$. Every rotated point in $E_{1/2}$ can be adjoined to $X$, **all
at once**, since the rotated points also satisfy the inner product
bound among themselves. None coincides with an existing contact.
The count is at most $\tau-k$, and its expectation is
$\tau\sigma(E_{1/2})$. Thus (1) holds with $C=1$.

In particular this proves the area inequality stated in
[Bezdek, Conjecture 3.11 in the preprint](https://arxiv.org/pdf/1102.1198#page=16).
For $k>0$ disjoint open $\pi/6$ caps on $S^2$, the enlarged
$\pi/3$ caps cover fraction at least $k/12$. The original caps have
total fraction $k(1-\sqrt3/2)/2$, so their ratio to the enlarged union
is at most $6(1-\sqrt3/2)$, with equality at twelve. This identifies
the exact comparison with that text, without a claim of priority.

[Bezdek and Khan, Theorem 7.3](https://arxiv.org/pdf/1601.00145) give
$|U_1|/\kappa_d\ge n/(2^d\delta_d)$ for $n>1$, where $\delta_d$
denotes the optimal packing density. It holds also for one point by
the elementary saturation bound $\delta_d\ge 2^{-d}$ (a maximal packing
on a sufficiently large flat cubic torus covers on doubling and lifts
periodically). Independently, Brunn–Minkowski applied to $U_{1/2}$
and a ball of radius $1/2$ gives $|U_1|/\kappa_d\ge (n^{1/d}+1)^d/2^d$.
Consequently, for $d\ge 2$,

$$
D\ge \frac{\tau}{2^d}\max\left\{\delta_d^{-p}n^p,
(n^{1/d}+1)^{d-1}\right\}. \tag{2}
$$

The density term multiplies the coefficient in their Corollary 7.2
by $\tau$. The surface order itself was known. The more specialised
arguments below and in [three dimensions](contact3.md) improve on (2)
at large orders in the dimensions considered here.

## A volume estimate for smaller radii

For $r\ge1/\sqrt2$ Blichfeldt's function gives

$$
|U_r|/\kappa_d\ge b_d n,\qquad b_d=2^{1-d/2}/(d+2).
$$

Indeed at a test point $y$ sum $(1-2\|y-x\|^2)_+$ over centres $x$.
If $l>0$ terms are positive then the sum of squared distances to
these $l$ sites is at least the sum about their centroid, hence at
least $\binom l2/l$ by separation. The sum of the functions is at most
one and integrating a single term in polar coordinates gives
$\kappa_d b_d$.

## Four dimensions

**Claim.** $D>(16/5)n^{3/4}$ for $\tau=24$. Formula (2) proves this
for $n\le34$ since $34^{1/4}<5/2$. For $n\ge35$ a point of degree at
most eleven can be deleted by induction. Restoring it adds at least
one to $D$ and the required increment is at most
$(12/5)(n-1)^{-1/4}<1$.

For $k\ge12$ we prove $\sigma(E_{1/2})\le(29/50)(24-k)/24$.
Degree 24 follows from the rotation argument. At degree 22 or 23
a random rotation almost surely adds at most $23-k$ points.
Otherwise the completion would be a copy of the $D_4$ shell by
[de Laat, Leijenhorst and de Muinck Keizer](https://arxiv.org/abs/2404.18794).
A given rotated point has probability zero of making one of its
finitely many inner products with one fixed contact. Take the finite
union over rotated points.

For $12\le k\le21$ work on $S^3$ with cap fraction
$F(x)=(x-\sin(2x)/2)/\pi$. Put $t=297/500$ radians.
Consider the cap of radius $t$ about a contact $v$ inside its spherical
Voronoi cell for $X$. Only contacts $w$ within $2t$ can cut it.
Their normalised projections onto $v^\perp$ form a kissing code on
$S^2$. Indeed for two such contacts let $a,b$ be their inner products
with $v$, both in $[\cos(2t),1/2]$ with $\cos(2t)>1/4$.
The projected inner product is at most

$$
\frac{1/2-ab}{\sqrt{(1-a^2)(1-b^2)}}<1/2.
$$

The expression decreases in each variable as the derivative in $a$
has sign $a/2-b<0$, and at equal lower endpoints the inequality
holds directly. Thus at most $M=\min(k-1,12)$ contacts cut the cap.

At angle $x$ from $v$ write the direction as $v\cos x+u\sin x$
with $u$ uniform on $S^2$ in $v^\perp$. A contact at angle $\beta$
beats $v$ only if the dot product of $u$ with its projected direction
exceeds $\cot x\tan(\beta/2)\ge\cot x/\sqrt3$.
There is no loss before $\pi/6$. Integrating the remaining $S^2$ cap
fraction against $2\sin^2 x/\pi$ from $\pi/6$ to $t$ bounds the
loss per neighbour by

$$
H=\tfrac12\left(F(t)-F(\pi/6)
-\frac{\sin^2t-1/4}{\sqrt3\pi}\right).
$$

The truncated cells have disjoint interiors, so the union of the
$t$-caps has fraction at least $k(F(t)-MH)$. For successive degrees
12 through 21 take $1000x$ from

$$
1463,1510,1565,1621,1678,1734,1792,1852,1914,1978.
$$

In each case
$F(x)<k(F(t)-MH)$ and $1-F(x+\pi/3-t)<(29/50)(24-k)/24$.
Lévy's spherical isoperimetric inequality applied to the
$(\pi/3-t)$-neighbourhood gives the desired bound.
[contact.py](contact.py) checks both comparisons with the degree
25 and 27 Taylor sums for sine (upper and lower by alternating tails
for the arguments used), $\sqrt3<1732051/10^6$ and
$314159/10^5<\pi<355/113$. The lower argument $314159/(3\cdot10^5)$
can replace $\pi/3$ by monotonicity.
Now (1) with $r=1$ and $b_4=1/12$ gives
$D\ge 12^{1/4}(50/29)n^{3/4}>(16/5)n^{3/4}$.

## Eight and twenty-four dimensions

To see how much we can shrink $r$, use two polynomials.
One measures the failure of the contacts to form a spherical design.
The other has to be nonpositive on the exposed directions.
Write the following polynomials, each **divided by its own spherical
mean**, in the basis of dimension-$d$ Gegenbauer polynomials $P_i$
normalised by $P_i(1)=1$.

$$
f\propto(1+t)(t-1/2)(1+j(t-1))\prod_{a\in A}(t-a)^2,
\qquad
q\propto(t-s)\prod_{b\in B}(t-b)^2.
$$

| $d$ | $\tau$ | $j$ | $4A$ | $s$ | $1000 B$ | $C$ |
|---|---:|---:|---|---:|---|---:|
| 8 | 240 | 7/100 | −2, 0 | 59/100 | −700, −304, 151 | 1153/1000 |
| 24 | 196560 | 3/1000 | −2, −1, 0, 1 | 11/20 | −592, −371, −144, 88, 319 | 259/200 |

Both unnormalised means are positive. With
$h_i=\binom{d+i-1}{i}-\binom{d+i-3}{i-2}$ (second term zero for $i<2$),
the exact comparisons are

$$
f_0=q_0=1,\quad f(1)=\tau,\quad f_i>0,\quad q_i^2\le C h_i f_i
\quad(1\le i\le\deg f=\deg q).
$$

The full coefficients are in [the certificate](CERT.json).
One can reproduce them by starting at 1 and multiplying by each
linear factor, using
$(2i+d-2)tP_i=(i+d-2)P_{i+1}+iP_{i-1}$, omitting the last term at zero.
[harmonics.py](harmonics.py) instead orthogonalises monomials by
their spherical moments.

By the spherical harmonic addition theorem, for an orthonormal basis
in probability measure of degree $i$ harmonics,
$P_i(x\cdot y)=\sum_{l=1}^{h_i}Y_{il}(x)Y_{il}(y)/h_i$.
Thus $S_i=\sum_{x,y\in X}P_i(x\cdot y)\ge0$. As $f\le0$ on
$[-1,1/2]$, summing it on ordered pairs gives

$$
\sum_{i\ge1} f_i S_i\le k(\tau-k).
$$

This also certifies the local kissing ceilings. Put
$Z(u)=\sum_{x\in X}q(u\cdot x)$. Orthogonality gives
$\mathbb E Z=k$ and
$\operatorname{Var}Z=\sum_{i\ge1}q_i^2 S_i/h_i\le C k(\tau-k)$.
On $E_s$ we have $Z\le0$. For $k>0$, Cauchy–Schwarz on the positive
part gives $k^2\le (1-\sigma(E_s))\mathbb E Z^2$, hence

$$
\sigma(E_s)\le\frac{C(\tau-k)}{k+C(\tau-k)}
\le\frac{C(\tau-k)}{\tau}.
$$

The final bound also holds for $k=0$. Take $r=1/(2s)\ge1/\sqrt2$,
$B_d=\tau/(2Cr^{d-1})$. Equation (1) gives $D\ge B_d(b_d n)^p$.

There is a second finite inequality. In a Voronoi cell about a site,
every ray reaching beyond $r$ has its direction in $E_s$. Integrating
from $r$ to 1 on these rays bounds the volume increment in that cell.
Using (1) for the inner volume and Theorem 7.3 for the outer one gives

$$
\frac{n}{2^d\delta_d}
\le (D/B_d)^{1/p}+(1-r^d)\,2CD/\tau. \tag{3}
$$

Divide by $n$ on any subsequence where $D/n^p$ stays bounded.
The second term vanishes after division, proving
$\liminf D/n^p\ge B_d(2^d\delta_d)^{-p}$. The exact densities are
$\pi^4/384$ by [Viazovska](https://arxiv.org/abs/1603.04246) and
$\pi^{12}/12!$ by [Cohn, Kumar, Miller, Radchenko and Viazovska](https://arxiv.org/abs/1603.06518).
Raising to power $d$ and using $\pi<355/113$ gives the following
strict rational lower bounds on the two coefficients.

| $d$ | All $n$ | Limit inferior |
|---|---:|---:|
| 8 | 71667/10000 | 86016/10000 |
| 24 | 200841/10000 | 323570/10000 |

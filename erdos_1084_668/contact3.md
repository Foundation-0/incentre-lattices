# A quadrilateral on the sphere of directions

**Theorem.** For every $n\ge 1$,

$$
f_3(n)<6n-\frac72 n^{2/3}.
$$

[Bezdek and Reid](https://arxiv.org/pdf/1210.5756) obtain the coefficient
$926/1000$ in Theorem 1(i). I use two of their local estimates. The part
that changes is how we charge the exposed area to the missing contacts.
Small caps can intersect quite often. But if they intersect nearly as
often as a planar graph allows, where could an exposed patch fit?

Scale the minimum distance to two. Enlarge the unit balls about the
centres to radius $R=1/q$, where $q=147/250$. Write $U$ for their union.
At a centre $p$ of degree $k$ let $v_i$ be the directions of its contacts.
These are unit vectors with pairwise inner products at most $1/2$.
On the sphere about $p$ a point $p+Ru$ lies inside the enlarged ball at
$p+2v_i$ exactly when $u\cdot v_i>q$. Thus the fraction exposed on
$\partial U$ is bounded by the normalised area of

$$
E=\{u\in S^2: u\cdot v_i\le q\text{ for all }i\}.
$$

We can ignore boundaries of caps, which have measure zero. The maximum
degree is twelve. At twelve, $E$ is empty by Theorem 4 of Bezdek and Reid.
Their covering already holds at radius $158731/100000<R$, and increasing
the radius decreases the threshold.

## The intersection graph

Assume $5\le k\le11$. Put $h=817/1000$ and $s=\arccos h$. Start with
closed caps of radius $s$ about the $v_i$. A triple intersection would
give a unit vector whose inner product with the sum of three centres is
at least $3h$, whereas the squared norm of that sum is at most six.

Draw each intersecting pair as the shorter great circle arc. Its midpoint
is in both caps, and no third centre is as close. Each open half lies in
the open spherical Voronoi cell of its endpoint, by taking normalised
positive combinations of endpoint and midpoint in the dot product
comparisons. Halves from one site cannot follow the same ray, since the
nearer midpoint would be interior to that cell or three sites would tie.
This embeds a simple graph with at most $3k-6$ edges.

**If $k\ge6$ and $E$ has fraction at least $1/20$, the graph has at most
$3k-8$ edges.** Suppose it has at least $3k-7$. It is connected and
has no cut vertex. Indeed a disconnected planar graph on $k\ge6$ sites
has at most $3k-9$ edges, by applying the planar bound to each component
(with zero or one edge at sizes one or two). Two pieces meeting in one
vertex have at most $3k-9$ edges if both have at least three sites and
at most $3k-8$ if one is a pendant edge. Hence facial walks are simple
cycles. By Euler's formula all faces are triangles with at most one
quadrilateral, and there are at least $2k-6$ triangular faces.

Any three-cycle bounds a minor spherical triangle. Its vertices are
independent since distinct centres on a great circle cannot have all
three separations between $\pi/3$ and $2s<\pi/2$. For a convex combination
$x$ of its vertices,

$$
\|x\|^2\ge (2h^2-1)+(2-2h^2)/3=(4h^2-1)/3>q^2.
$$

Thus some vertex has dot product at least $\|x\|$ with $x/\|x\|$.
The minor triangle contains neither another centre nor an exposed
direction. Since there are other vertices, a triangular face is always
this minor side.

It follows that a quadrilateral face must contain $E$. Every direction
in $E$ has distance at least $\arccos(q/h)>3/4$ from every edge. Indeed
a convex combination of the edge endpoints has norm at least $h$ and
dot product at most $q$ with that direction. By
[Lévy's spherical isoperimetric inequality](https://yufeizhao.com/pm/sp19/pmnotes.pdf#page=86),
the open $3/4$-neighbourhood of $E$ inside the face has at least the area
of a cap of radius $\arccos(9/10)+3/4>23/20$. This is greater than $5/2$
in ordinary area.

The other side also has area greater than $5/2$. Each triangular
face contains three disjoint open sectors of radius $\pi/6$ at its
vertices. An opposite edge cannot cut such a sector since its directions
have dot product at most $1/(2h)<\cos(\pi/6)$ with that vertex, again
by normalising a convex combination. The sector angles sum to at least
$\pi$, so the six faces alone give at least $6\pi(1-\sqrt3/2)>5/2$.
Now the spherical perimeter inequality for a region of area $A$ gives

$$
(8s)^2\ge P^2\ge A(4\pi-A)>(5/2)(4\pi-5/2)>(8\cdot31/50)^2.
$$

This contradicts $s<31/50$, proving the improved edge count.

## From lenses to a bound per missing contact

Each small cap has fraction $(1-h)/2$. The lens of two caps is largest
at the minimum separation $\pi/3$. In coordinates where the two centres
are $(\pm\sin\alpha,0,\cos\alpha)$, the lens condition
$z\ge h/\cos\alpha+|x|\tan\alpha$ becomes stricter with increasing
half-angle $\alpha$. At minimum separation let $G,J,J$ be the angles of
the triangle from the two centres to a corner of the lens, $G$ at the
corner. The spherical cosine rule gives

$$
\cos G=\frac{1/2-h^2}{1-h^2},\qquad
\cos J=\frac{h}{\sqrt{3(1-h^2)}}.
$$

Take two sectors of angle $2J$ and subtract two triangles of area
$G+2J-\pi$. Equivalently, split the lens along its common chord,
subtracting a triangle from each sector. Dividing by $4\pi$ gives

$$
\frac{\pi-G-2hJ}{2\pi}<L=\frac{661}{100000}.
$$

Here $G>209868/100000$ and $J>61285/100000$. All angle comparisons
are in radians. [three.py](three.py) uses $314159/100000<\pi<355/113$
and bounds cosine by its degree 22 and 20 Taylor sums below and above,
respectively, by the alternating remainder.

For $k\ge6$ the case of exposed fraction below $1/20$ already suffices.
Otherwise subtract the lens bounds from the sum of the cap fractions.
We obtain a union fraction at least

$$
a=k(1-h)/2- M L,\qquad
M=\begin{cases}3k-8& k\ge6,\\3k-6&k=5.\end{cases}
$$

Growing this union by $t=\arccos q-s$ gives precisely the larger
contact caps. By spherical isoperimetry the exposed fraction is at most

$$
\frac{1+(1-2a)\cos t-2\sqrt{a(1-a)}\sin t}{2}
< b_k(12-k),\qquad
b_5=63/1000,\quad b_6=\cdots=b_{11}=119/2000.
$$

For a direct check, $10^5 a$ in order from 5 to 11 is
$39801,48290,55457,62624,69791,76958,84125$.
The addition formula $\cos t=qh+\sqrt{(1-q^2)(1-h^2)}$ puts
$10^5\cos t$ between 94681 and 94682, and $10^5\sin t>32175$.
In each row $1-2a>-\cos t$, so the enlarged comparison cap has
radius less than $\pi$. Use the upper cosine endpoint for positive
$1-2a$ and the lower one otherwise, move the radical to the right
and square the two positive sides.

## Recovering the contact count

Write $m$ for the number of pairs and $D=6n-m$. For minimum degree
six, Theorem 7 of Bezdek and Reid puts volume greater than
$(4\pi/3)/(7547/10000)$ in each Voronoi cell truncated at radius
$\sqrt2<R$. These pieces have disjoint interiors. Euclidean
isoperimetry and the area estimate give

$$
4\pi (n/(7547/10000))^{2/3}< |\partial U|
\le 4\pi R^2 (119/2000)\,2D.
$$

Since $(7547/10000)^{-2/3}>603/500$ and
$(603/500)q^2>7(119/2000)$, the claimed bound follows.

For $n\le13$ and minimum degree five, use $63/1000$ throughout.
Brunn–Minkowski applied to the disjoint unit ball interiors and a ball
of radius $R-1$ gives volume at least $(4\pi/3)(n^{1/3}+R-1)^3$.
Now $(q+(1-q)n^{-1/3})^2>7(63/1000)$, giving the same conclusion.

Finally use induction. For $n\le5$ the complete graph bound suffices.
At $n\ge6$ delete a point of degree at most four if present, and at
$n\ge14$ also allow degree five. Restoring a vertex increases $D$ by
at least two or one, respectively, whereas

$$
\frac72(n^{2/3}-(n-1)^{2/3})\le\frac73(n-1)^{-1/3}
$$

is strictly smaller in each range. The two area estimates cover
everything that remains.

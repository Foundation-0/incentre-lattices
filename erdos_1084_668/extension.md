# What can be added to an extremal 21-point set?

There are **45** incongruent 22-point sets with 60 unit distances and a
vertex of degree three. Exactly 33 have one such vertex and 12 have two.
The 45 pairwise distance multisets are distinct.

This is a classification of a subclass. Delete the degree-three vertex and
there must be 57 unit distances on the remaining 21 points. Conversely,
start at any [21-point maximiser](plane.md) and add successive points with
exactly 3, 4 and 4 neighbours already present. Up to congruence, the
following counts exhaust each prefix of this construction.

| Points | Unit distances | Classes |
|---|---|---|
| 22 | 60 | 45 |
| 23 | 64 | 13 |
| 24 | 68 | 9 |

Using only [Alexeev, Mixon and Parshall, Theorem 1](https://arxiv.org/pdf/2412.11914v2),
the 22-point count is within one edge of optimal. The
[September and October 2026 computational reports](https://artwaste.land/strata/the-sixty-first-distance/)
give matching upper bounds at all three orders and already rule out a
degree-four extension to 61 edges. Taking those computations as given
would make the class counts lower bounds for $C(22),C(23),C(24)$.
Our enumeration needs only the 21-point input, and does not verify those
larger searches.

## A flex with only two useful angles

Rows 52–55 contribute eight individual 21-point sets. Row 51 moves.
It is the Cartesian product of a wheel and a triangle, with the labelling
verified by `sweep` in `extensions.py`. Each wheel has six distinct unit
neighbours at its centre with consecutive directions differing by one
sixth-turn. They must form a regular hexagon since a change of sign
immediately retraces an edge of the hexagon. Opposite edges of each
four-cycle have equal directed vectors when oriented consistently, so
the three wheels are translates, and the centres form a unit triangle.

Put $U=\{\omega^k:0\le k<6\}$, $W=\{0\}\cup U$ and
$T=\{0,1,\omega\}$, where $\omega=e^{i\pi/3}$. Thus we have $W+zT$
with $|z|=1$. Rotating by sixth-turns preserves $W$, and
$\overline T=\overline\omega T$. Up to isometry we may take
$0<\arg z\le\pi/6$, since sixth roots give collisions. Equivalently,

$$
z=\frac{1+i\sqrt3 s}{1-i\sqrt3 s},
\qquad 0<s\le 2/\sqrt3-1 < 1/6.
$$

A new point can meet two sites in a single wheel only at a sum of adjacent
rim vectors relative to its centre. For a spoke both unit-circle intersections
lie on the rim, and for two rim sites the possibilities are the centre and
their vector sum, which already belongs to the wheel unless they are
adjacent. By symmetry consider the sum $1+\omega$. Its squared distances
to $W$ are 1, 3, 4 or 7, with exactly two equal to 1. If it meets a site
in a different layer we have $|d-zr|=1$ for some $r\in U$ and
$d=1+\omega-w$, $w\in W$. For squared length 7 this is impossible.
For 1 the vector $d$ belongs to $U$ and $zr$ turns it by $\pm\pi/3$.
For 3 the vector is $1+\omega$ and the turn is $\pm\pi/6$.
For 4 the vector is 2 or $2\omega$ and $zr=d/2$. All three cases force
$z\in U$. Hence a new site attaining three contacts has exactly one
in each layer.

## Testing all 343 triples

Let $a,b,c$ be squared side lengths of the selected triangle. Its
circumradius is one precisely when

$$
abc=4ab-(a+b-c)^2.
$$

Indeed the right side is sixteen times area squared and the left side is
positive at distinct points. For a difference of sites
$(u+i\sqrt3 v+z(x+i\sqrt3 y))/2$, multiplying its squared length by
$D=4(1+3s^2)$ gives

$$
(u^2+3v^2+x^2+3y^2)(1+3s^2)
+2(ux+3vy)(1-3s^2)+12(vx-uy)s.
$$

The code forms the polynomial $P=D^3(abc-4ab+(a+b-c)^2)$.
In 72 cases it vanishes identically and a site already occupies the unique
circumcentre. For 264 more the coefficients of
$[6(1+t)]^6P(t/(6(1+t)))$ have one weak sign and are not all zero.
Since $t>0$ parametrises $0<s<1/6$, none contributes a point there.
For the remaining seven cases the code checks these exact factorisations.

| Triples | $P(s)/P(0)$ | Eligible $s$ |
|---|---|---|
| 6 | $(1-9s+12s^2)(1+3s^2)^2$ | $(9-\sqrt{33})/24$ |
| 1 | $(1-12s+3s^2)(1-3s+3s^2)^2$ | $(6-\sqrt{33})/3$ |

Both displayed roots are below $3/20<2/\sqrt3-1$, and the larger
quadratic roots exceed $1/6$. This leaves two specific wheel sums for
the finite enumeration.

## Completing the count

Run `python3 -I -B extensions.py`. Every site in these two sums and the
eight rigid cases has coordinates $(x,\sqrt3 y)$ with
$x,y\in\mathbb Q(\sqrt{33})$. On every triple test the circumradius
equation and skip occupied centres. For squared sides $a,b,c$ opposite
the three vertices, use barycentric weights

$$
a(b+c-a),\quad b(c+a-b),\quad c(a+b-c).
$$

Their sum equals the right side of the circumradius equation. Dividing
by this sum gives the circumcentre, as one checks by subtracting squared
distances to successive vertices. Every site with at least three contacts
arises this way. The program counts its contacts directly and uses just
its first three neighbours to avoid repetition.

The two wheel sums contribute 6 and 1 sites. The rigid rows contribute
8, 6, 6 and 7 per class respectively. None has a fourth contact.
Equal spectra among extensions must pass a full distance-matrix
bijection check before the program merges them. The remaining 45 classes
are precisely the claimed ones. Repeating the triple test twice, keeping
sites with four contacts each time, gives the last two rows. At each stage
a congruence transports every extension, so one representative per class
suffices.

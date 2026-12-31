# Two restrictions on arbitrary double-angle tilings

Use $a=u^2$, $b=v^2-u^2$, $c=uv$, $d=v-u$ and $T(g)$ as in the [construction](PROOF.md). Neither restriction assumes a layout or an edge-to-edge tiling. The first concerns directions, the second counts vertices where one edge ends in the interior of another.

## Boundary by direction

I use the signed lengths of [Bonfioli](https://github.com/ElVec1o/erdos634_primes_and_N200) and the direction indexing and seam partitions of [Paliy's analysis](https://github.com/DenisUkranian/erdos-634-tilings/blob/d5f1ec7bed4e368297166d347e19590dc2bb9b24/research/2026-12-13/global/DOUBLE_THREE.md#L9-L18). The following calculations give the particular bounds here.

Write $z=\exp(i\alpha)$ with base direction 1. As $z+z^{-1}=v/u$ is rational and nonintegral, $z$ cannot be a root of unity. Each directed edge has direction $\pm z^k$ for a unique sign and integer $k$. This follows from the tile angles $\alpha,\pi-3\alpha,2\alpha$ by passing from the base across shared segments. The tiles are connected by such adjacencies, as a generic path between interior points misses the finitely many vertices.

Record a directed length $l$ in direction $\pm z^k$ as $\pm l X^k$, with $X$ formal. Interior contributions cancel after splitting at all endpoints. The identity $c-bz+az^3=0$ displays the three directed sides of one tile. Allowing rotation, reflection and either traversal, each tile boundary has one of the forms

$$
\pm X^k P,\quad\pm X^k Q,\qquad
P=c-bX+aX^3,\quad Q=a-bX^2+cX^3.
$$

Indeed $Q=X^3P(X^{-1})$. Orient all tiles counterclockwise and collect the signed counts as Laurent polynomials $p,q$. Thus

$$
pP+qQ=gb(v-uX-uX^{-1}).
$$

### A residue of two orientations

Both $P$ and $Q$ contain $u-vX+uX^2$. Cancelling it gives

$$
(v+uX)p+(u+vX)q=-gbX^{-1}.
$$

The coefficient at $-1$ modulo $v$ now gives

$$
p_{-2}+q_{-1}\equiv gu\pmod v.
$$

Consequently at least $\operatorname{dist}(gu,v\mathbb Z)$ tiles have one of these two orientations, disregarding the sign. Their edge exponents are $\{-2,-1,1\}$ and $\{-1,1,2\}$. Neither contains a horizontal edge. This congruence is precise for the signed polynomial equation alone. Starting with $(p,q)=(-gv,gu)X^{-1}$, add $jX^{-1}(u+vX,-v-uX)$ with $j$ nearest to $gu/v$. The sum of the two absolute coefficients is then exactly the distance. This does not construct a tiling.

**Thickness.** Consider an isosceles trapezium with parallel horizontal bases, legs of length $tub$ in the same directions as the target legs, and base difference $tvb$, for positive integral $t$. Suppose it splits into individual copies of $\Delta$ with a horizontal edge and parallelograms of arbitrary orientation. The boundary polynomial is unchanged with $g=t$ because the bases subtract. Parallelograms contribute zero in each direction, including any directions outside the powers of $z$. The same calculation forces $v\mid t$. This is sharp. In the construction the trapezium $MASO$ has $t=v$. Its third stack has horizontal axis, so both triangles in each cap subdivide into tiles with a horizontal edge, as does $ORS$. The rest consists of parallelograms.

## A lower bound on T-junctions

Let $J_T$ be the number of distinct T-junctions and $P_a$ the number of whole $a$ edges on the exterior. Put $D=u+v-2$. Then

$$
J_T\ \ge\ \lambda\bigl(g(u+v)+P_a\bigr).
$$

For $b-c\le 2d$ one can take $\lambda=D/v$. For $b-c>2d$ use

$$
\lambda=\min_{1\le t\le d}
\ \min_{k\in\{0,\lfloor tu/d\rfloor,\lceil tu/d\rceil\}}
\frac{x+ku+|kd-tu|-2}{x},\qquad x=tv+kd.
$$

The constant is optimal for the local edge matching inequality below. Global equality is a separate question.

### From signed lengths to a count of edges

Evaluate the boundary at $X=-1$. For either tile orientation, the signed count of $a$ edges at this evaluation is the negative of the signed count of $c$ edges, and the $b$ count equals the $c$ count. Thus the sum of signed $a$ counts over all tiles is

$$
-\frac{gb(v+2u)}{c+b-a}=-g(u+v).
$$

The base runs in direction $1$ and the two legs in directions $-z^{\pm1}$, so every exterior $a$ edge contributes $+1$. Hence the interior contribution is $-g(u+v)-P_a$.

On each line take the internal segments where whole tile edges match two lists of edges on opposite sides. Split at every point which is an endpoint on both sides. This is possible because a whole edge lies on the exterior or has tiles across its entire relative interior. The ends of each maximal collinear interval are endpoints on both sides. A crossing where neither edge ends cannot occur, since a tile occupies a half-disc at an interior point of an edge.

On each resulting segment let $A,B,C$ be the differences of the two lists' counts of edges of lengths $a,b,c$. The total of $|A|$ is at least $g(u+v)+P_a$, by the triangle inequality applied to the interior contribution. If the lists have $r,s$ entries, they give exactly $r+s-2$ T-junctions, all distinct. A point counted on one segment cannot be counted on another, since there is only one tile whose edge contains it in its relative interior at a T-junction.

### The local constant

Discard segments with $A=0$ and exchange lists to make $A>0$. We have

$$
aA+bB+cC=0,\qquad r+s-2\ge A+|B|+|C|-2.
$$

The integer solutions are precisely

$$
A=vt+dk,\qquad B=-uk,\qquad C=dk-ut.
$$

Indeed $u\mid B$, and after division by $u$, subtracting $dk$ from $A,C$ leaves the homogeneous relation for $u,v$. Write $L=A+|B|+|C|-2$. Since $A-C=(u+v)t$,

$$
L\ge D|t|+u|k|.
$$

This also holds at $t=0$, where $A=C\ge1$. If $b-c\le2d$ then $Dd\le uv$, so $L\ge DA/v$. Equality holds for $(t,k)=(1,0)$.

Now suppose $b-c>2d$. Nonpositive $t$ or negative $k$ cannot lower the minimum. For $t\le0$ we have $C\ge A$, $k\ge1$, hence $L\ge2A$. For negative $k$ we have $t>0$ and $L\ge Dt>DA/v$. It suffices to consider $t\ge1,k\ge0$.

* For $A\ge b$, use $b>c$ to obtain $L/A\ge1+a/b-2/b$, attained at $(t,k)=(d,u)$.
* If $A<b$ and $t>d$, then $k<u$. For fixed $k$ and $t\ge d$, $C<0$ and the ratio is $((u+v)t+uk-2)/(vt+dk)$. It increases with $t$ because $k(b-c)+2v>0$. Reduce $t$ to $d$.
* At fixed $t$ the quotient is linear fractional on either side of $k=tu/d$, and strictly increasing on the right since $(u+2d)vt-d(dt-2)>0$. The three indicated choices therefore suffice.

Every minimising relation can be realised as a pair of equal-length lists by putting positive and negative entries on opposite sides. If they had a common internal endpoint, splitting there would lower the total cost by two, contradicting the proved bound on both parts and $|A_1|+|A_2|\ge A$. Hence these lists realise the local constant. For example at $(39,68)$ the choice $(t,k)=(3,4)$ gives $(A,B,C)=(320,-156,-1)$ and rate $475/320$. Testing only $t=1$ misses it.

The linear order in $g$ is attained along an infinite sequence for every fixed shape. Subdivide a fixed tiling from the construction by a factor $n$. On an old internal segment all old common endpoints remain common. Bound the new T-junctions by the number of subdivision points on the finitely many old edges, which is $O(n)$. There are none inside an old tile. The new scale is $ng$.

# Eight occurrences on a six-vector shell

**Theorem.** Take nine points of the triangular lattice with no three collinear and no four concyclic. If a squared distance occurs exactly eight times and the whole lattice has just six vectors of that squared norm, then the points determine at least nine distances.

The lower bound is attained. In the basis $1,\omega$, with $\omega=e^{i\pi/3}$, take

```
(0,0) (1,0) (-1,1) (-4,-2) (-3,-2) (-4,-1) (2,-6) (3,-6) (2,-5)
```

| Squared norm | 1 | 3 | 19 | 21 | 27 | 28 | 31 | 37 | 39 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Occurrences | 8 | 1 | 5 | 3 | 4 | 7 | 3 | 3 | 2 |

Consequently any nine-point lattice example for [Erdős #217](https://www.erdosproblems.com/217) must have at least two unit orbits available on its most frequent shell. The theorem leaves these shells open. A single orbit already gives an infinite family of exclusions, since $q(a,b)=a^2+ab+b^2$ is even only when both coordinates are even and therefore $4^k$ has just six representations for every $k\ge 0$.

## Normalisation

Translate a point to zero and divide by a difference $z$ on the given shell. All coordinates in our basis are now rational. The lattice itself need no longer be integral in these coordinates, but every difference of squared norm 1 is a unit, and **every difference of squared norm 3 is a unit times $1+\omega$**. Indeed an original difference $a+b\omega$ of norm $3q(z)$ has $a\equiv b\pmod 3$, since $q(a,b)\equiv(a-b)^2\pmod 3$. Dividing by $1+\omega$ gives lattice coordinates $((2a+b)/3,(b-a)/3)$ and norm $q(z)$. This second consequence is what turns a potentially infinite circle of translations into six choices.

Suppose there are at most eight distances. The rest of the proof is a finite exhaustion, replayed by `python3 -I -B shell.py`. Squaring preserves all equalities of lengths. The two zero tests are the oriented area determinant and the determinant with rows $(1,a,b,q(a,b))$, expanded after translating one point to zero.

## The unit graph

Fix an edge at $(0,0),(1,0)$. From each connected set add every unit neighbour of every vertex and retain precisely the sets in general position. Such an ordering exists by growing a spanning tree from the edge. For sizes 2 through 5 the numbers of distinct sets through the edge are 1, 6, 13, 0. In particular there is no larger component. The possible pairs of vertex and edge counts are
$$
(1,0), (2,1), (3,2), (3,3), (4,3), (4,5).
$$
Summing to $(9,8)$ gives four cases. Write $D$ for the diamond (two equilateral triangles sharing an edge), $T$ for a unit triangle and $P$ for an induced three-vertex path. The four cases are

* a diamond, a four-vertex tree and an isolated point,
* a diamond, a path $P$ and an edge,
* a diamond, a triangle and two isolated points,
* a path $P$ and two triangles.

Every four-vertex tree contains an induced $P$. Thus in the first three cases we can pick seven points forming $D+P$ or $D+T$, and in the last we can work with each copy of $P+T$. The plus sign here means that the two pieces have no unit edge between them.

Use $D=\{(0,0),(1,0),(0,1),(1,1)\}$, its first three points for $T$ and $P=\{(0,0),(1,0),(-1,1)\}$. A path must turn through a configuration with angle $120^\circ$ at the middle vertex, since the other possibilities close a triangle or give a line. Rotate and translate the first piece to the displayed position. The second piece has six possible orientations for a path and two up to translation for a triangle.

## Translating the pieces

For pieces $U,V$ write $x$ for the translation of $V$. The internal squared lengths are 1 and 3. Between pieces the squared lengths are the functions
$$
q(x-h),\qquad h\in U-V.
$$
There are at least seven distinct centres $h$ in every case. Norm 1 between pieces is excluded by construction. The six choices at norm 3 for each centre give 346 shifts after removing duplicates within each orientation. None gives a permitted pair with at most eight distances.

Two different centres must therefore give equal values. Their bisector is linear because the quadratic terms cancel. For $h-k=(a,b)$ its equation is
$$
(2a+b)x_1+(a+2b)x_2=q(h)-q(k).
$$
The replay treats all intersections of distinct nonparallel bisectors separately. Away from these intersections the only equalities between different centres hold identically along the given line. Parametrise that line over the rationals by $x=p+tv$. Discard it if there are more than eight distinct squared-length polynomials, or if some fixed triple or quadruple violates general position identically. The determinants have degree at most four, so five evaluations of the **same determinant** suffice to prove an identity.

For the diamond cases eight admissible placements at intersections remain in this calculation. Each has eight lengths. Four lines survive, each with eight distinct polynomials. For $P+T$ there are twelve lines. Every remaining admissible intersection lies on one of them. Each admissible $P+T$ has at least five distinct lengths between pieces, including at the intersections. These are checks in `placements`.

## Why the diamond cannot be completed

If an additional point $y$ has squared distances $f,g,h$ to the first three vertices of the diamond, then
$$
\begin{pmatrix}2&1\\1&2\end{pmatrix}y
=\binom{1+f-g}{1+f-h}.
$$
At a fixed placement, try all triples from the eight values and test all resulting points against the seven already present. None extends these eight placements.

On a surviving line away from intersections, there are already eight values. If one of $f,g,h$ is 1 or 3 the point belongs to the six corresponding neighbours of that vertex. Otherwise all three come from the six nonconstant polynomials, which have the same quadratic coefficient $q(v)$. Hence $y$ is affine in $t$.

For each resulting trajectory, if a new squared-length polynomial occurs it must agree at the proposed parameter with one of the eight old polynomials. Take one new polynomial and solve all eight equations for rational roots. Check each root directly. For trajectories with no new polynomial, discard those violating general position identically. On each of the four lines just one trajectory survives, and every admissible special value tested above gives the same point as this trajectory at that parameter. Two distinct further points are required.

## Why the two triangles cannot coexist

Fix $P$. Pick two of the twelve lines, allowing repetition, with parameters $t,s$. Each triangle contributes at least five distinct values from its distances to $P$, and together they have room for six besides 1 and 3. At least four must be shared. On the second line at most three distinct nonconstant polynomials have the same linear coefficient, as checked in `placements`. Thus we may choose two matches
$$
f(t)=u(s),\qquad g(t)=v(s)
$$
with different linear coefficients for $u,v$. Subtracting cancels the quadratic terms on both sides, so $s=b+at$. Substitution in the first match gives a polynomial of degree at most two.

The 78 line pairs give 8,337 isolated parameter pairs and 116 affine identities, counting distinct results within each line pair. For an identity, substitute in the full nine-point configuration. If there are at most eight squared-length polynomials the replay finds a forced general-position violation. Otherwise among any nine distinct polynomials two must agree at the desired parameter, so it suffices to take all pairwise differences of the first nine and solve for their rational roots. Together with the isolated pairs this gives 8,552 parameter pairs after removing duplicates within each line pair. Of these, 1,767 pass the length count for the two copies of $P+T$ together. None passes the full test of at most eight lengths, exactly eight unit edges and general position.

The exhaustion uses no radius bound. It relies on the six-vector hypothesis both for the unit graph and for the norm-three step.

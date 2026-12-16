# Searching the fans and odd maps

`src/sphere_cover_opt.c` prints JSON. With three arguments `tau z h` it only estimates the worst negative inner product in the unsplit shifted family. All its scores are exploratory. The exact checks in [verify_exact_q.py](verify_exact_q.py) and [odd.py](odd.py) are independent of the executable. The C kernels use eight-entry zero-padded vectors so that a compiler can vectorise their dot products and scaled sums.

## Six-dimensional split search

The [construction and proof](REPORT.md#six-dimensional-construction)
use a broken edge between opposite phases of a five-coordinate face.
In the exploratory fit, the variables at each interior knot were the
omitted entry $h$ and its mates' weight $z$, fixing the other three
entries at one. For two segments the objective penalized negative
bilinear slacks over pairs of grouped cones. For three segments the
initial fit concentrated on the tight pairs with the same omission.
It maximized a common slack on their endpoints while optimizing a
separate reflection per pair. The full corner equality was held fixed.
The resulting knots were rounded to thousandths or millionths.

The C11 search starts from those two paths and varies $t$, the
four-coordinate minority weight and the displacement of $P$.
It tries $1/6$, the fitted tilt ($5/29$ or $217/1250$) and $3/14$,
each with weights $5/4,3/2,4/3$ and displacements shifted by
$-1/100,0,1/100$. It keeps the last successful point in this order.
This local grid does not reproduce the continuous fit. The separate
[Gram obstruction](REPORT.md#a-ceiling-for-shared-edges) rules out
the last tilt at its full-pair target.

The code sorts the relative sign bits inside each triple, keeping the
label fixed. It distinguishes omissions by triple, sign and whether
they coincide. At odd relative parity, swapping the cones handles the
other phase. For each of the resulting 732 or 1,647 grouped pairs,
the search first tries the label axis, both full-pair axes and any
integer directions already found.

For a new axis set $v_0=1$ and restrict to positive projections of
the generators. If $x\cdot y<0$, the reflection test becomes

$$
\sqrt{(v\cdot x)(v\cdot y)}
-\sqrt{-(1-C)(x\cdot y)/(2C)}\,\|v\|\ \ge\ 0.
$$

The left side is concave on this domain. The gradient at a violated
constraint gives a central cut for a five-variable ellipsoid search.
The search adds a small margin to the norm coefficient, rounds a
successful direction at increasing scales, and tests each integer
candidate on all 289 pairs. A failed numerical search is inconclusive.

The default exact replay uses fixed lists of 13 and 19 integer axes
in the verifier. The search independently constructs its own lists.
The Makefile passes the latter to the verifier as an extra check,
requiring the same rational paths, valid facet pairings and an exact
reflection for every representative. The two lists may differ.

## The four-dimensional threshold

Let $0\le t<1$ be the corner tilt and insist on attaining the full-pair value $C=(1-t^2)/(2+2t^2)$. Consider the [original cones](https://github.com/1337isnot1337/solved-conjectures/blob/4480a4d4a64d9e7940429b6200fd5cc80c02d958/results/simplex-sphere-cover/limit.md) with all proper partial rays unchanged. The largest feasible $t$ in this test is the unique positive root

$$1-7t-5t^2-5t^3=0,\qquad t=0.1293584077\ldots.$$

Take the common label to be coordinate 0, with first orthant parity times its $\eta$ sign equal to $-1$. Conjugate by the first sign vector. For orthants disagreeing in the three remaining coordinates, the full rays and a partial ray of the second cone are

$$x=(1-t,1-t,1+t,1+t),\quad y=(1+t,-1-t,-1+t,-1+t),\quad p=(1,0,-1,-1).$$

Since $x\cdot y=-C\|x\|\|y\|$, the derivative at $u=0$ of $x\cdot(y+up)+C\|x\|\|y+up\|$ is $(x+Cy)\cdot p$. This equals $3C-1-(3+C)t$, the displayed polynomial divided by $2(1+t^2)$. A negative value gives an actual counterexample at small positive $u$. For sufficiency up to the root, apply the reflections in the original proof. Its mixed bound is exactly this derivative. All other strict estimates there remain positive by substituting $t\le13/100$ and $C\ge48/100$. This proves the threshold for attaining the full-pair value. Allowing a looser $C$ changes the optimisation.

### How the search escapes this restriction

On each three-coordinate ray give the lone member of its $\eta$ group weight $z$, leaving the other two at 1. For the preceding pair $p_0=z$, so the derivative forces

$$z\ \ge\ Z(t)=2\frac{1-C+(1+C)t}{1+C-(1-C)t}.$$

For the reflection in the line $x+y$, the matching partial rays $(1,1,z,0)$ and $(1,-1,-z,0)$ give the additional necessary test

$$\frac{2C(1-t^2(z-1)^2)}{1+3t^2}-(1-C)z^2\ \ge\ 0.$$

For $z\ge1$ the left side decreases with $z$. The search bisects $t$ at $z=\max(1,Z(t))$ and tests the remaining generator pairs. For non-opposite orthants it first tries the diagonal matching their signs, then symmetric orthogonal maps $\pm(2vv^T/(v^Tv)-I)$ with integer components of magnitude at most four and $v_0>0$. This gives a numerical threshold near $(t,z)=(0.20168109,1.23314556)$ for this choice of opposite reflection.

A second search moves the omitted coordinate $k$ to $h\eta_k\prod_{j\ne k}s_j$. It alternates projections of a negated direction onto each cone, solving the nonnegative least-squares subproblem by coordinate descent. A shrinking three-parameter grid from $(0.24,1.28,0.05)$ gives $C\approx0.44993$. Projection can miss extrema. The bridge test instead maximises against each of the two segments of rays between a full and a partial vector, checking endpoints and the orthogonal projection onto the plane when both coefficients are positive. This tests a subset of pairs in the final fan, whose proof is in [REPORT.md](REPORT.md).

## Other searches

* For the 24-cell, each root $e_i+e_j$ has a normal cone with rays $e_i,e_j,e_i+e_j\pm e_k\pm e_l$. Apply coordinate signs and group the 24 cones into signed triangles with one omitted coordinate per antipodal pair. Eight of the 256 sign assignments cover every root exactly once. The projection search finds $C\approx0.57735$ for the best of these groupings.
* In dimensions 5 through 8 the parity sign uses the largest even initial segment. Odd dimensions keep the last coordinate undeformed. At each proper support $A$, the minority $\eta$ group gets weight $1+\delta/(m-|A|)$, other weights 1. Subtracting the largest nonnegative multiple of this positive ray inside its face strictly reduces support. Repetition gives a nested fan. The sign-independent partial magnitudes let the ray screen test the worst partial partner by reversing every sign except the common label.
* In dimension 8 the additional directions use Walsh characters indexed by binary triples. One uses a fixed nonzero row and parity of the even-indexed coordinates. For the other two, take the extended Hamming syndrome of a negative-coordinate mask, consisting of its parity and the XOR of its occupied indices. Its kernel is the length-eight first-order Reed–Muller code. Use the XOR as Walsh row (row 1 for zero) and parity as phase. The shifted variant first toggles coordinate 2. Complementing the mask leaves each direction unchanged.
* The ray grid uses $t=i/48$ for $1\le i\le12$ and $\delta=j/20$ for $0\le j\le6$. Its minimum required $C$ is only a necessary test. For balanced parity in dimensions 6 and 8 a separate grid tests every mixed and partial pair in opposite orthants with the full-pair reflection. Of $t=i/256$ up to $1/4$ and $\delta=j/100$ up to $0.30$, the largest passing $t$ were $28/256$ and $19/256$ respectively. Both unweighted cases already fail at $1/8$. See the exact counterexamples in the replay.

## Direct odd maps

For even $m\ge4$ split $\eta$ equally between $+1$ and $-1$. Write $s_j=\operatorname{sign}(x_j)$, choosing either sign at zeros, and $r_i=\min_{j\ne i}|x_j|$. With $D^2=1+(m-1)t^2$, define

$$D f_i(x)=\operatorname{clip}_{[a x_i-b r_i,\,a x_i+b r_i]}
\left(x_i+t\left(\prod_{j\ne i}s_j\right)\sum_{j\ne i}\eta_j|x_j|\right).$$

The maps are odd. For a max–min representation, take all choices $u$ of the signs off $i$. Let $g_u$ denote the expression being clipped with $u_j$ for $s_j$ and $u_jx_j$ for $|x_j|$. Put $U_{uj}=ax_i+bu_jx_j$ and $H_{uj}=ax_i-bu_jx_j$. Then

$$D f_i=\max_u\ \max_{w\in\{g_u,H_{uj}:j\ne i\}}\min\left(w,\min_{j\ne i}U_{uj}\right).$$

Matching signs give the clipped value. Any mismatch bounds the upper cap by $a x_i-b r_i$. Each linear form has norm at most $D$ when $a^2+b^2\le D^2$, so each map is 1-Lipschitz.

### Finite vertex test

Fold the signs by multiplying each output by $s_i$. The input magnitudes split into two groups by $\eta_j\prod s_k$, sorted within each. The unclipped value is now the magnitude at $i$ plus $t$ times the signed sum of all other magnitudes. Assume $0<t<1$ and $a\ge2b>0$. Within a group the folded forms increase with the magnitudes. Indeed the raw difference for two entries at distance $d$ is $(1\pm t)d$, while the caps increase by at least $(a-b)d$ because the two excluded minima differ by at most $d$.

Thus it suffices to put upper bounds of 1 on the largest folded form in each group. If $M$ is the largest magnitude, then $(a-b)M\le1$ and every form is at least $-bM\ge-1$. For either group maximum the excluded minimum equals the global minimum. Choose which group contains this minimum. In each group, either the upper cap is at most 1, or both the lower cap and raw form are at most 1. This gives eight bounded polytopes whose union is exactly the folded sublevel set $\max_i|D f_i|\le1$.

Both implementations intersect every choice of $m$ bounding hyperplanes and keep feasible vertices. The maximum squared norm $R^2$ is attained at a vertex by convexity. Homogeneity gives exact squared margin $1/(D^2 R^2)$. The C search sweeps $t$ from 0.08 to 0.22 in steps of 0.0004. It samples five $a$ values around $D^2\sqrt{(m-1)/(m(1+t^2))}$ and rounds $b$ down from $\sqrt{D^2-a^2}$. Python independently evaluates the chosen points with rational arithmetic.

| $m$ | $t$ | $a$ | $b$ | Distinct vertices | $m/(2D^2R^2)$ |
|---:|---:|---:|---:|---:|---:|
| 4 | 0.2052 | 0.9556 | 0.4616 | 35 | 0.54040568 |
| 6 | 0.1476 | 1.0035 | 0.3192 | 85 | 0.54225483 |
| 8 | 0.1048 | 1.0039 | 0.2628 | 163 | 0.53180492 |

These diagnostics concern only the selected maps. The reported cone bound uses the separate exhaustive bilinear certificate.

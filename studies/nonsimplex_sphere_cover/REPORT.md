# Sphere covers from split parity cubes

The six-dimensional block gives

$$
L \ \ge\ \frac{1797945}{3219178}=0.5585105887\ldots
\ >\ \frac{483}{866}\ >\ \frac{41}{74}\ >\ 1-\frac1{\sqrt5}.
$$

One bridge per half-edge gives $483/866$. A second bridge raises the
bound to within $1/200000$ of an upper bound for the shared-edge
construction below. That obstruction explains why the optimum suggested
by the corners alone cannot be attained this way. The unrestricted
asymptotic constant remains open.

**`exact` finite certificate, with a written reduction pending review; novelty `N0`.** The [exact replay](verify_exact_q.py)
checks the full fan and integer reflections without floating point: these are
finite per-input certificates replayed by one Python checker. The step to the
asymptotic constant is a written reduction pending independent mathematical
review. Its default mode needs no [search](SEARCH.md) output. The
[certificate](certificate.json) records both constructions. The
[model experiment](BENCHMARK.md) measures different decoders and makes
no use of the asymptotic bound.

## From a block to the asymptotic bound

For a unit sphere in $\mathbb R^n$ let $2u_n$ be the infimum of the largest
diameter among covers by $n+1$ sets. We use the normalisation of
[Kalai, §4.4](https://arxiv.org/pdf/1505.04952#page=9) and the
[limit theorem and block argument](https://github.com/1337isnot1337/solved-conjectures/blob/4480a4d4a64d9e7940429b6200fd5cc80c02d958/results/simplex-sphere-cover/limit.md)
from Cinna Davis's *Solved conjectures*. That argument gives the common
sphere and ball expansion $u_n=1-L/n+o(1/n)$, with $L\le\pi e/4$.

Suppose $m$ pairs of antipodal sets cover the sphere in dimension $m$,
with $x\cdot y\ge-C$ in each set. Put $a^2=(1-C)/2$. On a positive
cell prescribe $f(rx)=ar$ and on its negative prescribe $f(-rx)=-ar$
for $r\ge0$. The prescriptions are 1-Lipschitz by the reverse triangle
inequality on like signs and
$\|rx+sy\|^2\ge(r-s)^2+4a^2rs\ge a^2(r+s)^2$ on opposite signs.
Extend by the infimum of the prescribed value plus distance and take
the odd part. This gives $m$ odd 1-Lipschitz functions with
$\max_i|f_i(x)|\ge a\|x\|$. Block repetition now gives
$L\ge ma^2/2=m(1-C)/4$. The [finite table](FINITE.md) retains the
overhead of converting these functions to $n+1$ sets.

## Six-dimensional construction

Take $\eta=(1,1,1,-1,-1,-1)$, $s\in\{\pm1\}^6$, $\epsilon=\prod s_i$
and $w_j=s_j(1+t\epsilon\eta_j)$. The target in one cell is
$C=C_{\rm opp}(t)=2(1-t^2)/(3(1+t^2))$. Two full corners agreeing only
at their label attain $-C$ after normalization.

For every permutation of the coordinates let $i$ be the first entry,
$k$ the last and $S_j$ the first $j$ entries. Form rays $D_1,\ldots,D_4$
by restricting $s$ to $S_j$ and zeroing other coordinates. If $S_4$
meets one triple of $\eta$ in just one coordinate, multiply that entry
of $D_4$ by $4/3$.

The local coordinates in the next table are multiplied by the signs $s$
before use. A pair $(h,z)$ at scale $d$ puts $h/d$ at $k$, $z/d$ at
its two mates in the same triple, and $1$ at the other three coordinates.
Write $e=\epsilon\eta_k$. Start at $w$, visit the bridges for that
branch in order and finish at $P$. The table includes the factor
$e$ on the first entry of $P$. Since $s_k e=\eta_k\prod_{j\ne k}s_j$,
the actual $P$ is independent of $s_k$.

| $t$ | $d$ | $e$ | First bridge | Second bridge | $P$ |
|---|---:|---:|---:|---:|---:|
| $5/29$ | 1,000 | $+1$ | $(780,1378)$ | — | $(95,1079)$ |
| $5/29$ | 1,000 | $-1$ | $(380,843)$ | — | $(-95,1079)$ |
| $217/1250$ | 1,000,000 | $+1$ | $(815425,1383297)$ | $(275288,1161001)$ | $(227966,1139822)$ |
| $217/1250$ | 1,000,000 | $-1$ | $(414446,824142)$ | $(-58232,1062269)$ | $(-227966,1139822)$ |

For each consecutive pair $U,V$ along the path, assign the intersection of
$\operatorname{pos}(D_1,D_2,D_3,D_4,U,V)$ with the sphere to $(i,s_i)$.
Each broken edge retains all five labels except the omitted one.
Negation exchanges antipodal cells.

### Exact coverage and diameter checks

The verifier constructs all $64\cdot720$ flags and all segments on
each flag. Deleting one generator gives a five-ray facet. Each facet
occurs twice globally. For its matrix of five rows, the checker forms
the six signed $5\times5$ minors and verifies that the resulting normal
has strictly opposite dot products with the two deleted generators.
This proves nonsingularity and coverage by the boundary argument in
[Coverage](#coverage) below, now avoiding faces of dimension at most
four in $\mathbb R^6$.

For diameter, the checker uses the same [reflection inequality](#diameter-on-whole-cones)
as in dimension four. The reduction to a short list of tests is as follows.

1. In a common label $i$, move $i$ to 0, its mates to 1 and 2, and
   the other triple to 3 through 5. Multiply both cones by the first
   sign vector. The first cone now has phase $f=\epsilon\eta_i$.
   The second has relative signs $r$ with $r_0=1$ and phase $f\prod r_j$.
   This is an orthogonal change of coordinates. A triple exchange is
   accounted for by the phase.
2. For fixed phase, omission and segment, collect all generators over
   the remaining flag orders. This gives two segment endpoints and
   $1+4+6+4=15$ lower rays, one for each subset of up to three
   additional coordinates. A reflection valid for all $17^2$ pairs
   works simultaneously for every constituent pair of cones.
3. The verifier checks closure of these sets under all $2!\,3!$
   permutations fixing 0 and preserving the triples. It takes the
   lexicographically first simultaneous permutation of the relative
   signs and both omissions. If $\prod r_j=-1$ it can also exchange
   the two cones to start at phase $+1$, since the reflection is
   symmetric. The new first sign vector then supplies the frame.
4. At $b$ segments per flag this takes $2\cdot32\cdot5^2 b^2$ ordered
   groups to $183 b^2$ representatives. For each, one axis must work
   on every pair. The replay counts uses of the listed axes with
   multiplicities before this last quotient. Generator counts below
   count inequalities for accepted axes on representatives only.

| Bridges per half-edge | Cones | Paired facets | Ordered cone pairs covered | Representatives | Generator pairs | $C$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 92,160 | 276,480 | 707,788,800 | 732 | 211,548 | $272/433$ |
| 2 | 138,240 | 414,720 | 1,592,524,800 | 1,647 | 475,983 | $1010274/1609589$ |

### A ceiling for shared edges

Corner pairs of the same parity that agree only on two small coordinates
require $C\ge(1+4t+t^2)/(3(1+t^2))$. Equating this with $C_{\rm opp}$
gives $t=(\sqrt7-2)/3$ and suggests $L=(5-\sqrt7)/4$. Even the
unweighted five-coordinate rays have slack there, since
$(1+\sqrt7)/6>3/5$. The intervening edge imposes another constraint.

Assume the parity corners retain their six labels, the two corners
differing at coordinate 0 are joined by a continuous path in their
five common cells, and the covering respects even coordinate sign
changes. Assume the last three coordinates stay positive along this
path. These conditions hold for either table above and persist under
subdivision that retains these incidences. They are **restrictions on
the construction**.

Scale a point on the path to $x=(h,z_1,z_2,u_1,u_2,u_3)$ with
$\sum u_j=3$. The endpoints have first coordinates $(1+t)/(1-t)$
and $-(1-t)/(1+t)$. For $0\le t<1$ some point therefore has
$h=(1-t)/(3(1+t))$. Write $N=x\cdot x$.

* Suppose $z_1\le z_2$, exchanging indices in the argument if necessary.
  The corner $y=(-(1-t),1-t,-(1-t),-(1+t),-(1+t),-(1+t))$ shares
  label $(1,+)$ with $x$. Thus $-x\cdot y\ge 3(1+t)+h(1-t)$.
* Flip all signs except 0 and the coordinate of the smallest $u_j$.
  This even sign change preserves the latter label. Its image $x'$
  satisfies $x\cdot x'=2(h^2+\min_j u_j^2)-N\le2(h^2+1)-N$.

The two Gram inequalities imply

$$
\frac{[3(1+t)+h(1-t)]^2}{6(1+t^2)C^2}
\ \le\ N\ \le\ \frac{2(1+h^2)}{1-C},
\qquad
(1-C)\left(10+\frac{16t}{1+t^2}\right)\le12C^2.
$$

For $t=3/14$ and $C=374/615$, the left bound on $N$ is
$379725805/60636246$, greater than the right bound $1116020/208947$.
Even changing the reflection or subdividing the adjacent triangles
cannot restore this target with the stated incidences.

More generally the smallest positive $C$ allowed by the last inequality
increases with $t$, while $C_{\rm opp}$ decreases. At their crossing,
substituting $C_{\rm opp}$ and clearing positive factors gives

$$17t^4+40t^3+46t^2+8t-3=0.$$

The unique positive root lies between $173606/10^6$ and $173607/10^6$.
The checker verifies this bracket and the polynomial identity. Using
the upper endpoint in $3(1-C_{\rm opp})/2$ gives the upper bound
$1150696952245/2060278780898$ on the **block score** in this class,
even allowing a looser $C$. This exceeds the two-bridge score by
less than $1/200000$. Attainment at the root is unresolved.

## Four-dimensional construction

Index coordinates from 0 to 3, with mates $0,1$ and $2,3$. Take
$\eta=(1,1,-1,-1)$, $s\in\{\pm1\}^4$, $\epsilon=\prod s_i$ and
$w_j=s_j(1+t\epsilon\eta_j)$. The committed replays use

| Arithmetic | $t$ | $C=(1-t^2)/(2+2t^2)$ |
|---|---:|---:|
| Codec rational | $1292/5473$ | $28284465/63245986$ |
| Rational | $23184/98209$ | $9107509825/20365011074$ |
| Quadratic | $\sqrt5-2$ | $1/\sqrt5$ |

The rational score is $11257501249/20365011074$. At the endpoint
the block gives $1-1/\sqrt5$.

For each permutation $(i,j,l,k)$ let $A=s_i e_i$ and
$D=A+s_j e_j$. Define $P,B$ by the following table in coordinates
multiplied by $s$ (multiply back to obtain actual rays). Write $k'$ for
the mate of $k$ and $e=\epsilon\eta_k$.

| Ray | Coordinate $k$ | Coordinate $k'$ | Other two |
|---|---:|---:|---:|
| $P$ | $3e/50$ | $5/4$ | 1 |
| $B$ if $e=1$ | $18/25$ | $37/25$ | 1 |
| $B$ if $e=-1$ | $8/25$ | $17/25+t$ | 1 |

Assign both positive spans
$\operatorname{pos}(w,B,D,A)$ and $\operatorname{pos}(B,P,D,A)$
to the cell $(i,s_i)$, then intersect with the unit sphere. Negating
$s$ negates every generator. In particular each full ray still belongs
to all four indicated cells. The omitted coordinate of $P$ is independent
of $s_k$ in actual coordinates, so two neighbouring orthants can share
that ray even though it has moved across a coordinate plane.

The extra ray $B$ matters. The original unweighted partials obstruct
the full-pair bound as soon as $t>0.1293584\ldots$ by a directional
derivative at a corner. Moving $P$ helps, but the segment from $w$ to $P$
still contains troublesome directions. Splitting this segment and moving
its midpoint lets each half use a different reflection. The two smaller
entries on the negative branch sum to $1+t$, which reaches
$2(1-t)/(1+t)$ exactly at the endpoint.

### Coverage

There are $16\cdot24\cdot2=768$ cones. The checker groups the triples
obtained by deleting one ray, including across different labels. Each
of the 1,536 triples occurs exactly twice. For each triple a cofactor
normal has strictly opposite dot-product signs on the two omitted rays.
This also proves every basis is nonsingular.

Here is why the finite test suffices. A point in the relative interior
of any facet has a neighbourhood in the union. The other three basis
coefficients remain positive on each side and the fourth switches sign
across the common span. Thus the boundary of the closed union is contained
in the finite union of faces of dimension at most two. If a point lay
outside, a segment from an interior point to an exterior point could be
chosen to miss all those faces, by varying the endpoints in open balls.
Such a segment would have to cross the boundary, a contradiction.

For a rational input in any orthant the coefficients in a chart are
$\alpha_j=(n_j\cdot x)/(n_j\cdot g_j)$, where $n_j$ is the cofactor
normal to the other three rays. Testing these signs finds a nonnegative
witness by the coverage argument. The function **coordinates** implements
this inverse and the replay exercises it on every rational chart. For
the original block, subtraction of the largest allowed multiple of its
positive full ray leaves a proper support. Nested level differences of
that residual are the nonnegative partial coefficients.

### Diameter on whole cones

For each ordered pair of cones in the same cell the checker finds one
axis $v$ that works for all 16 generator pairs. It forms
$R=2vv^T/(v^Tv)-I$, checks symmetry and $R^TR=I$, and checks

$$
x\cdot y+C\,x\cdot Ry\ \ge\ 0.
$$

The same inequality holds for both nonnegative spans by bilinearity.
Cauchy–Schwarz gives the desired $x\cdot y\ge-C\|x\|\|y\|$. This step
is essential because interior combinations can be worse than the rays.

The small list of axes is in **axes**. Move $i$ and its mate to the first
two positions, multiply both inputs by the first sign pattern and try both
orders of the last two coordinates. The second pattern supplies another
choice of signs for the axis. Undoing this signed permutation conjugates
the reflection by an orthogonal matrix. The checker visits all ordered
pairs, memoising identical transformed inputs. All denominators are
positive and cleared before comparison. At the endpoint the sign of
$a+b\sqrt5$ with unlike signs is the sign of $a$ times that of $a^2-5b^2$.

| Replay | Ordered cone pairs | Generator pairs | Zeros |
|---|---:|---:|---:|
| Earlier $t=1/8$ | 512 | 32,768 | 64 |
| Codec rational ($t=1292/5473$) | 73,728 | 1,179,648 | 2,304 |
| Rational split ($t=23184/98209$) | 73,728 | 1,179,648 | 2,304 |
| Algebraic split | 73,728 | 1,179,648 | 6,784 |
| Eight-dimensional lift | 147,456 | 2,359,296 families | 0 |

The [receipt](certificate.json) also checks the earlier least positive
value $19/1040$ and rejects a collapsed six-dimensional bridge, a missing cone, a nonisometry and $t=1/4$
with the proposed full-pair threshold.

### Sharpness under the corner incidences

For $0\le t<1$, suppose every $w_s$ belongs after normalisation to
each $(i,s_i)$. Two corners agreeing only at $i$ require
$C\ge(1-t^2)/(2+2t^2)$. For another pair let $i$ and its mate have
the smaller magnitude $1-t$ and flip just the two larger coordinates.
Their dot product is $2(1-t)^2-2(1+t)^2=-8t$, so $C\ge2t/(1+t^2)$.
The first bound decreases and the second increases. They meet at
$t=\sqrt5-2$, giving the smallest possible $C=1/\sqrt5$ in this family.

This endpoint is also the supremum of the corresponding rational
certified lower bounds for $L$. At every zero of the chosen endpoint
bilinear forms the checker additionally requires $x\cdot y<0$, hence
$x\cdot Ry>0$. Increasing $C$ slightly makes all inequalities strict
simultaneously. The facet determinants already have strict signs, and
all shared-ray identities persist by construction. By continuity one may
then approximate $t$ and each axis by rationals, using a rational $C$
arbitrarily close from above. Reflection in a rational line remains
exactly rational and orthogonal. No claim of sharpness extends to other
corner patterns or arbitrary odd maps.

### Harmonic Riesz energy on the same family

Write $u=(1-t^2)/(2+2t^2)$ and $v=2t/(1+t^2)$. Clearing denominators
gives $4u^2+v^2=1$. The checker counts the dot-product polynomials
before normalization for all 120 unordered pairs. The normalized
values $-1,0,+u,-u,+v,-v$ have multiplicities $8,32,32,32,8,8$,
respectively, counting coincident values by their polynomial class.
For normalized corners $x_s$, the unordered-pair energy is

$$
E_2=\sum_{s<r}\|x_s-x_r\|^{-2}
=18+\frac{32}{1-u^2}+\frac{8}{1-v^2}
=68+\frac{2(1-5u^2)^2}{u^2(1-u^2)}.
$$

The unique minimum on $0\le t<1$ occurs when $u^2=1/5$, equivalently
$u=v$ and $t=\sqrt5-2$. Thus the harmonic minimum and the optimum
under these corner incidences coincide. This is a statement about the
one-parameter family. The verifier checks the endpoint in
$\mathbb Z[\sqrt5]$ after clearing denominators. Its rational replay
uses the eighth convergent of $[0;\overline4]$.

## Eight dimensions and obstructions

Select the four-block of larger norm and apply its signed label. For the
first block lift each generator $g$ to the family $(g,z)$ with
$\|z\|\le\|g\|$. If $x=\sum\alpha_jg_j$ dominates $z$ and $x\ne0$, choose
$z_j=(g_j\cdot x)z/\|x\|^2$. Then $\sum\alpha_j z_j=z$ and
$\|z_j\|\le\|g_j\|$. This gives rational witnesses for rational inputs.
Zero is automatic and the other block uses a coordinate swap.

For the enlarged lifted cones use $C_8=29/40$ and
$R_8=\operatorname{diag}(R,-I_4)$. The worst extra term is
$-(1-C_8)\|g\|\|h\|$. The checker tests the sign before squaring and
compares exact integers for every pair of generator families. This alone
gives $L\ge11/20$. For the actual dominant-block cells, the stronger
$C_8=(1+C)/2$ follows directly from the four-dimensional bound as shown
in [the benchmark](BENCHMARK.md). The product preserves the block score.

For the unsplit balanced parity family let $s$ be all positive and let
$r$ agree only at coordinate 0. Zero coordinate 1 in each to obtain
$x,y$. Use the full-pair value of $C$ and the axis $w_s+w_r$.

| $m$ | $t$ | $C$ | Mixed $B(w_r,x)$ | Partial $B(x,y)$ | Partial cosine |
|---:|---:|---:|---:|---:|---:|
| 6 | 1/8 | 42/65 | −9/40 | 93/1495 | −3/5 |
| 6 | 1/4 | 10/17 | −65/68 | −67/119 | −3/5 |
| 8 | 1/8 | 189/260 | −157/416 | −505/3692 | −5/7 |
| 8 | 1/4 | 45/68 | −349/272 | −1565/1564 | −5/7 |

At $1/4$ the partial rays alone violate the target diameter. At $1/8$
the negative mixed value is the derivative along $w_s+u x$ at the
tight full pair, so even a different reflection cannot rescue that
unsplit cone. [Search notes](SEARCH.md) give the weighted, coded and
24-cell screens and a separate exact vertex test of direct odd maps.

## Finite dimensions and compression

* [Finite witnesses](FINITE.md) give exact upper bounds for
  $n=5,6,7,8,9,12,16$. The revised block beats the earlier block in
  every row. Both lose to the simplex there. A direct six-cycle deformation
  beats the simplex in each row, with the smallest gain at $n=16$.
* [SmolLM2-135M](BENCHMARK.md) uses a separate four-dimensional
  nearest-direction decoder with two indices per byte. Centered
  Hadamard crown reduces logit KL against centered axes from 3.86 to
  2.91 at 2.25 bits per scalar and from 4.03 to 2.51 at 3 bits, over
  512 teacher-forced WikiText-2 predictions. Absolute perplexity stays
  far above the uncompressed baseline. GT cube and GT $D_4$ lead
  their respective rate comparisons.

### Bit precision and cut rank

The [rank theorem in Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L473)
requires a product of shared indices $Y=Z+G+E$, with dyadic $Z$ on
$2^{-b}\mathbb Z$, divisible $G$ on $2^q\mathbb Z$ and relative
Frobenius error $\epsilon<1$. It gives

$$
\operatorname{rank}Z\ \ge\
(1-\epsilon^2)r\frac{q-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{q+b}.
$$

Ordinary attention weights have no such shared-index specification and
a direction index length does not determine $b$. The [control](rank_control.py)
therefore uses $Y=I_{128}$, $q=8$, $G=0$. It applies the same three-bit
codecs to the diagonal tiles, preserves zero blocks and rounds the
reconstruction to the dyadic grid. Ranks and squared errors are exact
after rounding. The logarithmic curve is numerical.

| Fractional bits $b$ | 0 | 1 | 2 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|---:|---:|
| Axis or cover lower bound | 128 | 113.78 | 102.40 | 85.33 | 64 | 42.67 |
| Root shell lower bound | outside domain | 49.78 | 32.66 | 31.60 | 22.77 | 15.18 |
| Axis or cover rank | 128 | 128 | 128 | 128 | 128 | 128 |
| $D_4$ rank | 96 | 96 | 96 | 96 | 96 | 96 |
| $E_8$ rank | 112 | 112 | 112 | 112 | 112 | 112 |

[All curves](rank.json) include simplex and Gaussian controls. A null
entry means $\epsilon\ge1$. The identity is especially easy for both
signed-axis decoders. This comparison gives no rank guarantee for the model.

## Replay and scope

From this directory run **make check** with Python 3.11 or later and a
C11 compiler supporting AddressSanitizer and UndefinedBehaviorSanitizer.
It runs the search, the weight-free 768-cone codec check, both sanitizer
harnesses and three isolated exact replays against the recorded JSON. **make benchmark** additionally needs
the pinned local model and WikiText-2 test file as described in
[the protocol](BENCHMARK.md), and an interpreter with NumPy, tokenizers
and PyArrow, selectable via ML_PY. **make clean** removes local
build outputs. The benchmark is offline and CPU-only. No model files are
distributed.

The prior-work check covered the cited proof and its source audit, the
repository's pull requests and web searches for Kalai, antipodal sphere
covering, the leading constant, the fraction 67/130 and deformed cubes.
It does not establish priority. The geometric construction, code, checks
and text received Codex (GPT-6) assistance. Human review is pending.

# A parity cube with a split edge

The four-dimensional block below gives the rational bound

$$
L\ \ge\ \frac{34961521}{63245986}=0.5527864013\ldots
   \ >\ \frac{11}{20}\ >\ \frac{67}{130}.
$$

At the algebraic endpoint it gives **$L\ge 1-1/\sqrt5$**. This is sharp
among covers retaining the specified corner incidences. The exact
asymptotic constant for unrestricted covers remains open.

**Evidence.** Written reduction with a VERIFIED exact finite computation,
pending independent mathematical review. The [replay](verify_exact_q.py)
uses no floating point and reads no search results. [Searches](SEARCH.md)
and [model measurements](BENCHMARK.md) are separate computations. The
quantisation outcome is **MIXED**. A smaller maximum separation within a
cell came with higher reconstruction error at the 99.9th percentile.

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

## Four-dimensional construction

Index coordinates from 0 to 3, with mates $0,1$ and $2,3$. Take
$\eta=(1,1,-1,-1)$, $s\in\{\pm1\}^4$, $\epsilon=\prod s_i$ and
$w_j=s_j(1+t\epsilon\eta_j)$. The two replays use

| Arithmetic | $t$ | $C=(1-t^2)/(2+2t^2)$ |
|---|---:|---:|
| Rational | $1292/5473$ | $28284465/63245986$ |
| Quadratic | $\sqrt5-2$ | $1/\sqrt5$ |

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
| Rational split | 73,728 | 1,179,648 | 2,304 |
| Algebraic split | 73,728 | 1,179,648 | 6,784 |
| Eight-dimensional lift | 147,456 | 2,359,296 families | 0 |

The [receipt](certificate.json) also checks the earlier least positive
value $19/1040$ and rejects a missing cone, a nonisometry and $t=1/4$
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
* [SmolLM2-135M](BENCHMARK.md) uses real weights and a 128-token prefill.
  At three bits per scalar the four-dimensional cover has weight MSE
  0.01577 against 0.01539 for nearest axis and 0.00822 for $D_4$.
  Its weight p99.9 chord error rises from 0.96045 to 1.06166. Cache
  attention KL falls from 0.76841 to 0.73853 nats. Dimension eight has
  the same trade-off, though projection KL increases there.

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
It runs the search, both sanitizer harnesses and three isolated exact
replays against the recorded JSON. **make benchmark** additionally needs
the local snapshot specified by SMOLLM2_DIR and an interpreter with
NumPy and tokenizers, selectable via ML_PY. **make clean** removes local
build outputs. The benchmark is offline and CPU-only. No model files are
distributed.

The prior-work check covered the cited proof and its source audit, the
repository's pull requests and web searches for Kalai, antipodal sphere
covering, the leading constant, the fraction 67/130 and deformed cubes.
It does not establish priority. The geometric construction, code, checks
and text received Codex (GPT-6) assistance. Human review is pending.

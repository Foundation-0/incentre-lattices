# Directional stability for odd polygons

Ahraz Arifuddin

How much area can a tree lose by putting too much length in one direction?
In [Section 5 of *Odd polygon hulls*](https://github.com/mgpai22/math/blob/main/odd-polygon-hulls/results/odd-polygon-hulls/paper/main.tex),
the answer depends on the least cost of a nonconstant Fourier mode.
The [review](https://github.com/mgpai22/math/blob/main/odd-polygon-hulls/results/odd-polygon-hulls/REVIEW.md#limits-of-verification)
leaves the direction estimate informal.

Put $k=2m+1$, $m\ge1$, $\theta=\pi/k$ and
$S_{ij}=\sin(|i-j|\theta)$. Write $L=\sum_j w_j$. The sharp estimate is

$$
\frac{\tan\theta}{2}\left\|w-\frac{L}{k}\mathbf1\right\|^2
\le \frac{L^2}{k}\cot(\theta/2)-w^\top S w.
$$

The paper gives $4\,\mathrm{area}(H)\le w^\top S w$. Substitution gives the
directional inequality there. The tree construction, the branching argument
and the asymptotic estimate on the hull deficit are outside this study.

## Where the constant comes from

Write $s_j=\sin(j\theta)$ and $c_j=\cos(2rj\theta)$. The difference of
the two product-to-sum recurrences gives

$$
F_{j+1}-F_j=2s_j c_j(c_1-\cos\theta),\qquad
F_j=s_{j-1}c_j-s_jc_{j-1}.
$$

The end values are $-s_1$ and $s_1$. Summing gives
$\lambda_r(c_1-\cos\theta)=s_1$.
The constant mode has eigenvalue $\cot(\theta/2)$. Every other eigenvalue
is negative. Reflection and strict cosine monotonicity put the largest
denominator $\cos\theta-c_1$ at $r=m,m+1$, where it is $2\cos\theta$.

Each nonconstant real Fourier coordinate contributes its square times
$-\lambda_r-\eta$ to the slack, with $\eta=\tan(\theta)/2$.
Equality holds precisely when every coordinate of larger cost vanishes.
A balanced vector has this property. So does a unit vector in the last
frequency pair. Increasing the constant by any positive amount makes the
slack negative on that vector. For $k=3$ the pair exhausts the centred space.

## The pentagon

Let $s=\sqrt5$ and $u=\sqrt{5+2s}$. Then $2\eta=(s-2)u$,
$\gamma=u+\eta=su/2$ and $\alpha=(15+7s)/200$.
The eigenvalues in order of frequency are
$u,(s-3)u/2,-\eta,-\eta,(s-3)u/2$.

| Quantity | Primitive polynomial |
| --- | --- |
| $\alpha$ | $2000x^2-300x-1$ |
| $\eta$ | $16x^4-40x^2+5$ |
| $\gamma$ | $16x^4-200x^2+125$ |

Lean checks the polynomial evaluations after clearing denominators and the
nonzero power-basis minors. For the quartics the columns are the first four
powers starting at 1, in the basis $1,s,u,su$. The even powers occupy the
first two rows and the odd powers the last two. This proves minimality by
linear independence over the rationals. The tower has degree four since
the norm of $5+2s$ is 5, a rational nonsquare. The field-degree and linear
independence arguments here are mathematical interpretations of the
certificates. Lean also checks $1/3<\eta<3/8$ by signed square comparisons.

There is a shorter proof for five directions. Write $J$ for the all-ones
matrix, $P_1$ for the projector onto the first frequency pair and
$D=20P_1$. In units of $u/800$ the upper and lower forms have matrices

$$
A=160J-800S/u,\qquad B=800(\eta/u)(I-J/5).
$$

The entrywise identity $A-B=(5-2s)D^\top D$ turns the slack into five
squares. This proves the bound for arbitrary vectors over any ordered
scalar system realising the integer pairs. Rational vectors are included
by embedding their entries in the ordered extension. The witness
$w_j=4\cos(4\pi j/5)$ has sum zero and squared norm 40. Adding a constant
can make every entry positive without changing the centred vector.

## Proof boundary and reproduction

[OddPolygon.lean](OddPolygon.lean) imports only Init.

* `TrigTable` takes the recurrences, endpoints, angle identities and cosine
  order as hypotheses. It derives the telescoping formula, signs and minimum.
* `OddCirculantKernel` takes a normalised real eigenbasis, reconstruction,
  self-adjointness and the constant projection identities. It derives
  Parseval, `directionalStability`, the equality criterion and `sharpness`.
* `Pentagon.Realisation.pentagonStability` uses the matrix entries directly.
  It needs the scalar laws and an order-preserving interpretation of
  integer pairs. It has no Fourier hypotheses.
* `Cyclotomic` checks finite polynomial tables at 3, 5, 7, 9 and 11.
  These are separate closed computations. They do not construct Lean
  instances of the ordered scalar or Fourier structures. The embedding
  of rational vectors and the interpretation of the tables as real
  trigonometric functions remain external to Lean.

The [exact verifier](verify_odd_polygon_spectral_stability.py) works with
$x=2\cos\theta$. Its polynomial is $U_m(x/2)-U_{m-1}(x/2)$,
with the factor $x-1$ removed at nine. The sine difference formula puts
the largest root at the required angle. Disjoint rational sign changes
exhaust the degree. Bisection then isolates that root. All sine entries
and eigenvalues are divided by $\sin\theta>0$, so the matrix tests use
rational polynomial arithmetic. The verifier checks real synthesis,
the full eigenbasis, matched totals and perturbations. The pentagon also
has an independent pair multiplication check and a quadratic tower check.

Run [verify.sh](verify.sh) in this directory with Lean 4.36.0 and Python 3.
It checks the build, the [61 axiom reports](axioms.log), fresh kernel replay
and the [2,779 exact checks](ODD_POLYGON_SPECTRAL_STABILITY_CERT.json)
in three isolated modes. Each run must reproduce the same bytes.

# A sharp all-wave bound for the two-site cube

With equal unit masses at the two joints, one can maximize a uniform lower
bound on squared frequency per unit material. In the class below, the exact
optimum is **$(10-4\sqrt{3})/39$**. The softest normalized wave occurs at
$(\pi,\pi,0)$ and its permutations. The optimizer has cubic elastic symmetry.
The isotropic shear example in the main dossier has different member sizes.

## Model and objective

Use unit periods, $A=0$, $B=(1,1,1)/2$ and unstressed axial springs
$k=EA_{\rm bar}/\ell$ with common $E=1$. Only $A$ has the three axial
unit bars. The eight arms from $B$ have vectors $s/2$ for $s\in\{\pm1\}^3$.
Impose affine dilatation equilibrium and isotropic second moment
$\sum k\,d d^T$, where $d$ is the bar vector. Equilibrium cancels the
linear sign moments of the arm weights, and isotropy cancels their pair
moments. The constant and cubic terms are the only remaining basis
functions on the sign cube. Each arm contributes equally to all three
diagonal entries, so the axis weights must coincide. Write

$$
k_s=h(1+\delta s_1s_2s_3),\quad k_{\rm axis}=a,\quad
S=8h/3,\quad r=4a/S,\quad
W=\sum k\ell^2=3a+6h=3S(r+3)/4 .
$$

Take $a,h>0$, $|\delta|<1$. The optimization allows all these weights at
fixed $W$. No other support, variable joint positions or changes in mass
are included.

Use physical Bloch phase $\exp(i q\cdot x)$ at each joint position $x$,
$q\in[-\pi,\pi]^3$, and complex amplitudes $u,v$ at $A,B$. Set
$x_i=\sin(q_i/2)$, $c_i=\cos(q_i/2)$, $P=\operatorname{diag}(x_i^2)$,
$t=\operatorname{tr}P$. The stiffness form is twice the potential energy,

$$
(u,v)^* K(q)(u,v)
=4a\,u^*P u+\sum_s\frac{k_s}{3}
\left|s^T(v-e^{i s\cdot q/2}u)\right|^2 .
$$

The quantity optimized is
$\inf_{q\ne0}\lambda_{\min}(K(q))/(W t)$.
Since $t\sim |q|^2/4$, a positive value gives acoustic scaling from below
and excludes any nonzero-wave mechanism. At $q=0$ the form reduces to
$S\|u-v\|^2$, leaving exactly three translations. The frequency
interpretation requires unit point masses, independent of the bar weights,
and massless bars. Distributed mass, joint compliance, bending, buckling
and finite specimens would require separate models.

## A sharp upper bound

At $q=(\pi,\pi,0)$ the arm phase is $-s_1s_2$. The cubic imbalance cancels
in the diagonal and coupling blocks. On $(u_1,v_2)$ the matrix $K/S$ is
$\left(\begin{smallmatrix}1+r&1\\1&1\end{smallmatrix}\right)$.
Its smaller eigenvalue is $2\alpha(r)$, with
$\alpha(r)=(2+r-\sqrt{r^2+4})/4$. Here $t=2$, so the objective is at most
$4\alpha(r)/[3(r+3)]$. Its derivative has the sign of
$\sqrt{r^2+4}+4-3r$, strictly decreasing through zero at
$r_*=(3+\sqrt3)/2$. This gives the stated optimum once attainment is
proved. No uniqueness in $\delta$ is claimed.

## A certificate for every wave

Set $\delta=0$. Summing the phases gives

$$
\frac{K}{S}=\begin{pmatrix}I+rP&-F\\-F&I\end{pmatrix},
\quad F_{ii}=c_1c_2c_3,\qquad F_{ij}=-x_i x_j c_k
\quad (\{i,j,k\}=\{1,2,3\}).
$$

For each row below let $y=1-\alpha t>0$. The Schur complement of the
bottom block shows that $K/S\succeq\alpha t I_6$ iff
$M=y^2 I+r yP-F^2\succeq0$. Both rows attain equality at the wave above.

| $r$ | $\alpha$ | $d$ | $D$ | multiplier powers | positive coefficients |
|---|---|---|---|---|---|
| $2$ | $1-\sqrt2/2$ | 2 | 2 | 0, 0, 0 | 24, 115, 321 |
| $(3+\sqrt3)/2$ | $(3-\sqrt3)/4$ | 4 | 3 | 0, 1, 5 | 24, 206, 1706 |

Here is a finite coefficient check for the whole Brillouin zone. For
$|q_i|<\pi$ set $b_i=\tan(q_i/2)$,
$L=\prod_i(1+b_i^2)$, $Z_i=b_i^2\prod_{j\ne i}(1+b_j^2)$ and
$H=dL-d\alpha\sum_i Z_i$. Define $B_{ii}=1$ and $B_{ij}=-b_i b_j$ for
$i\ne j$. Then $F=B/\sqrt L$ and

$$
d^2 L^2 M=H^2 I+dr H\,\operatorname{diag}(Z_i)-d^2 L B^2 .
$$

Take one principal minor of each size 1, 2, 3 in the displayed polynomial
matrix. All others follow by permuting the coordinates. Multiply each by
$L$ raised to the corresponding power in the table. Expansion leaves
only even monomials, all with positive or zero coefficients. The script
uses integer polynomials and reduces $w^2=D$ for $w=\sqrt D$. For
coefficients $m+n\sqrt D$ with opposite signs it compares $m^2$ to $Dn^2$.
Thus all principal minors are nonnegative. Continuity covers the omitted
boundary planes. This proves the bound without a wavevector grid.

For arbitrary positive weights in this class, comparison of each spring
with the second row at the same $h$ gives

$$
K(q)\succeq S\min\{r/r_*,1-|\delta|\}\,\alpha(r_*)\,t I_6 .
$$

In particular the dossier's $h=a=1,\delta=1/2$ cube has a guaranteed
normalized coefficient of at least $(3-\sqrt3)/27$. This comparison
need not be sharp for that cube.

## Reproduce

Run in this directory with Python 3 and SymPy 1.14.0.

```sh
python3 -B -O acoustic.py
python3 -B -O acoustic.py --overclaim
```

The first command prints both positive-coefficient counts and exits 0.
The second deliberately raises the second row's $\alpha$ by $1/64$.
Its shifted two-by-two determinant at $(\pi,\pi,0)$ is negative, so the
checker reports a violation and exits 1 even with assertions disabled.

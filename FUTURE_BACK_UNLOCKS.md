# Future-back unlocks: the incentre as an anti-conformal point

Sean Moran and Francesco Cordella, *A sharp four-equilibrium bound for three positive Riesz charges and uniqueness of the minimum on a simplex*,
[arXiv:2612.22234](https://arxiv.org/abs/2612.22234), [doi:10.5281/zenodo.25067638](https://doi.org/10.5281/zenodo.25067638).
See [the study and exact checks](https://github.com/Foundation-0/math0/pull/134). The potential-theoretic half
of the same study (power-mean curvature, multiple minima, flat tetrahedra) goes to
[Foundation-0/point-charges](https://github.com/Foundation-0/point-charges).

The question was whether the incentre calculation could tell us anything about the entire critical curve. It can. The [proof and exact checks](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/RIESZ_CLASSIFICATION.md) also explain why the charge image can have cusps while the physical oval remains smooth.

Setting. Positive charges at the vertices of a simplex, potential $V_\alpha(p)=\sum_iq_i\|p-a_i\|^{-2\alpha}$. At an
equilibrium the paper's weights $\lambda_k(p)$ and unit directions $n_k$ to the vertices define the frame operator
$S(p)=\sum_k\lambda_kn_kn_k^\top$, with trace one. Write $d=\alpha+1$ and $r=\alpha/(\alpha+1)$.

## 1. Universal incentre clearance (exact)

For a triangle with sides $a,b,c$, perimeter $P$ and twice-area $A$, the incentre has $\lambda=(a,b,c)/P$,
$R_1=bc(P-2a)/P$ cyclically and $J=abc/P$. Cauchy–Binet with the sub-triangle areas gives
$\det S=A^2\lambda_1\lambda_2\lambda_3J/(R_1R_2R_3)$, and Heron's identity turns this into $1/4$. With trace one,
$S(I)=I_2/2$ for every triangle and every $\alpha>0$. The critical curve is
$4d^2A^2\lambda_1\lambda_2\lambda_3J=(2d-1)R_1R_2R_3$, so the incentre stays clear of it by

$$\frac{\alpha^2}{4(\alpha+1)^2}>0.$$

No threshold and no triangle shape lets the two touch.

## 2. Contact-normal anti-conformal incentre theorem (exact symbolic)

Identify the plane with $\mathbb{C}$. Then $S=I_2/2$ iff $S_{\mathrm{aniso}}=\sum_k\lambda_kz_k^2=0$, where $z_k$ are the unit
directions to the vertices. Let $\nu_1,\nu_2,\nu_3$ be the outward unit normals at the incircle contact points,
$\Omega=\nu_1\nu_2\nu_3$ and $r_{\mathrm{in}}$ the inradius. At the incentre, angle bisection gives the squaring identity
$z_k^2=\Omega\bar\nu_k$, and since $\lambda_k(I)=\ell_k/P$, Minkowski's closed-polygon identity $\sum\ell_k\nu_k=0$ gives
$S_{\mathrm{aniso}}(I)=0$ directly. Differentiating at $I$:

$$\partial_pS_{\mathrm{aniso}}(I)=0,\qquad\partial_{\bar p}S_{\mathrm{aniso}}(I)=-\frac{\Omega}{r_{\mathrm{in}}},\qquad
\det DS_I=-\frac1{r_{\mathrm{in}}^2},\qquad Z_3(I)=\sum_k\frac{\lambda_k}{\sqrt{R_k}}z_k^3=-\frac{\Omega}{2r_{\mathrm{in}}}.$$

The anisotropy field is purely anti-conformal at the incentre, and its linear part is fixed by the incircle
alone. As $\alpha\to0^+$ the physical oval has leading radius $r\,r_{\mathrm{in}}$ around the incentre. The limiting cusp test is a pure third harmonic. Its three simple zeros in projective angle persist at small positive exponents.

### Why the entire oval stays regular

Here $\alpha$ is the exponent of **distance**, twice the earlier exponent. Put $d=1+\alpha/2$, $w_i=a_i-p$, $R_i=|w_i|^2$ and $Z=\sum\lambda_i w_i/\bar w_i$. The equilibrium charges are $q_i=\kappa\lambda_iR_i^d$. Since the trace-one frame has eigenvalues $(1\pm|Z|)/2$,

$$
\frac{\det H}{(\alpha\kappa)^2}=(d-1)^2-d^2|Z|^2.
$$

What seemed special to the incentre is part of an orientation inequality on the whole open triangle. Interpolate $w_i/\bar w_i=Z+bw_i+c\bar w_i$. For twice-area $A$ and $J=\sum\lambda_iR_i$, Cramer's rule and the signed area of the three doubled directions give

$$
\frac{|b|^2}{|c|^2}=1-\frac{4A^2\lambda_1\lambda_2\lambda_3}{J^2}<1.
$$

Consequently $2Z\bar c$ dominates the remaining terms in $\partial_p|Z|^2=2Z\bar c+|Z|^2\bar b-c\bar Z^2$ wherever $0<|Z|<1$. The level $|Z|=(d-1)/d$ is regular. The modulus tends to one at the boundary. All its zeros are simple and orientation reversing. Compact sublevels flow into one another between any two positive levels below one, so two separate components near zero could never join in the connected triangle. There is **one smooth physical oval and no physical cusps**.

Why three cusps in the charge image? In doubled angles the Hessian null line winds $-1$ and the tangent winds $+2$. The fourth derivative of the power mean along the kernel chord is strictly negative. With the transverse variable eliminated, the contact derivative is $F_{yyyy}-3F_{xyy}^2/F_{xx}<0$ for the log quotient $F$ in the [proof](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/RIESZ_CLASSIFICATION.md). Each tangency therefore contributes $-1$, giving **three ordinary image cusps for every nondegenerate triangle and every positive exponent**. The deltoid describes a rescaled limit. The count holds at finite exponents.


For the higher-dimensional discussion we return to the power of squared distance used in §1.

## 3. Why the coincidence is planar: isotropy codimension $(D-2)(D+1)/2$ (exact)

The natural higher-dimensional question is whether every $D$-simplex has a point with $S(p_*)=I_D/D$. It does not.
Such a point exists iff, up to similarity, $a_i=u_iB_i/(1-u_i^2)$ for a positive unit $u$ and an orthonormal basis
$B$ of $u^\perp$; equivalently iff the squared edges obey the rank-one law

$$d_{ij}^2=\frac c2\left[(2t_i+1)(2t_j+1)-1\right],\qquad\sum_i\frac{t_i}{1+t_i}=1,\qquad t_i=\frac{u_i^2}{1-u_i^2}.$$

Counting parameters against the $\binom{D+1}{2}$ edge lengths gives codimension $(D-2)(D+1)/2$: zero for triangles,
so every triangle is isotropic and the point is its incentre; two for tetrahedra, so a generic tetrahedron has
no isotropic point at all; five in $\mathbb{R}^4$.

Even on the isotropic locus the isotropic centre is not the incentre. Among trirectangular tetrahedra
$(0,0,0),(1,0,0),(0,1,0),(0,0,h)$ the obstruction reduces to $1-h^2=0$. At $h=1$ the origin weights are

$$\lambda_0^{\mathrm{iso}}=\frac{\sqrt{13}-3}{2}\approx0.3028,\qquad\lambda_0^{\mathrm{inc}}=\frac{\sqrt3}{3+\sqrt3}=\frac{\sqrt3-1}2\approx0.3660,$$

and they differ because $\sqrt{13}-\sqrt3=2$ would force $\sqrt{39}=6$. In the plane the incentre is doing two jobs
at once; from $D=3$ onwards they come apart.

## 4. Further questions

| Target | Question | Decisive test |
|---|---|---|
| Port the verifier | Add the rational/symbolic checks of §§1–3 under `studies/` | Three isolated replays bit-identical |
| Isotropic centre versus incentre in $D=3$ | Classify the isotropic tetrahedra on which $p_{\mathrm{iso}}=I$ (the regular one does; is it the only one?) | A non-regular isotropic tetrahedron with $p_{\mathrm{iso}}=I$ |
| General $D$ | Describe $p_{\mathrm{iso}}$ on the rank-one locus as a simplex centre in its own right, and its distance from the incentre | A $D\ge3$ family where the rank-one law fails to characterise isotropy |
| Lean 4, pure `Init` | Heron's $\det S(I)=1/4$ as a polynomial identity in the sides; $z_k^2=\Omega\bar\nu_k$; $1-h^2=0$; the $\sqrt{39}\ne6$ separation | No `sorry`; axioms within `propext` and `Quot.sound` |

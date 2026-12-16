# Future-back unlocks: the incentre as an anti-conformal point

Source: B. Moran and D. Cordella, *Critical Points of Riesz Potentials of Positive Charges on a Simplex*,
[arXiv:2612.22234](https://arxiv.org/abs/2612.22234), [doi:10.5281/zenodo.25067638](https://doi.org/10.5281/zenodo.25067638).
Study thread: [Foundation-0/math0#134](https://github.com/Foundation-0/math0/issues/134). The potential-theoretic half
of the same study (power-mean curvature, multiple minima, flat tetrahedra) goes to
[Foundation-0/point-charges](https://github.com/Foundation-0/point-charges).

This file keeps the geometric half: what the incentre does inside a Riesz potential, why that is special to the
plane, and what replaces it in higher dimensions. It is a ledger rather than a certificate. The exact checks
were run with a standalone rational and symbolic verifier that is not yet in this repository. **Exact** means a
rational or symbolic identity; **sampled** means numerics; **open** means unsettled.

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
\det DS_I=-\frac1{r_{\mathrm{in}}^2},\qquad Z_3(I)=\sum_k\frac{\lambda_k}{R_k}z_k^3=-\frac{\Omega}{2r_{\mathrm{in}}}.$$

The anisotropy field is purely anti-conformal at the incentre, and its linear part is fixed by the incircle
alone. Two consequences:

- the caustic $|S_{\mathrm{aniso}}(p)|=r$ near $I$ is the incircle scaled by $r$, of radius $r\,r_{\mathrm{in}}$;
- as $\alpha\to0^+$ the cusp cubic tends to the pure third harmonic $-\frac1{3r_{\mathrm{in}}}\mathrm{Re}(e^{-3i\psi}\Omega)$, so
  **every non-degenerate triangle has a three-cusped deltoid caustic for all sufficiently small $\alpha>0$**, with
  ordinary cusps at $\psi_m=\arg\Omega/3+\pi/6+m\pi/3$.

The equilateral case holds for every $\alpha$ (exact, by a separate cubic-remainder argument). For other triangles
the all-$\alpha$ statement is open; 40/40 scans on eight extreme triangles, $\alpha\in[0.01,19]$, found three cusps
(sampled).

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

## 4. Next strikes

| Target | Question | Kill gate |
|---|---|---|
| Port the verifier | Add the rational/symbolic checks of §§1–3 under `studies/` | Three isolated replays bit-identical |
| Isotropic centre versus incentre in $D=3$ | Classify the isotropic tetrahedra on which $p_{\mathrm{iso}}=I$ (the regular one does; is it the only one?) | A non-regular isotropic tetrahedron with $p_{\mathrm{iso}}=I$ |
| General $D$ | Describe $p_{\mathrm{iso}}$ on the rank-one locus as a simplex centre in its own right, and its distance from the incentre | A $D\ge3$ family where the rank-one law fails to characterise isotropy |
| Scalene deltoid for all $\alpha$ | Promote §2 from small $\alpha$ to every $\alpha>0$ | A non-degenerate triangle with more than three cusps |
| Lean 4, pure `Init` | Heron's $\det S(I)=1/4$ as a polynomial identity in the sides; $z_k^2=\Omega\bar\nu_k$; $1-h^2=0$; the $\sqrt{39}\ne6$ separation | No `sorry`; axioms within `propext` and `Quot.sound` |

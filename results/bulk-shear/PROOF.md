# Bulk equality at the minimum count of periodic bars

**PROVEN (written arguments, internal AI review only).** The existence claim without restrictions is known. This note gives a particular construction with a movable interior pin, a stiffness comparison, an equal-area variant and obstructions. See [SOURCES.md](SOURCES.md) for earlier results and the scope of the literature check. The exact and numerical replays are labeled separately.

## 1. What is optimized

Take a full-rank period matrix $B$ with column periods, volume $V=|\det B|$, $N$ site representatives $p_i$ and $m$ undirected bar orbits. Count each orbit once, including loops between translates. A bar $e=(i,j,g)$ with integer gain $g$ has vector $r=p_j+Bg-p_i$, length $L>0$, unit direction $n=r/L$, uniform area $A>0$ and common Young modulus $E>0$. It carries tension and compression, has zero initial stress, and transmits only axial forces through ideal frictionless pins. The reference length and the rest length coincide. Write

$$
k_e=A_e/L_e,\qquad v_e=A_e L_e=k_e L_e^2,\qquad
W=\sum_e v_e,\qquad \rho=W/V.
$$

The actual axial spring constant is $E k_e$. The first-order volume budget neglects joints and overlaps. For any desired small $\rho_0>0$ multiply **all** tabulated areas or $k_e$ by $\rho_0 V/W$. The normalized results are unchanged. Raw weights specify ratios and need not be physically thin before this scaling.

For a symmetric small strain $D$ and arbitrary periodic translations $u_i$ the energy per volume after relaxation is

$$
\frac12 D:C:D=\frac{E}{2V}\min_u\sum_e k_e
\left(n_e\cdot(D r_e+u_j-u_i)\right)^2 .
$$

All five 3D shears means the whole trace-free symmetric subspace, including traceless diagonal strains. Unless indicated otherwise, eigenvalues below use the Frobenius norm, i.e. orthonormal Kelvin coordinates. A unit-norm shear has modulus $D:C:D/2$, half its stiffness Rayleigh quotient. With engineering shear coordinates $2D_{ij}$, the corresponding shear diagonal is already a modulus.

**KNOWN (Durand, with discrete proof here).** For $D=sI$ the trial $u=0$ gives $K_{\rm dil}=I:C:I/d^2\le E\rho/d^2$ in dimension $d$. The objective is a convex quadratic. Equality holds precisely when the trial is stationary at every orbit,

$$
\sum_{\text{incident ends}} A_e n_e^{\rm outward}=0 .
$$

The two ends of a loop count separately. This is a self-stress *pattern under dilation*. No bar is loaded in the reference configuration. Uniqueness of the minimizer is unnecessary. Under equality, $C:I=EM/V$ where $M=\sum_e k_e r_e r_e^T$ is the second moment, or fabric. Its trace is $W$. The pressure modulus for positive definite $C$ is $K_p=1/(I:C^{-1}:I)$. Cauchy–Schwarz gives $K_p\le K_{\rm dil}$ with equality exactly when $C:I$ is proportional to $I$. Thus **both** bulk definitions attain the bound in our examples, since $M=(W/d)I$. Second-moment isotropy does not imply isotropic elasticity.

**KNOWN (self-stress projection).** Use relative bar strains $Ru+Fe$, with $e$ the engineering strain vector. The two terms per row are $r\cdot(u_j-u_i)/L^2$ and $r^TD r/L^2$. Let $S$ have independent rows spanning $\ker R^T$, and $D_v=\operatorname{diag}(v_e)$. The quantity $S(Ru+Fe)=SFe$ fixes the compatible residual modulo $\operatorname{im}R$. Minimizing its squared $D_v$-norm by Lagrange multipliers gives

$$
\frac{C_{\rm eng}}{E\rho}=\frac1W
(SF)^T(SD_v^{-1}S^T)^{-1}(SF),\qquad
\operatorname{rank}C=\operatorname{rank}(SF)
=\operatorname{rank}[R\ F]-\operatorname{rank}R .
$$

Here stresses are conjugate to relative strains, so divide each component by $L_e$ to obtain an axial force. Equilibrium under dilation is $R^T v=0$. With no fixed-period zero modes except translations at $\Gamma$ (unit Bloch phases), $\operatorname{rank}R=dN-d$. Full stiffness requires at least $d(d+1)/2$ independent stress overlaps, hence

$$
m\ge dN-d+d(d+1)/2,\qquad m\ge 3N+3\quad(d=3).
$$

Bulk equality, isotropic fabric and positive trace-free stiffness together imply full stiffness. Without decoupling, testing those five strains alone can miss a mixed zero mode. Without the internal rigidity hypothesis the count changes. A nonzero Bloch wave requires its own analysis.

## 2. Why changing the original bridges' sizes cannot work

For the unbraced cross-polytope cell in the pinned proofs take $p_{i,\pm}=\pm t e_i$ in the period cube of side 2, $0<t<1$. All different-axis pairs join within the cell, with $d$ further axial bridges. The lengths are $\sqrt2 t$ and $2(1-t)$. Let $\alpha=A_2/A_1$, $c_*=\sqrt2(d-1)$ and $\lambda=\alpha t/[\sqrt2(1-t)]$. Then

$$
\rho=\frac{2d A_1}{2^d}[c_*t+\alpha(1-t)],\qquad
K=\frac{2^{2-d} E A_1}{\sqrt2 t}
\frac{(d-1)\lambda}{d(d-1+\lambda)} .
$$

Indeed, under $D=sI$ symmetry averaging permits uniform radial changes $y$ of the vertices from their reference positions, measured in the deformed motif. Intra edges extend by $\sqrt2 y$, bridges by $2(s-y)$. Minimizing the resulting energy gives $y=\lambda s/(d-1+\lambda)$. Substitution yields the exact relative gap

$$
1-\frac{d^2K}{E\rho}=
\frac{t(1-t)(\alpha-c_*)^2}
{[c_*t+\alpha(1-t)][c_*(1-t)+\alpha t]} .
$$

Only $\alpha=c_*$ gives equality. For $d=3,\ t=2-\sqrt2,\ \alpha=1$ the retained fraction is $2(3+2\sqrt2)/15\approx0.777123616633$. A unit-spring assumption agrees with equal area only when the lengths coincide. The specific uniaxial optimum at that geometry, $\alpha=2\sqrt6/3$, solves a different problem.

**A whole-class obstruction.** Choose the periodic correction $u_i=-D p_i$. Every internal bar then has zero extension. A shifted bar has extension $n_e\cdot D B g_e$. Hence the elastic rank cannot exceed the dimension spanned by $\operatorname{sym}(n_e\otimes Bg_e)$ over the crossing orbits, in *any* choice of representatives. Equivalently the self-stress overlaps can be evaluated on the crossing bars alone, since $SR=0$. With only three independent crossings the rank is at most three. For arbitrary interiors with only axial crossings parallel to coordinate periods, every off-diagonal strain is free. Neither positive reweighting nor redesign confined to the interior changes that conclusion.

For the actual 3D cell $N=6,m=15$. The pinned count is $\operatorname{rank}R=12$, six zero modes at $\Gamma$ including three rotations of the octahedron, and three self-stresses. Generic nonzero wave vectors have three rotational modes, with extra modes on phase-one planes. The two diagonal deviatoric directions are stiff. At unit spring constant $C_{44}=0$ but $(C_{11}-C_{12})/2=1/12$ in the original units. See [issue 101](https://github.com/Foundation-0/incentre-lattices/issues/101). The absence of all five shears would be an incorrect inference.

## 3. A local edge replacement with an exact energy law

Take a nondegenerate tetrahedron with old positions $b_0,\ldots,b_3$, all six edges present. Let $\lambda_i>0,\ \sum\lambda_i=1$ (barycentric weights, unrelated to the spring ratio above). Insert the interior pin $P=\sum\lambda_i b_i$. For a number $H>0$ set

$$
k_{Pi}=H\lambda_i,\qquad
k'_{ij}=k_{ij}-H\lambda_i\lambda_j,\qquad
h_{ij}=H\lambda_i\lambda_j L_{ij}^2 .
$$

Use $H=\min_{i<j} k_{ij}/(\lambda_i\lambda_j)$ with a **unique** minimizing pair. Drop that edge. All retained weights are positive. The graph move is classical 3D edge splitting. The following arguments use its specified placement and sizes.

**Equilibrium and material.** Under unit dilation the new force divided by $E$ at terminal $i$ is $H\lambda_i(P-b_i)$, exactly the sum removed there. The force at $P$ balances. Expanding the covariance identity gives

$$
\sum_i H\lambda_i(b_i-P)(b_i-P)^T
=\sum_{i<j} H\lambda_i\lambda_j(b_i-b_j)(b_i-b_j)^T .
$$

The fabric is preserved and taking the trace preserves $W$. Thus any earlier dilation equality and hydrostatic decoupling survive.

**Arbitrary endpoint displacements.** Write $d_{ij}=(b_i-b_j)\cdot(u_i-u_j)/L_{ij}^2$ for the axial strains, and $d_{Pi}$ analogously. By expansion and $\sum\lambda_i(b_i-P)=0$,

$$
\sum_i k_{Pi}L_{Pi}^2 d_{Pi}=\sum_{i<j} h_{ij}d_{ij}.
$$

As $u_P$ varies, the four arm strains move in a three-dimensional space because the arm directions span. The displayed constraint is therefore the only one. Minimization makes the four strains equal to $\bar d=\sum h_{ij}d_{ij}/\sum h_{ij}$, with unique $u_P$. In units of twice the local energy divided by $E$ the loss relative to the original tetrahedron is exactly

$$
\mathcal Q_{\rm old}-\min_{u_P}\mathcal Q_{\rm new}
=\sum_{i<j} h_{ij}|d_{ij}-\bar d|^2 .
$$

This also holds for complex amplitudes, using squared magnitudes. It is a weighted variance. Only dilation and rigid motion of this simplex avoid that loss, since its six edge strains determine its symmetric affine part. Thus additional moving pins can cost substantial shear stiffness at unchanged bulk.

**Zero modes.** If the new energy vanishes, the five retained strains vanish and the constraint forces the omitted one to vanish. Conversely, if all old strains vanish, each new arm can attain zero by a unique pin displacement. This proves an exact correspondence of infinitesimal zero modes by restriction and unique extension, including fields with a macroscopic strain. For a periodic orbit of replacements using distinct old edge orbits and independent inserted pins, the extension commutes with translations. The result holds for every real Bloch wave vector, also for arbitrary supercells. It applies to any nondegenerate tetrahedron and interior pin, even with other positive sizes, since the zero constraints themselves do not depend on the sizes. The equilibrium and energy statements do require the weights specified above.

If two or more edges are removed in a single tetrahedron, a single arm constraint cannot recover them all from arbitrary terminal displacements. In the single-site seed below, this produces an actual macroscopic mechanism. In a different network surrounding constraints could intervene.

## 4. The nine-bar cell

Start with a single FCC orbit. Let $b_0=0,\ b_1=(0,1,1),\ b_2=(1,0,1),\ b_3=(1,1,0)$ and $B=[b_1\ b_2\ b_3]$. The volume is 2. The six edges $ij$ of this tetrahedron, taken over translations, are exactly the six nearest-neighbor orbits of the octet. Start with $k_{ij}=1/4$, so $M=I$ and $W=3$.

**Seed rigidity.** For any nondegenerate period simplex with $b_0=0$, its six edge dyads form a basis of symmetric tensors. In $B^T D B$, the three $0i$ measurements determine the diagonals, then the three $ij$ measurements give all mixed entries. Thus the seed's relaxed tensor is positive definite. At a Bloch character let $z_i$ be the phase of $b_i$, $z_0=1$. The only site amplitude $u$ satisfies

$$
(z_j-z_i)(b_j-b_i)\cdot u=0
$$

on every seed edge of a zero mode. When the phases are not all equal, the edges across distinct phase classes form a connected complete multipartite graph. Their differences span by telescoping along paths. So $u=0$. At $\Gamma$ only translations occur. This is a continuum argument, backed by exact checks of the 14 nonconstant partitions of four labels.

**Explicit split.** Use $\lambda=(1,1,2,2)/6$, $H=9/4$. The second orbit is $P=(2/3,1/2,1/2)$. Each row below covers distinct undirected orbits. The terminals $b_i$ are all copies of the first site.

| Endpoints | Count | $L^2$ | $k=A/L$ |
|---|---:|---:|---:|
| 01 | 1 | 2 | $3/16$ |
| 02, 03, 12, 13 | 4 | 2 | $1/8$ |
| 23 | 0 | — | removed |
| $P0,P1$ | 2 | $17/18$ | $3/8$ |
| $P2,P3$ | 2 | $11/18$ | $3/4$ |

In period coordinates, the original simplex lies inside a unit cube with four vertices $0,e_1,e_2,e_3$. Its translates have disjoint interiors, the old edges run along cube edges or one diagonal orientation per face, and the four open arm segments lie inside their simplex. No unintended centerline crossing is needed. This statement gives no finite-radius clearance. The two orbit degrees are 14 and 4. The cell is not a doubled description of a Bravais lattice.

Section 3 gives $K_{\rm dil}=K_p=E\rho/9$ and no fixed-period internal or nontrivial Bloch zero modes. Here $N=2,\ m=9,\ \operatorname{rank}R=3$. All six self-stresses have independent macroscopic overlaps. Removing any single orbit drops the full relaxed rank to five, even after positive reweighting, since three surviving arms still span and the remaining eight rows of the square translation-fixed augmented matrix are independent. The minimum count is conditional on $N$ and the hypotheses of §1.

**Exact relaxed tensor.** Using engineering order $(xx,yy,zz,2yz,2xz,2xy)$ gives

$$
\frac{C_{\rm eng}}{E\rho}=\frac1{312}
\begin{pmatrix}
42&31&31&-6&0&0\\
31&43&30&3&0&0\\
31&30&43&3&0&0\\
-6&3&3&12&0&0\\
0&0&0&0&13&0\\
0&0&0&0&0&13
\end{pmatrix}.
$$

For example, the minimizing relative correction under $\gamma_{yz}=1$ is $(-7/13,0,0)$ in this linear map. Under dilation it vanishes. To reproduce the matrix analytically, let $T$ have rows $[x^2,y^2,z^2,yz,xz,xy]/2$ for each seed difference $(x,y,z)=b_j-b_i$ ordered 01,02,03,12,13,23. Let $a=(1/4,1/2,1/2,1/2,1/2,1)^T$ be the fractions of each seed weight removed. Section 3 gives

$$
J=I-\operatorname{diag}(a)+aa^T/\sum_i a_i,\qquad
C_{\rm eng}/(E\rho)=T^T J T/6.
$$

The eigenvalues of $J$ are $1,\ 1/2$ (three times), and $(23\pm\sqrt{217})/52$. Consequently, for **any** field on the old sites, including every Bloch phase, the energy after condensing the new pins lies between $(23-\sqrt{217})/52\approx0.15902$ and 1 times the seed energy. This is an energy comparison at fixed old displacements, not a frequency gap.

Multiply the engineering matrix on both sides by $\operatorname{diag}(1,1,1,\sqrt2,\sqrt2,\sqrt2)$ for Kelvin coordinates. The hydrostatic eigenvalue is $1/3$. Restricting to the five trace-free directions gives

$$
\left\{\frac{35-\sqrt{601}}{624},\ \frac1{24},\ \frac1{12},\
\frac1{12},\ \frac{35+\sqrt{601}}{624}\right\}.
$$

The smallest stiffness is about $0.0168024 E\rho$, or $G_{\min}\approx0.0084012 E\rho$. The octet seed has $G_{\min}/(E\rho)=1/24$. The split retains bulk but has smaller shear stiffness. Strict positivity is the objective here. Independent checks use displacement elimination in [primal.py](primal.py) and force balance with rational linear algebra in [dual.py](dual.py).

### Extension to every finite number of sites

After each split, keep a complete subsimplex comprising the new pin and three old vertices excluding one endpoint of the deleted edge. It has positive volume. In this simplex choose a least-$k$ edge. Assign weights $2/6$ to its endpoints and $1/6$ to the other two vertices. Its product is uniquely largest, so the ratio selecting the deleted edge is uniquely smallest, even under ties in $k$. Repeat on all translates. The new arms lie in nested simplex interiors and each split still acts on six distinct bar orbits. No bar crosses an unrelated arm, since the subdivision separates the children and the old complete edges are on the boundary. All coordinates and $k$ values stay rational. Each step adds one orbit of pins and three net bar orbits, keeps $M=I,\ W=3$ and preserves all zero-mode statements. Thus the $3N+3$ count is attained for every finite $N\ge1$. With a prescribed period cell this counts site representatives, not atoms of any specific material. [primal.py](primal.py) implements this recurrence. No uniform lower stiffness or minimum feature size as $N\to\infty$ is claimed.

## 5. A sharp trade-off for one split of the regular FCC simplex

Fix this FCC lattice, the five retained pairs and the four arms, with the omitted pair 23. Vary the pin, allow arbitrary positive sizes at the same budget, require bulk equality and no coupling to deviatoric strain. Cap the ratio of largest to smallest **arm spring constant** by $R>1$. This is neither an area ratio nor a cap on the retained bars.

The split parameterization is exhaustive here. Balance at $P$ forces $\lambda_i=k_{Pi}/H$ with $H=\sum k_{Pi}$ and $P=\sum\lambda_i b_i$. Replace the arm fabric by the equivalent six dyads using §3. As those dyads form a basis and the uniform seed is isotropic in second moment, each effective edge coefficient must be the same $k_0=W/12$. Thus $H\lambda_2\lambda_3=k_0$ and

$$
a_{ij}=\frac{\lambda_i\lambda_j}{\lambda_2\lambda_3},\qquad
k'_{ij}=k_0(1-a_{ij}) .
$$

Put $x=1/R$. Every admissible design has $a_{23}=1,\ a_{01}\ge x^2$ and all four mixed fractions $\ge x$. The choice

$$
\lambda=(x,x,1,1)/(2+2x)
$$

attains all lower bounds at once. For any six seed strains $d_e$, the lost fraction in the normalized quadratic form is $\frac16\min_c\sum_e a_e|d_e-c|^2$. Increasing any weight cannot decrease this minimum. Therefore this design **maximizes the whole relaxed tensor in positive-semidefinite order**, in particular its weakest shear. At $R=2$ it is the rational cell above. Simultaneous equality as a tensor requires those exact fractions, since the seed strain map is onto and each extra positive weight strictly increases the loss for some $d$. This need not imply uniqueness for any single scalar criterion.

At $R=1$ all six fractions would be one, so there is no design with these five retained positive weights. As $R$ increases the optimum strictly improves on each non-dilational strain, because all five nonmissing fractions decrease and equality of the weighted-variance minima would require those five strains and the sixth to coincide. It approaches the octet limit as $R\to\infty$ with the pin approaching an edge and two arms weakening. The limiting degenerate network is excluded. This result does not address unrestricted topologies.

## 6. A geometry-only variant with every area equal

A common area is possible if the period simplex changes. The following exact existence argument uses no section grading. In Cartesian coordinates set

$$
a=(1-d)/2,\quad b=(1+d)/2,\quad
b_{0,1}=(-t/2,\pm a,0),\quad b_{2,3}=(t/2,0,\pm b),\quad P=(-td/2,0,0).
$$

Here $0<d<1$ denotes a shape parameter in three dimensions, and the period columns are $b_i-b_0$ for $i=1,2,3$, giving $V=4tab$. Use the same nine-bar connectivity. Write $\ell=\sqrt{1+t^2}$ and $L=\sqrt{t^2+(1+d^2)/2}$. The two pairs of arms have lengths $a\ell,b\ell$, with cancelling unit directions at the pin. The pin lies in the open segment between the midpoints of the two opposite simplex edges and hence is interior. Axis symmetries give a diagonal fabric. With unit common area its entries are

$$
M_x=4t^2/L+2t^2/\ell,\quad
M_y=2a+4a^2/L+2a/\ell,\quad
M_z=4b^2/L+2b/\ell .
$$

For each $t\in[1/2,1]$, the function $F=M_z-M_y=d(1+4/L+2/\ell)-1$ strictly increases from $-1$ to a positive value as $d$ runs from 0 to 1, since $d/L$ strictly increases. The unique root $d(t)$ is continuous. Along it

$$
G=M_x-M_z=4(t^2-b^2)/L+2(t^2-b)/\ell
$$

is negative at $t=1/2$ and positive at $t=1$. The intermediate value theorem supplies an exact solution. The equilibrium condition and fabric now give both bulk equalities. The six independent seed measurements and the local zero-mode identity in §§3–4 apply to this nondegenerate affine image of a tetrahedron. They prove strict shear positivity and all-phase rigidity without a numerical tolerance. This solution changes cell volume and shape. If the volume is prescribed, use a uniform spatial scale and then set the common area to $\rho_0 V/\sum L_e$.

[The interval and numerical check](equal_area.py) encloses one root within $t=0.63100954185687927\pm10^{-17}$ and $d=0.14519014452805001\pm10^{-17}$ using rational square-root bounds. It finds the smallest normalized deviatoric Kelvin eigenvalue near 0.00408154 by numerical least squares at the midpoint. The quoted decimals alone are not a certificate of equality.

## 7. An isotropic, nonaffine two-site comparison

The **known BCCxyz support** has $B=I$, a corner site $A=0$, a center $P=(1,1,1)/2$, three unit-period bars at $A$ only, and eight arms $s/2$ from $P$ to the corners, $s\in\{\pm1\}^3$. Write $\tau=s_1s_2s_3$. Choose $k_{\rm axis}=a$ and $k_s=h(1+\delta\tau)$ with $a,h>0,\ |\delta|<1$. This exhausts all weights on this support with dilation equilibrium and isotropic fabric. In the eight sign functions, equilibrium sets the three first moments to zero and fabric sets the three pair moments to zero. The remaining basis functions are $1,\tau$. The axes must be equally weighted. Even if deletions are allowed via zero weights, dropping an arm drops four by the same reasoning, or all axes vanish if one does. Either case leaves fewer than nine bars. Thus there is no proper sub-support satisfying all the stated rank and fabric requirements.

Let $y=(D_{23},D_{13},D_{12})$ and set the corner correction to zero. The raw arm extension times length is $\operatorname{tr}D/4+s^T(\tau y-u_P)/2$. Summing squares with weights $k_s/L_s^2$ leaves a term proportional to $\|u_P-\delta y\|^2$ with positive coefficient. Thus $u_P=\delta y$. The normalized tensor has no cross terms between diagonal and off-diagonal strains. With $p=3a/(3a+6h)$ the two conventional cubic shear moduli are

$$
\frac{C_{11}-C_{12}}{2E\rho}=\frac p6,\qquad
\frac{C_{44}}{E\rho}=\frac{(1-p)(1-\delta^2)}9,\qquad
\frac K{E\rho}=\frac19.
$$

At fixed imbalance, maximize the smaller shear by equating them. This gives $p=2(1-\delta^2)/(5-2\delta^2)$. At $a=h=1,\delta=1/2$ the arm areas have ratio 3, the axes take one third of the budget and both moduli are $E\rho/18$. This strictly positive isotropic shear survives a 25% reduction of the affine off-diagonal shear response by internal relaxation. The balanced case $\delta=0$ at its own optimum gives the familiar $E\rho/15$.

For a direct all-wave proof use unit-cell phases $z_i$, and amplitudes $u,v$ at corner and center. The axes force $u_j=0$ for active phases $z_j\ne1$. The arms give $s\cdot v=(\prod_i z_i^{(1+s_i)/2})s\cdot u$. Flip only an inactive sign $s_i$ and subtract. This forces $v_i=(\prod_j z_j^{(1+s_j)/2})u_i$ for every active sign pattern. At any nonconstant wave the product takes at least two values, hence $u_i=0$ too. All arms now force $v=0$. At $\Gamma$ they give $v=u$. A separate [sharp acoustic comparison](ACOUSTIC.md) uses a specified norm on wave vector and **unit lumped masses**. Its optimizer solves a different problem from maximizing static shear.

## 8. A self-stress obstruction and a sharp shear penalty

At a three-dimensionally spanning, degree-four vertex the space of local equilibrium forces is one-dimensional. At bulk equality the four positive areas give such a vector. Thus on every incident edge any self-stress, expressed as axial force divided by area, has one common value. Merge bar orbits transitively through these vertices and leave all other edges as singleton classes. In a connected network made entirely of such vertices the stress space has dimension one. With isotropic fabric it carries only bulk. This remains true with arbitrary positive area grading. A count of degrees alone would miss the role of stress patterns.

More generally let $C$ now index the classes, write $w_C=\sum_{e\in C}v_e$ and $Q_C=\sum_{e\in C}v_e n_e n_e^T/w_C$. Each work-conjugate stress in §1 has entries $v_e q_C$ with $q_C$ common inside the class. At all remaining vertices impose force balance on these class scalars. The resulting nullspace gives the exact stress space since the degree-four constraints are already satisfied. The macroscopic stress image is the span obtained from $\sum_C w_C q_C Q_C$ on that nullspace. With decoupled bulk this image must have dimension six for full shear.

Dropping the remaining equilibrium constraints in the dual maximization of the squared projection gives

$$
\frac{V}{E}\,D:C_{\rm rel}:D
=\max_{q\ne0,\ {\rm balanced}}
\frac{|\sum_C w_C q_C (Q_C:D)|^2}{\sum_C w_C q_C^2}
\le \sum_C w_C |Q_C:D|^2 .
$$

Sum over five orthonormal deviatoric strains and use $\operatorname{tr}Q_C=1$. The normalized weakest shear modulus obeys

$$
\frac{G_{\min}}{E\rho}\le
\frac1{10W}\sum_C w_C(\|Q_C\|_F^2-1/3)
=\frac1{15}
-\frac1{10W}\sum_C\frac2{w_C}
\sum_{\substack{e<f\\ e,f\in C}}v_ev_f[1-(n_e\cdot n_f)^2].
$$

A full-rank tetrahedral vertex therefore costs strictly positive weakest-shear capacity relative to $1/15$. This is a comparison to a trace bound, not the exact loss of a particular predecessor network. If a fraction $f$ of volume is in classes with $Q_C=I/3$, those classes cannot contribute any shear, giving $G_{\min}/(E\rho)\le(1-f)/15$.

**Sharpness example.** Use the same FCC periods, with even-sum integer sites $A$, odd-sum integer sites $O$, and two center orbits $P_\pm=\pm(1,1,1)/2$. Use six undirected nearest FCC edges at $A$ of volume $v=4$ each, six unit-axis $A$–$O$ edges with $v=1$ each, and four arms per center to the even corners of its cube with $v=t>0$ each. There are 4 sites, 20 bars, $V=2$, $W=30+8t$ and $f=8t/W$. These are ordinary simple-cubic edges and one even-to-even diagonal per face, with tetrahedral arms in cube interiors.

The FCC and axial forces cancel by opposite pairs. Each arm group is a regular tetrahedron, so each center balances and its four translated ends at $A$ also balance. Each group has isotropic fabric. The arms can release every trace-free strain by their center corrections, since their only residual measurement is their common weighted average, proportional to trace. The other bars are already stationary under affine strain. In the units $V/E$, their quadratic form is

$$
\sum_{\rm backbone} v_e(n_e^T D n_e)^2=4\|D\|_F^2+2(\operatorname{tr}D)^2.
$$

Hence $K/(E\rho)=1/9$ and $G/(E\rho)=2/(30+8t)=(1-f)/15$. This attains the bound for every $0<f<1$. The rational example in the checkers uses $t=5/4$ and gives $G/(E\rho)=1/20$. At nontrivial phases the retained FCC seed forces the $A$ amplitude to vanish, then spanning neighbors fix $O$ and both centers. At $\Gamma$ subtract the common translation and repeat. Thus the shear penalty is attained without hidden zero modes.

## 9. Scope of stability

For these examples every real nonzero wave modulo the reciprocal lattice has positive stiffness and $\Gamma$ has translations only. Finite supercells with periodic boundary conditions decompose into such characters. For a homogeneous imposed strain only the constant sector is forced, so relaxing on a larger periodic cell cannot reduce the computed moduli. Equivalently, averaging translated correctors cannot increase a convex periodic energy. Infinite acoustic branches can still tend to zero at long wavelength. The arguments do not establish a uniform gap at $q=0$, global rigidity, resistance to buckling, robustness to fabrication errors, stability of a finite specimen with a free surface, or any joint or material performance in a laboratory.

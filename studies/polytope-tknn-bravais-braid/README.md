# Polytope–TKNN–Bravais Braid (`[]` Axioms in Pure-`Init` Lean `4.36.0`)

Discrete lattice geometry and topological band quantization share a single arithmetic spine: whenever a continuous invariant—polytope volume, transverse Hall conductance, or sphere-packing density—is constrained by an integer lattice, naive low-dimensional intuition breaks along exact algebraic obstructions while higher-order reciprocity and duality laws remain rigid.

This study (`PolytopeTknnBravaisBraid.lean`) proves **184 public theorems** in Pure-`Init` Lean `4.36.0` with **literal `[]` kernel axioms** (`does not depend on any axioms` across every declaration—zero Mathlib, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `native_decide`, zero warnings under `-DwarningAsError=true`) and passes `leanchecker --fresh` replay (`RC=0`), accompanied by a zero-float exact rational certificate generator and a 24-mutant independent R5 verification suite.

## Three Braided Lattice Laws and Obstructions

### 1. Pick–Ehrhart Count Identities and the Reeve Tetrahedron Obstruction
In two dimensions, the Lean module defines the algebraic Pick functional `pickDoubleArea I B := 2 I + B - 2` directly from supplied counts $(I, B)$ rather than formalizing an independent geometric polygon area-to-count proof of Pick's theorem. Within that algebraic scope, it proves the primitive-triangle (`(0, 3) ↦ 1`) and unit-square (`(0, 4) ↦ 2`) evaluations, the axis-aligned rectangle count substitution $(I, B) = ((w - 1)(h - 1), 2(w + h)) \mapsto 2 w h$, shared-edge count-update additivity $(I_1 + I_2 + e_{\mathrm{int}}, B_1 + B_2 - 2 e_{\mathrm{int}} - 2)$, and the matching 2D polynomial evaluation identities at $t = \pm 1$. In three dimensions, the formal reciprocity identity $L^\circ(t) = -L(-t)$ forces the even part $6(L(t) - L^\circ(t)) = 12(c_2 t^2 + 1)$ to eliminate both volume $V$ and the linear coefficient $c_1$, matching why Reeve's tetrahedra $T_r = \operatorname{conv}\{(0,0,0), (1,0,0), (0,1,0), (1,1,r)\}$ maintain identical unit-dilation point counts $(I, B) = (0, 4)$ for every integer $r \ge 1$ while their volume grows as $\operatorname{Vol}(T_r) = r / 6$ (with direct integer lattice-point enumeration over $t T_r$ checked for $r \in \{1, 2, 6, 12, 13, 19\}$ and $t \in \{1, 2, 3\}$ in the exact Python verifier). Although the Reeve $h^*$-vector $h^*(T_r) = (1, 0, r - 1, 0)$ stays nonnegative for all $r \ge 1$, expanding $6 L_{\mathrm{Reeve}}(r, t) = (t + 3)(t + 2)(t + 1) + (r - 1)(t + 1)t(t - 1)$ exposes a sharp threshold: the linear Ehrhart coefficient $c_1(r) = (12 - r) / 6$ vanishes at $r = 12$ and turns strictly negative if and only if $r \ge 13$.

### 2. TKNN / Hofstadter Diophantine Relations and the Hall Tensor-Inversion Paradox
In a two-dimensional isotropic Hall medium $\sigma = \begin{pmatrix} \sigma_{xx} & \sigma_{xy} \\ -\sigma_{xy} & \sigma_{xx} \end{pmatrix}$, inverting the full $2 \times 2$ tensor yields $\rho = (\sigma_{xx}^2 + \sigma_{xy}^2)^{-1}\begin{pmatrix} \sigma_{xx} & -\sigma_{xy} \\ \sigma_{xy} & \sigma_{xx} \end{pmatrix}$, so an incompressible quantized Hall plateau ($\sigma_{xx} = 0, \sigma_{xy} \ne 0$) exhibits simultaneous vanishing of longitudinal conductivity and longitudinal resistivity ($\sigma_{xx} = 0 \land \rho_{xx} = 0$) with $\det \sigma = \sigma_{xy}^2 > 0$—a regime algebraically impossible in one-dimensional scalar Ohmic inversion $\rho_1 \sigma_1 = 1$. At magnetic flux $p / q$ with Bézout coprimality $u p + v q = 1$, the Wannier–Středa–TKNN Diophantine relation $r = s_r q + t_r p$ admits at most one Hall integer inside the open half-period $2 |t_r| < q$, obeys particle-hole antisymmetry $(s_{q-r}, t_{q-r}) = (1 - s_r, -t_r)$, and telescopes isolated subband differences $C_k = t_k - t_{k-1}$ to zero total sum $\sum_{k=1}^q C_k = 0$ when $t_0 = t_q = 0$. When $q = 2 m$ ($m > 0$) is even and $u p + v(2 m) = 1$, half-filling $r = m$ hits an arithmetic parity obstruction in the Diophantine equation: no integer solution exists inside the open window $-m < t < m$, and every boundary solution $(s, +m)$ pairs with an opposite-sign partner $(1 - s, -m)$ satisfying $-m \ne m$. No Hamiltonian or spectral-gap quantity is formalized here; the Lean theorem establishes only this open-window exclusion and boundary-solution pairing.

### 3. Bravais Reciprocal Duality, Unimodular Invariance, and Cubic Sphere-Packing Dominance
From $3 \times 3$ Cauchy–Binet determinant multiplicativity $\det(A B) = \det(A)\det(B)$ and transpose anti-homomorphism $(A B)^\top = B^\top A^\top$, every unimodular basis transformation $U \in \operatorname{GL}_3(\mathbb{Z})$ ($\det U = \pm 1$) preserves Gram volume $\det(U^\top G U) = \det(G)$, matrix symmetry, and quadratic-form values $w^\top (U^\top G U) w = (U w)^\top G (U w)$. For any nonsingular integer direct basis $A$, the cross-product reciprocal basis $B = (\det A)^{-1}[a_1 \times a_2;\, a_2 \times a_0;\, a_0 \times a_1]$ satisfies exact rational dual pairing $A B^\top = I_3$, and an explicit $V \in \operatorname{SL}_3(\mathbb{Z})$ ($\det V = +1$) maps the body-centered cubic Gram form $G_{\mathrm{BCC}}$ onto the scaled reciprocal Gram form of the face-centered cubic lattice $A_{\mathrm{FCC}}$. Global nonnegativity decompositions over $\mathbb{Z}^3 \setminus \{0\}$ certify minimal nonzero squared norms $d_{\min}^2(\mathrm{SC}) = 1$, $d_{\min}^2(\mathrm{BCC}) = 3$ ($\det G_{\mathrm{BCC}} = 16$), and $d_{\min}^2(\mathrm{FCC}) = 2$ ($\det G_{\mathrm{FCC}} = 4$), establishing strict normalized squared packing dominance:

$$\left(\frac{\eta_{\mathrm{SC}}}{\pi}\right)^2 = \frac{1}{36} < \left(\frac{\eta_{\mathrm{BCC}}}{\pi}\right)^2 = \frac{3}{64} < \left(\frac{\eta_{\mathrm{FCC}}}{\pi}\right)^2 = \frac{1}{18}, \qquad \left(\frac{\eta_{\mathrm{FCC}}}{\eta_{\mathrm{SC}}}\right)^2 = 2, \qquad \left(\frac{\eta_{\mathrm{FCC}}}{\eta_{\mathrm{BCC}}}\right)^2 = \frac{32}{27}.$$

## Reproduction

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean > live_axioms.txt
diff -u axioms_manifest.txt live_axioms.txt
LEAN_NUM_THREADS=1 lake env leanchecker --fresh PolytopeTknnBravaisBraid
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms

python3 -I -B verify_polytope_tknn_bravais_braid.py --check
python3 -I -B test_polytope_tknn_bravais_r5.py
python3 -I -O -B test_polytope_tknn_bravais_r5.py
python3 -I -B -W error test_polytope_tknn_bravais_r5.py
```

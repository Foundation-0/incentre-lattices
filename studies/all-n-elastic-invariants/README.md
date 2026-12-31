# All-Dimension Multi-Stiffness Elasticity, Geometric Invariance, and Shear Dichotomy of the Contact Framework

Before internal joints settle, the $n$-dimensional bridged cross-polytope framework obeys Cauchy's central-force relation $C_{12}^{\mathrm{aff}} = C_{44}^{\mathrm{aff}} = 2^{1-n} k_{\mathrm{intra}} t^2$, and every elastic modulus depends explicitly on where the joint $p(i, s) = s \, t \, e_i$ sits along its axis ($0 < t < 1$). Once the joints relax under homogeneous strain, $t$ cancels out of the energy completely — even when intra-polytope bars ($k_{\mathrm{intra}} = k_1$) and inter-cell bridge bars ($k_{\mathrm{cross}} = k_2$) carry unequal stiffnesses — while transverse internal shifts (such as $u(p) = -\varepsilon_{\mathrm{shear}} p$ for pure symmetric shear; an infinitesimal rigid rotation $\Omega$ leaves intra-bar stretches unchanged to first order because $d^\top \Omega d = 0$) annihilate coordinate-plane shear ($C_{44}^{\mathrm{rel}} = 0$). Relaxation lowers the macroscopic elastic energy ($C^{\mathrm{rel}} \preceq C^{\mathrm{aff}}$, though an individual cross coefficient can rise—for example, at $n = 3$, $k_1 = k_2 = 1$, and $t = 1/4$, $C_{12}^{\mathrm{aff}} = 1/64$ whereas $C_{12}^{\mathrm{rel}} = 1/18$), breaking Cauchy's equality ($C_{12}^{\mathrm{rel}} > 0 = C_{44}^{\mathrm{rel}}$) without prestress because no joint is a centre of inversion.

That same Schur-complement relaxation resolves the dimensional shear boundary across every $n \ge 2$ and every stiffness ratio $\rho = k_2 / k_1 > 0$:

$$C_{12}^{\mathrm{rel}} = \frac{2^{2-n} k_1 k_2^2}{\big((n - 2) k_1 + 2 k_2\big)\big((n - 1) k_1 + k_2\big)}, \qquad \frac{C_{11}^{\mathrm{rel}}}{C_{12}^{\mathrm{rel}}} = (n - 1)\left(1 + \frac{(n - 2) k_1}{k_2}\right),$$

$$C' = \frac{C_{11}^{\mathrm{rel}} - C_{12}^{\mathrm{rel}}}{2} = \frac{2^{1-n} (n - 2) k_1 k_2}{(n - 2) k_1 + 2 k_2}, \qquad \nu_{100} = \frac{k_2}{(2n - 3) k_2 + (n - 1)(n - 2) k_1}.$$

At equal spring constants ($k_1 = k_2$), the anisotropy ratio collapses to $(n - 1)^2$ and the uniaxial Poisson ratio to $1 / (n^2 - n - 1)$. Yet "every shear modulus vanishes" holds if and only if $n = 2$, where $C' = C_{44}^{\mathrm{rel}} = 0$ reduces the framework to a rank-1 hydrostatic response regardless of $k_1 / k_2$. For every $n \ge 3$ and $k_1, k_2 > 0$, the tetragonal shear modulus $C'$ is strictly positive ($1/12$ at $n = 3, k_1 = k_2 = 1$), and in the rigid-polytope limit $k_1 / k_2 \to \infty$ the odd-cycle rigidity of $K_n$ drives $\nu_{100} \to 0$ whereas the bipartite flex of $K_2$ pins $\nu_{100} \equiv 1$.

## Formal Proof in Pure-`Init` Lean `4.36.0` (`IncentreElasticAllN.lean`)

Every theorem in [`IncentreElasticAllN.lean`](IncentreElasticAllN.lean) (`71/71` public theorems — `12` domain elasticity theorems and `59` constructive integer ring/order lemmas — plus `13` private helpers, `84/84` user theorems total) compiles against Lean `4.36.0`'s core `Init` prelude alone (`packages: []`, zero Mathlib) with **literal `[]` kernel axioms** — no `propext`, `Classical.choice`, `Quot.sound`, `sorry`, or `native_decide` — and passes cold kernel replay under `leanchecker --fresh`:

| Theorem | Exact Statement Proved for Symbolic `n : Nat` | Kernel Axioms |
|---|---|---|
| `four_bar_character_orthogonality` | Exact 4-bar $\{\pm 1\}^2$ character sum $\sum_{s_1, s_2} \delta(s_1, s_2)^2 = 4(u_{\mathrm{base}}^2 + \alpha^2 + \beta^2 + u_{\mathrm{shear}}^2)$ | `[]` |
| `affine_cauchy_equality` | Unrelaxed affine cross-axial and shear moduli satisfy $C_{12}^{\mathrm{aff}} = C_{44}^{\mathrm{aff}}$ for all $(k_1, t)$ | `[]` |
| `relaxation_eliminates_geometric_t` | Internal breathing $\tilde{y}_m = d x_m + t e_m$ and transverse internal shift $\sigma = -2 t \varepsilon_{ij}$ eliminate $t$ from both bar families and zero out $C_{44}^{\mathrm{rel}}$ | `[]` |
| `pair_sum_squares_all_n` | $\sum_{0 \le i < j < n} (y_i + y_j)^2 = (n - 2)\sum_{i=0}^{n-1} y_i^2 + (\sum_{i=0}^{n-1} y_i)^2$ for all `n : Nat` | `[]` |
| `master_all_n_schur_sos_identity` | $(\alpha\beta)^2 E_{\mathrm{axial}}(n, k_1, k_2, e, y) = (\alpha\beta) E_{\mathrm{minScaled}}(n, k_1, k_2, e) + \alpha \sum_{i=0}^{n-1} \delta_i^2 + k_1 (\sum_{i=0}^{n-1} \delta_i)^2$ | `[]` |
| `master_all_n_schur_minimum_bound` | Global lower bound $(\alpha\beta) E_{\mathrm{minScaled}} \le (\alpha\beta)^2 E_{\mathrm{axial}}$ for all $n \ge 2, k_1 \ge 0, k_2 \ge 0$ | `[]` |
| `master_all_n_schur_minimiser_attains` | Exact zero-residual attainment when $(\alpha\beta) y_i = 2 k_2 \beta e_i - k_1 k_2 \sum_j e_j$ | `[]` |
| `anisotropy_ratio_two_stiffness_law` | $k_2 C_{11}^{\mathrm{num}}(n, k_1, k_2) = (n - 1)(k_2 + (n - 2)k_1) C_{12}^{\mathrm{num}}(k_1, k_2)$ | `[]` |
| `equal_spring_incentre_invariants` | At $k_1 = k_2 = k$, $C_{11}^{\mathrm{num}} = (n - 1)^2 C_{12}^{\mathrm{num}}$ and $C_{11}^{\mathrm{num}} + (n - 2)C_{12}^{\mathrm{num}} = (n^2 - n - 1) C_{12}^{\mathrm{num}}$ | `[]` |
| `shear_modulus_dimensional_dichotomy` | $2 C'_{\mathrm{num}} = C_{11}^{\mathrm{num}} - C_{12}^{\mathrm{num}}$, $C'_{\mathrm{num}}(2, k_1, k_2) = 0$, and $C'_{\mathrm{num}}(n, k_1, k_2) > 0, C_{12}^{\mathrm{num}} > 0$ for all $n \ge 3, k_1, k_2 > 0$ | `[]` |
| `kn_unsigned_incidence_kernel_zero_ge3` | Constructive triangle elimination on $K_n$ ($n \ge 3$): $x_i + x_j = 0 \implies x_i = 0$ | `[]` |
| `k2_unsigned_incidence_bipartite_flex` | Explicit $n = 2$ bipartite counterexample $x = (+1, -1)$ with $x_0 + x_1 = 0$ and $x_0 > 0$ | `[]` |

## Structural Generator: Signless-Laplacian Bipartiteness

Why does $t$ drop out while $C'$ vanishes exclusively at $n = 2$? Transverse internal shifts (such as $u(p) = -\varepsilon_{\mathrm{shear}} p$ for pure symmetric shear, giving the pair shift $\sigma_{ij} = -2 t \varepsilon_{ij}$) cancel affine coordinate-plane shear identically ($C_{44}^{\mathrm{rel}} = 0$), and the shift $y_i = x_i + t e_i$ absorbs $t$ linearly into the internal breathing coordinates, leaving a Schur-complement Hessian governed by the unsigned edge–vertex incidence matrix $M_n \in \{0, 1\}^{\binom{n}{2} \times n}$ of $K_n$ (**edges as rows, vertices as columns**), so $M_n^\top M_n = (n - 2)I_n + \mathbf{1}_n \mathbf{1}_n^\top$ acts on the vertex displacement vector $y \in \mathbb{R}^n$ and $\ker(M_n)$ is the space of vertex vectors satisfying $y_i + y_j = 0$ on every edge. Because $K_n$ is bipartite if and only if $n = 2$, $\ker(M_2)$ carries the alternating shear mode $(+1, -1)$ at zero energy ($C' = 0$), whereas odd cycles $K_3 \subseteq K_n$ ($n \ge 3$) collapse $\ker(M_n) = \{0\}$ and lock trace-free axial shear into the series stiffness $((n - 2)k_1) \parallel (2 k_2) > 0$.

**General-graph extension (separate from the formal $K_n$ theorem above):** Replacing $K_n$ by an $r$-regular intra-cell graph $G$ with **positive regularity ($r > 0$)** replaces $M_n^\top M_n$ by the signless Laplacian $Q(G) = r I_n + A(G)$. For $r > 0$, every bipartite connected component is balanced (equal vertex counts on its two colour classes), so its sign-alternating vector lies in $\ker Q(G)$ and is automatically trace-free ($\sum_i v_i = 0$), yielding a **zero trace-free axial shear mode** whenever $G$ has a bipartite component (unlike $K_n$, a general $r$-regular graph need not have cubic symmetry or a single scalar tetragonal shear modulus $C'$). Only the complete-graph $K_n$ theorems are formalized in `IncentreElasticAllN.lean`.

## Zero-Shared-Code Direct Cartesian Verification in $\mathbb{Q}(\sqrt{2})$

[`test_all_n_elastic_independent.py`](test_all_n_elastic_independent.py) imports nothing from [`verify_all_n_elastic.py`](verify_all_n_elastic.py). Instead of using the block decomposition, it places all $2n$ joints at $p(i, s) = s \, t \, e_i$ over the exact field $\mathbb{Q}(\sqrt{2})$ (covering the Wythoff incentre $t = 2 - \sqrt{2}$, Borcea–Streinu's $t = \sqrt{2} - 1$, and rational coordinates $1/4, 3/7$ across unequal stiffness pairs), builds the full $2n^2 \times 2n^2$ internal stiffness matrix $H_{uu}$ and strain-coupling blocks directly from endpoint differences, performs exact row-reduced Schur-complement elimination, and checks all entries, zero-mode counts, self-stress counts, and negative controls without floating-point arithmetic.

## Prior Art and Scope

- **Periodic framework topology:** C. S. Borcea and I. Streinu, *Math. Mech. Solids* 26(2), 199–216 (2021), Section 7 ($t = \sqrt{2} - 1$, no spring constants); A. L. Goodwin, *Phys. Rev. B* 74, 134302 (2006) (3D bridged octahedral rigid-unit modes).
- **Internal-strain failure of Cauchy's relation in non-centrosymmetric crystals:** M. Born and K. Huang, *Dynamical Theory of Crystal Lattices* (Oxford, 1954), §11.
- **Scope:** Ideal central-force harmonic bar network under infinitesimal one-cell-periodic homogeneous strain with unstressed rest lengths; no claim is made for finite strains, bond-bending forces, or real boride crystals. This study addresses the general-$n$ block-minimisation formalisation track (`docs/formalization.md` item 4) and the two- versus higher-dimensional shear distinction (`Issue #101`), complementing the 3D nine-bar split-FCC bulk/shear study in `#117` without modifying any existing result or locked checker.

## Reproducing Everything

```bash
cd studies/all-n-elastic-invariants

# 1. Pure-Init Lean 4.36.0 build, 71/71 literal [] axiom check, and cold kernel replay
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh IncentreElasticAllN

# 2. Zero-shared-code exact Q(sqrt 2) Cartesian Schur-complement check (3x interpreter parity)
python3 -I -B test_all_n_elastic_independent.py
python3 -I -O -B test_all_n_elastic_independent.py
python3 -I -B -W error test_all_n_elastic_independent.py
```

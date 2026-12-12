# Signless-Laplacian Crystal Rigidity, Bipartite Shear Collapse, and Strongly Regular Bose–Mesner Elasticity

Replacing the complete intra-cell contact graph $K_n$ of the $n$-dimensional bridged cross-polytope framework by an arbitrary simple undirected graph $G = (V, E)$ on the $n$ coordinate axes preserves two structural invariances that at first look tied to cubic symmetry, while exposing the graph-theoretic operator that actually governs macroscopic shear. Before internal joints settle, the unrelaxed framework obeys Cauchy's central-force equality entrywise across edges and non-edges alike,

$$C_{ii,jj}^{\mathrm{aff}}(G) = C_{ij,ij}^{\mathrm{aff}}(G) = 2^{1-n} k_1 t^2 A_{ij}(G),$$

and every modulus depends on where the joint $p(i, s) = s \, t \, e_i$ sits along its axis ($0 < t < 1$). Once the $2n$ joints relax under homogeneous periodic strain, independent transverse pair displacements $u_j(i, s_1) = s_1 t \varepsilon_{ij}$ decouple across distinct edges — even when $G$ has an irregular degree sequence $d_0, \dots, d_{n-1}$ — annihilating every off-diagonal coordinate-plane shear modulus ($C_{ij,ij}^{\mathrm{rel}}(G) = 0$) and eliminating $t$ identically from the energy. What remains on the $n$ axial strains is the harmonic-series operator combination of the inter-cell bridges ($k_2$) and the **signless Laplacian** $Q(G) = D(G) + A(G) = M(G)^\top M(G)$, where $M(G) \in \{0, 1\}^{|E| \times n}$ is the unsigned vertex–edge incidence matrix:

$$C_{\mathrm{axial}}^{\mathrm{rel}}(G) = 2^{2-n} k_1 k_2 \, Q(G) \big(k_1 Q(G) + 2 k_2 I_n\big)^{-1}.$$

## Exact Bipartite Dichotomy and Bulk–Shear Coupling on Irregular Graphs

Because $k_1 Q(G) + 2 k_2 I_n \succ 0$ for all $k_1 \ge 0$ and $k_2 > 0$, $\ker C_{\mathrm{axial}}^{\mathrm{rel}}(G) = \ker Q(G) = \ker M(G)$, whose dimension equals the number $b_0^{\mathrm{bip}}(G)$ of bipartite connected components of $G$. Separating unconstrained axial rank-deficiency from pure trace-free axial shear ($e \in \mathbf{1}_n^\perp \setminus \{0\}$) resolves both the regular law and its irregular boundary:

1. **Zero-energy axial modes ($\det C_{\mathrm{axial}}^{\mathrm{rel}}(G) = 0$):** An axial strain relaxes to zero energy if and only if $G$ has at least one bipartite connected component $B = L \sqcup R$. Setting both strain and internal breathing to $e_i = y_i = +c$ on $L$, $-c$ on $R$, and $0$ outside $B$ zeroes every bridge stretch ($e_i - y_i = 0$) and every intra-cell bar stretch ($y_u + y_v = 0$) simultaneously; conversely, any closed walk of odd length $2m + 1$ forces $e_{w_0} = -e_{w_0} \implies e_{w_0} = 0$ and kills the kernel across its component.
2. **Pure trace-free shear collapse ($C'(G) = 0$ on $\mathbf{1}_n^\perp$):** Because a component kernel vector carries trace $c(|L| - |R|)$, $\ker Q(G) \cap \mathbf{1}_n^\perp \neq \{0\}$ holds if and only if $G$ has **at least two bipartite components or a balanced bipartite component ($|L| = |R|$)**. In every $r$-regular graph ($r \ge 1$), double-counting edges between $L$ and $R$ gives $r|L| = |E(B)| = r|R|$, so every bipartite component is automatically balanced ($C'(G) = 0 \iff G$ has a bipartite component, valid for $r = 0$ as well since $n \ge 2$ gives $n \ge 2$ components). On an unbalanced single-bipartite-component graph such as the star $K_{1, m}$ ($m \ge 2$), the unique zero-energy mode $(+1, -1, \dots, -1)$ has non-zero trace $1 - m$, coupling bulk dilation to shear so that $\det C_{\mathrm{axial}}^{\mathrm{rel}}(K_{1, m}) = 0$ while pure trace-free shear remains strictly positive ($C'(K_{1, m}) > 0$).
3. **Spectral frustration bound and exact regular shear modulus:** Monotonicity of $\mu \mapsto \frac{k_1 k_2 \mu}{k_1 \mu + 2 k_2}$ bounds every Rayleigh quotient below by the minimum signless-Laplacian eigenvalue $q_{\min}(G) = \lambda_{\min}(Q(G))$. When $G$ is $r$-regular, $Q(G)\mathbf{1}_n = 2r \mathbf{1}_n$ attains the top eigenvalue, so $\mathbf{1}_n^\perp$ contains the eigenspace of $q_{\min}(G) = r + \lambda_{\min}(A(G))$ and the bound becomes an exact equality alongside the hydrostatic row-sum law:

$$C'(G) = \frac{2^{1-n} k_1 k_2 \, q_{\min}(G)}{k_1 q_{\min}(G) + 2 k_2}, \qquad \frac{1}{n}\mathbf{1}_n^\top C_{\mathrm{axial}}^{\mathrm{rel}}(G)\mathbf{1}_n = \frac{2^{2-n} r k_1 k_2}{r k_1 + k_2}.$$

4. **Strongly regular Bose–Mesner resolvent, two-hop negative cross-stiffness, and cospectral crystals:** For any strongly regular graph $\mathrm{srg}(n, r, \lambda, \mu)$, $Q(G)^2 - \tau Q(G) + \pi I_n = 0$ on $\mathbf{1}_n^\perp$ with $\tau = 2r + \lambda - \mu$ and $\pi = r(r + \lambda - \mu - 1) + \mu$, so $(k_1 \pi I_n + 2 k_2 Q)(k_1 Q + 2 k_2 I_n) = (k_1^2 \pi + 2 k_1 k_2 \tau + 4 k_2^2) Q$ on $\mathbf{1}_n^\perp$. Every entry $(C_{11}^{\mathrm{rel}}, C_{12}^{\mathrm{adj}}, C_{12}^{\mathrm{non}})$ is therefore an explicit rational function of $(n, r, \lambda, \mu, k_1, k_2)$ even when the eigenvalues of $Q(G)$ are quadratic irrationals ($\mathrm{Paley}(5) = C_5$, $\mathrm{Paley}(13)$). Whenever $\mathrm{diam}(G) \ge 2$, two-hop sign inversion through $Q(G)$ produces **strictly negative non-adjacent cross-axial couplings without prestress** ($C_{12}^{\mathrm{non}} = -1/264$ on $C_5$ and $-1/18432$ on Petersen at $k_1 = k_2 = 1$; $-9/2240$ on the octahedron $\mathrm{CP}(3)$ at $(k_1, k_2) = (3, 2)$). Moreover, non-isomorphic strongly regular graphs with identical parameters — such as the $4 \times 4$ rook graph $K_4 \square K_4$ (eight $K_4$ cliques) and the Shrikhande graph (locally $C_6$, zero $K_4$ cliques) at $\mathrm{srg}(16, 6, 2, 2)$ — possess identical relaxed elastic tensors ($1791/18350080$, $51/18350080$, $-9/18350080$ at $(k_1, k_2) = (3, 2)$).

## Pure-`Init` Lean `4.36.0` Formalisation (`SignlessLaplacianRigidity.lean`)

All `101/101` public theorems in [`SignlessLaplacianRigidity.lean`](SignlessLaplacianRigidity.lean) (`23` domain graph-rigidity theorems, `16` finite vertex/edge sum theorems, and `62` constructive signed-integer ring/order/zero-extraction theorems, plus `46` private helpers = `147/147` user theorems) compile against core `Init` alone (`packages: []`, zero Mathlib) with **literal `[]` kernel axioms** and pass cold out-of-process replay under `leanchecker --fresh`:

| Theorem | Exact Statement Proved in Pure-`Init` Lean `4.36.0` | Kernel Axioms |
|---|---|---|
| `graph_edge_t_invariance_and_shear_zero` | Affine Cauchy equality on edges/non-edges, decoupled transverse shear cancellation, and $t$-elimination | `[]` |
| `qAction_eq_degree_plus_adjacency` | $(Q(G) y)_i = \deg_G(i) y_i + \sum_{j \sim i} y_j$ for every finite graph `edges : List (Nat × Nat)` | `[]` |
| `unsigned_incidence_gram_eq_signless_laplacian` | $\sum_{i=0}^{n-1} x_i (Q(G) y)_i = \sum_{(u, v) \in E} (x_u + x_v)(y_u + y_v)$ and $Q(G) \succeq 0$ (`signless_laplacian_quadratic_psd`) | `[]` |
| `universal_graph_schur_sos_identity` | Arbitrary-graph integer Schur sum-of-squares decomposition, global lower bound, and zero-residual attainment | `[]` |
| `eigenvector_harmonic_series_law` | Exact eigenmode harmonic-series stiffness law and $r$-regular hydrostatic bulk law (`regular_graph_bulk_modulus_law`) | `[]` |
| `bipartite_component_zero_energy_sufficiency` | Zero relaxed energy $E_{\mathrm{graph}}(v, v) = 0$ and trace $(|L| - |R|)\,\mathrm{amp}$ for any bipartite component | `[]` |
| `regular_bipartite_component_is_balanced` | Double-counting $r|L| = |E_{\mathrm{comp}}| = r|R| \implies |L| = |R|$ for all $r \ge 1$, plus two-component zero shear | `[]` |
| `zero_relaxed_energy_forces_incidence_kernel` | Constructive necessity $E_{\mathrm{graph}} = 0 \implies e = y \in \ker M(G)$ when $k_1, k_2 > 0$ | `[]` |
| `odd_cycle_annihilates_component_kernel` | Walk sign alternation (`walk_alternating_sign_law`), all-$(2m+1)$ odd-cycle rigidity, and 2-colouring extraction | `[]` |
| `unbalanced_star_no_trace_free_zero_mode` | $\ker Q(K_{1, m+2}) \cap \mathbf{1}^\perp = \{0\}$ for all $m \ge 0$ despite $\det C_{\mathrm{axial}}^{\mathrm{rel}}(K_{1, m+2}) = 0$ | `[]` |
| `spectral_frustration_monotonicity_law` | Cross-multiplied monotonicity and strict positivity of $\mu \mapsto k_1 k_2 \mu / (k_1 \mu + 2 k_2)$ | `[]` |
| `srg_bose_mesner_resolvent_identity` | Polynomial Bose–Mesner resolvent identity for $\mathrm{srg}(n, r, \lambda, \mu)$ without square roots | `[]` |
| `hypercube_all_dim_trace_free_zero_shear` | Symbolic all-dimension proof that $Q_{d+1}$ ($2^{d+1}$ axes) carries a non-zero trace-free zero-energy shear mode | `[]` |
| `canonical_nonbipartite_crystal_srg_certificates` | Kernel certificates for $C_5$, Petersen, $\mathrm{Paley}(q)$, $\mathrm{CP}(m)$, $E_8$ ($q_{\min} = 52$), and Rook/Shrikhande | `[]` |

## Zero-Shared-Code $\mathbb{Q}(\sqrt{2})$ Cartesian Verification and Adversarial Controls

[`test_signless_laplacian_independent.py`](test_signless_laplacian_independent.py) shares zero code with [`verify_signless_laplacian_rigidity.py`](verify_signless_laplacian_rigidity.py). Across `44` canonical configurations — bipartite regular ($C_4, C_6, K_{2,2}, K_{3,3}, Q_3$), irregular unbalanced vs multi-component ($K_{1,2}, K_{1,3}, K_{2,3}, K_{1,2} \sqcup K_2$, paw, $2 K_3$), non-bipartite ($K_3..K_5$, $C_5$, octahedron $\mathrm{CP}(3)$, $\mathrm{Paley}(9)$, Petersen, $\mathrm{Paley}(13)$, 3D FCC 12-neighbour cuboctahedron, $4\times 4$ rook, and Shrikhande), plus the 120-line projective $\mathrm{srg}(120, 56, 28, 24)$ and 240-root Gosset $4_{21}$ kissing graphs of $E_8$ — it builds `96` full $2n^2 \times 2n^2$ Cartesian stiffness matrices over $\mathbb{Q}(\sqrt{2})$ (up to $200 \times 200$ at $n = 10$), eliminates internal displacements by exact Gaussian RREF, checks the positive-definite signless-Laplacian operator system across all `44` records up to $n = 16$, verifies $t$-invariance across $t \in \{2 - \sqrt{2}, \sqrt{2} - 1, 3/7\}$, and kills `24/24` mathematical and schema mutants.

## Prior Art and Scope

- **Signless Laplacian and spectral bipartiteness:** M. Desai and V. Rao, *J. Graph Theory* 18(2), 181–194 (1994) ($\lambda_{\min}(D + A) = 0 \iff$ bipartite component); D. Cvetković, P. Rowlinson, and S. K. Simić, *Linear Algebra Appl.* 423, 155–171 (2007); S. S. Shrikhande, *Ann. Math. Statist.* 30(3), 781–798 (1959) ($\mathrm{srg}(16, 6, 2, 2)$ uniqueness exception).
- **Periodic contact geometry and internal-strain elasticity:** C. S. Borcea and I. Streinu, *Math. Mech. Solids* 26(2), 199–216 (2021); M. Born and K. Huang, *Dynamical Theory of Crystal Lattices* (Oxford, 1954), §11.
- **Scope:** Ideal unstressed central-force harmonic bar-and-joint frameworks on $2n$ axial joints under infinitesimal one-cell-periodic strain. Add-only under `studies/signless-laplacian-rigidity/`, leaving `results/`, `certificates/`, and `commitment/` untouched.

## Reproducing Everything

```bash
cd studies/signless-laplacian-rigidity
./reproduce.sh
```

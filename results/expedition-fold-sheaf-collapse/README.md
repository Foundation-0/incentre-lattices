# Rank-1 Elastic Collapse, 4D Pure-Shear Duality, & 8D `F_8 -> E_8` Sheaf Bifurcation

**Scope & Verification Status:**
- **Exact finite-case replay (verified in CI):** [`fold_sheaf_collapse.py`](./fold_sheaf_collapse.py) uses pure Python 3 stdlib exact rational arithmetic (`fractions.Fraction`, zero floats, zero external dependencies) to replay exact $q=0$ cellular sheaf cohomology and elastic Schur complements on the enumerated finite cases below ($n = 3..8$, rational curve points, $s = 1$, and the non-symmetrizable 3-cycle negative control).
- **Universal $n \ge 3$ and full-interval $s \in (0, 1]$ statements (analytical / conjectural beyond $n = 3..8$):** The general-$n$ and all-$s \in (0, 1]$ rank-1 statements and closed-form trace formulas for $n > 8$ are analytical conjectures motivated by the constructor and mechanism below; the finite script replay verifies only the enumerated cases and does not constitute a formal or universal proof over arbitrary $n$ or the full continuum interval. Independent external prior-art review has not been performed.

## Constructor, Assumptions, and Exact Results

Building on the $F_n \to D_n$ twisted $n$-cycle matrix $C_n$ (`make_twisted_cycle_Cn`, $n \ge 3$, whose non-zero entries are the skew $\pm 1$ pairs at vertex $0$, $(C_n)_{0, 1} = (C_n)_{0, n-1} = -1$ and $(C_n)_{1, 0} = (C_n)_{n-1, 0} = +1$, together with symmetric $-1$ entries in both directions along the path $1 \dots n - 1$, $(C_n)_{k, k+1} = (C_n)_{k+1, k} = -1$ for $1 \le k \le n - 2$, giving diagonal symmetrizer $\tau^* = (-1, 1, \dots, 1)$ unique up to non-zero scalar multiple so $\operatorname{diag}(\tau^*) C_n$ is symmetric), the 4D Clifford-nilpotent constructor $C_4^{\mathrm{nilp}}$ ($C_4^2 = 0$, diagonal symmetrizer $\tau^* = (1, 1, -1, -1)$ unique up to scale), and the 8D canonical Sylvester–Hadamard constructor $C_8 = \frac{1}{2} H_8$ (symmetric, $\tau^* = \mathbf{1}$ unique up to scale), [`fold_sheaf_collapse.py`](./fold_sheaf_collapse.py) evaluates exact rational bar vectors $b_i(s) = a(s) e_i + t(s) (C)_i$ along $a^2 + 2 t^2 = 2$ (assuming connected support graph, diagonal symmetrizability unique up to non-zero scalar multiple, and $t(s) > 0$ so the rotational locking map $M_{\mathrm{rot}}: \mathfrak{so}(n) \to \mathbb{Q}^n$ has rank $n - 1$ with 1-dimensional cokernel spanned by $\tau^*$):

1. **Exact Pure-$\mathbb{Q}$ Curve Parametrizations (Algebraic Identities):**
   - For $F_n \to D_n$: $a(k) = \frac{4k}{2k^2+1}$, $t(k) = \frac{2k^2-1}{2k^2+1}$ satisfies $a^2 + 2t^2 \equiv 2$ identically in $\mathbb{Q}(k)$.
   - For all-spinor $c_{ii} = -1/2$ $F_8 \to E_8$: $a(m) = \frac{1-4m}{2m^2-m+1}$, $t(m) = \frac{1-2m^2}{2m^2-m+1}$ satisfies $a^2 - a t + 2 t^2 \equiv 2$ identically in $\mathbb{Q}(m)$.
2. **Rank-1 Elastic Collapse Along $F_n \to D_n$ (Replayed for $n = 3..8$; Conjectural for Arbitrary $n$ and Full $s \in (0, 1]$):**
   - **Enumerated cases replayed exactly:** At $s = 0$, $F_n(0)$ has elastic rank $n$. On the tested finite cases ($C_n$ for $n = 3..7$, $C_4^{\mathrm{nilp}}$, and sampled rational interior points plus $s = 1$), $\operatorname{rk}(M_{\mathrm{rot}}) = n - 1$, $q = 0$ sheaf Betti numbers drop to $H^0 = \frac{n(n-1)}{2} + 1$ and $H^1 = \frac{n(n-3)}{2} + 1$, and macroscopic stiffness $S_{\mathrm{cell}}(s)$ drops from rank $n$ to **exact rank 1** (`inertia = [1, 0, n(n+1)/2 - 1]`).
   - **Exact $s = 1$ trace on enumerated cases:** `4` at $n = 3$, and matching $\frac{6n-2}{n}$ across $n = 4..7$ (`11/2, 28/5, 17/3, 40/7`) with $S_{00} = 1/n$ (analytical pattern for $n \ge 8$ marked conjectural pending a symbolic arbitrary-$n$ derivation).
   - **Macroscopic Rank-1 Stress Pattern (checked on $C_3..C_5$, $C_4^{\mathrm{nilp}}$, and $H_8$ at $L = 2I + C$):**
     $$\sigma^* = C^\top \operatorname{diag}(\tau^*) C + 2 \operatorname{diag}(\tau^*) C.$$
   - **Analytical conjecture for arbitrary $n \ge 3$ and all $s \in (0, 1]$:** Under the constructor assumptions above (connected support graph, diagonal symmetrizer $\tau^*$ unique up to non-zero scalar multiple, $t(s) > 0$, and non-vanishing of the single cross-bar-coupled stress $\sigma^*$), the rank-1 collapse and Betti-number drop are conjectured to hold for every $n \ge 3$ and every $s \in (0, 1]$. No symbolic proof covering arbitrary $n$ and the full interval is formalized in this PR.
3. **4D Clifford-Nilpotent `C_4^nilp` Pure-Shear / Zero-Axial Exact Duality (Verified Exact Finite Case):**
   - At $s=1$, every axial component of $\sigma^*$ cancels identically (`axial_block_identically_zero = True`, `mode = [0,0,0,0,1,1,0,0,1,1]`, `tr(S_cell) = 4` vs $C_4$'s `11/2`) — pure shear / zero bulk modulus, orthogonal dual to pure-axial $F_4(0)$.
4. **Full Jamming Transition & Exact 4D / 8D Elastic Isotropy (Verified Exact Finite Cases):**
   - $D_3$ (`36` bars/cell): `(6, 0, 0)`, $C_{11}=1, C_{12}=C_{44}^{\mathrm{Voigt}}=1/2$ (Cauchy holds), Zener $A=2$.
   - $D_4$ (`96` bars/cell, identical for $C_4$ and $C_4^{\mathrm{nilp}}$): `(10, 0, 0)`, $C_{11}=3/2, C_{12}=C_{44}^{\mathrm{Voigt}}=1/2$, exact 4D $O(4)$-isotropy $A(D_4) = 1$.
5. **8D $F_8 \to E_8$ Elastic Bifurcation & $O(8)$-Isotropic Jamming (Verified Exact Finite Cases):**
   - **Cyclic $\mathbb{Z}/16\mathbb{Z}$ $\ker(\phi)$ all-spinor bases:** Exhaustively **`0`** diagonally symmetrizable $\implies \operatorname{rk}(M_{\mathrm{rot}}) = 8/8$, $H^0=28, H^1=20$, rank-0 collapse (`S_cell === 0`) at both pure-$\mathbb{Q}$ interior `(16/11, 7/11)` and `s=1`.
   - **Canonical Sylvester–Hadamard $C_8 = \frac{1}{2} H_8$ (checked at $s = 1$):** Symmetric ($\tau^* = \mathbf{1}$, unique up to scale) $\implies \operatorname{rk}(M_{\mathrm{rot}}) = 7/8$, $H^0=29, H^1=21$, exact rank-1 collapse with unique stress tensor $\sigma^* = 2 I_8 + H_8$ (`inertia = (4, 4, 0)`, eigenvalues $2 \pm 2\sqrt{2}$) verified at the $s = 1$ endpoint $(a, t) = (0, 1)$ (interior points along the Hadamard curve are not evaluated by the script; the interior point `(16/11, 7/11)` above is evaluated on the separate cyclic all-spinor construction).
   - **Jammed 240-root $E_8$ (spherical 7-design, Bravais vol = 1):** Full rank `(36, 0, 0)`, $C_{11}=9, C_{12}=C_{44}^{\mathrm{Voigt}}=3$, exact 36x36 8D $O(8)$-isotropy $A(E_8) = 1$ (vs 112-root $D_8$'s $A(D_8) = 1/3$).
   - **Negative control:** Non-symmetrizable 3-cycle (`C3[0][1]=+1`) yields `rk(M_rot) = 3/3`, `H0 = 3, H1 = 0`, `C_inertia = [0, 0, 6]` (rank 0).

## Reproduction

```bash
python3 -I -B results/expedition-fold-sheaf-collapse/fold_sheaf_collapse.py
python3 -I -O -B -W error results/expedition-fold-sheaf-collapse/fold_sheaf_collapse.py --json
```

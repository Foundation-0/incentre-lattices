<!-- SPDX-License-Identifier: MIT AND CC-BY-4.0 -->
# Stern–Brocot $SL(2, \mathbb{Z})$ Unimodular Lattices and Silver-Ratio Pell Convergents (Pure-`Init` Lean `4.36.0`)

Every finite left/right word in the Stern–Brocot tree acts on $\mathbb{Z}^2$ through $SL(2, \mathbb{Z})$, which preserves 2D lattice covolume and Gram determinant identically and connects unimodular rational scaling directly to Gauss–Lagrange reduction and the $\mathbb{Z}[\sqrt{2}]$ silver-ratio Pell convergents underlying the incentre radius $r = \sqrt{2} - 1$ and truncated-cube parameter $t^* = 2 - \sqrt{2}$. `BrocotUnimodularLattices.lean` certifies `158/158` public theorems in standalone Pure-`Init` Lean `4.36.0` (`packages = []`, zero Mathlib, zero `sorry`, literal `[]` empty axiom footprint in `VerifyAxioms.lean` and `leanchecker --fresh`), paired with an exact zero-float Python verifier (`verify_brocot_lattices.py` and `test_brocot_lattices.py`).

## Evidence Labels and Scope (`docs/audit.md`)

- **Lean `4.36.0` Module (`BrocotUnimodularLattices.lean`, `158/158 []`):** **`PROVEN` (machine-checked in Lean `4.36.0` core kernel, zero Mathlib, zero axioms).** Independent human mathematical review of the formalisation is not claimed.
  - `96` core theorems in Section 0 (constructive `Nat`/`Int` ring, order, and reflective `ZExpr` normalizer), `12` in Section 1 (`SL(2, Z)` and `GL(2, Z)` matrix group algebra), `12` in Section 2 (Stern–Brocot `L`/`R` unimodular paths, mediant sandwiching, and classical unimodular witnesses), `15` in Section 3 (2D lattice Gram-matrix congruence $\det(M^T G M) = (\det M)^2 \det(G)$, covolume invariance, and Gauss–Lagrange shear/swap invariance), `14` in Section 4 (silver-ratio Pell identity $Q_n^2 - 2 P_n^2 = (-1)^n$, consecutive unimodular determinant, multiplicative $\mathbb{Z}[\sqrt{2}]$ norm, and exact incentre $r$ and $t^*$ Pell residuals), and `9` in Section 5 (Cayley rational circle identity and constructive obstructions).
- **Exact Python Verifier (`verify_brocot_lattices.py`):** **`VERIFIED` (exact integer and `Fraction` arithmetic, zero floats, zero `/` division, `6/6` planted fault controls rejected).** Classical theorems (Stern–Brocot tree, Gauss–Lagrange 2D reduction, Pell convergents, Cayley rational circle map) are **`KNOWN`** prior art unified here into a single zero-axiom machine-checked package.

## Mathematical Summary

1. **Stern–Brocot $SL(2, \mathbb{Z})$ Unimodularity & Rational Scale Precision:**
   - `brocotEval_det_one` proves by structural induction over arbitrary finite path words `path : List Bool` that every Stern–Brocot generator product lies in $SL(2, \mathbb{Z})$ ($\det = 1$), and `mediant_left_det` / `mediant_right_det` / `mediant_gt_left` / `mediant_lt_right` preserve unimodularity and strict rational bracketing at every step.
   - Across `8` canonical constants ($\pi$, $\sqrt{2}$, $\varphi$, $1/\sqrt{128}$, $10^{-1/8}$, $\tan(\pi/8) = \sqrt{2}-1$, $\tan(\pi/12) = 2-\sqrt{3}$, synodic month) and denominator caps $Q \in \{16, 64, 256, 1024\}$, Stern–Brocot wins `32/32` pairs over dyadic grids with exact-$\mathbb{Q}$ geometric-mean error reductions exceeding `52.519x` at $Q = 256$ and `197.791x` at $Q = 1024$.
2. **2D Unimodular Lattice Covolume & Gauss–Lagrange Reduction:**
   - `gramDet_congruence` proves $\det(M^T G M) = (\det M)^2 \det(G)$ over $\mathbb{Z}$, yielding `brocot_lattice_covolume_invariant`, `shear_gramDet_invariant`, and `swap_gramDet_invariant`.
   - `verify_brocot_lattices.py` reduces `12` skewed 2D bases via exact integer Gauss–Lagrange steps, confirming $|\det(U)| = 1$, exact covolume and Gram-determinant preservation, and Minkowski reduction ($\|b_1\|^2 \le \|b_2\|^2$ and $2|b_1 \cdot b_2| \le \|b_1\|^2$).
3. **Silver-Ratio Pell Convergents & $\mathbb{Z}[\sqrt{2}]$ Incentre Bridge:**
   - `pell_identity_all` and `pell_unimodular_consecutive` prove $Q_n^2 - 2 P_n^2 = (-1)^n$ and $P_{n+1} Q_n - P_n Q_{n+1} = (-1)^n$ for every $n \in \mathbb{N}$; `incentre_pell_r_residual` and `incentre_pell_tstar_residual` transfer the exact Pell residual onto the rational approximants $r_n = (Q_n - P_n)/P_n \to \sqrt{2} - 1$ and $t_n = (2 P_n - Q_n)/P_n \to 2 - \sqrt{2}$, alongside `zsqrt2_incentre_c_sq_eq_two_r_sq` ($c^2 = 2 r^2$).
4. **Constructive Obstructions:**
   - `dyadic_third_obstruction_nat`: $3 k \ne 2^m$ for all $m, k \in \mathbb{N}$ (dyadic grids cannot represent $1/3$ exactly).
   - `singular_det_zero_collapses_gram`: any $\det(M) = 0$ integer map collapses the lattice Gram determinant to `0`.
   - `prime_113_not_two_wheel_smooth_64`: Zu Chongzhi's optimal denominator $113$ in $355/113$ cannot factor into two $\le 64$-tooth wheels, bounding hardware-factorizable rational ratios.

## Layout

| Path | Role |
|---|---|
| `BrocotUnimodularLattices.lean` | Self-contained Pure-`Init` Lean `4.36.0` formalisation (`158` public theorems, `0` imports) |
| `VerifyAxioms.lean` | Exhaustive `#print axioms` audit over all `158/158` public theorems |
| `axioms.log` | Expected `VerifyAxioms.lean` output (`158/158` reporting `does not depend on any axioms`) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Standalone Lean `4.36.0` package configuration (`packages = []`) |
| `verify_brocot_lattices.py` | Exact integer/`Fraction` Python verifier (`--check`, zero floats, `6/6` planted fault controls) |
| `test_brocot_lattices.py` | Isolated unittest suite (`5` tests, zero bare `assert`s) |

## Reproduction (CPU-Only)

```bash
cd studies/brocot-unimodular-lattices

# 1. Lean 4.36.0 clean build, axiom check, and independent kernel replay (in an isolated copy):
lake build
lake env lean VerifyAxioms.lean | diff -u axioms.log -
lake env leanchecker --fresh BrocotUnimodularLattices
lake env leanchecker --fresh VerifyAxioms

# 2. Exact Python verification and tests across all 3 isolated modes:
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags verify_brocot_lattices.py --check | sha256sum
  PYTHONDONTWRITEBYTECODE=1 python3 $flags test_brocot_lattices.py
done
```

<!-- SPDX-License-Identifier: MIT AND CC-BY-4.0 -->
# Radon Spectral Gaps, Eisenstein Polyiamond Bifurcation, and a Finite L1 Cut Obstruction (Pure-`Init` Lean `4.36.0`)

This study joins three exact finite certificates around lattice hulls and L1 geometry. First, it corrects the even-order spectral gaps of the sin-circulant `S_ij = sin(|i-j| pi/k)`: `eta_4 = sqrt(2)-1` and `eta_6 = 2-sqrt(3)`, not the odd-form values `1/2` and `sqrt(3)/6`. Second, it proves a universal constant Eisenstein-lattice bifurcation: at `n = 6m+1` cells, the branched Y-star hull exceeds the unbranched HalfHex hull by exactly one unit triangle for every `m >= 1`. Third, it certifies a sharp `4x4` sign-grid obstruction over `F3*`, with the Hadamard matrix `H4` as the equality witness and with a precise modular-trace route obstruction at `p = d = 3`.

The formalisation is intentionally small and audit-ready: three standalone Pure-`Init` Lean `4.36.0` modules, `49/49` public theorems, zero external packages, zero placeholder proofs, and an exhaustive axiom printout in `VerifyAxioms.lean` / `axioms.log`. The accompanying Python checkers use only exact integer or rational arithmetic, contain zero bare `assert` statements, and produce byte-identical stdout under isolated, optimized, and warning-as-error interpreter modes.

## Exact claims

- **Spectral gaps:** `eta_3 = sqrt(3)/2` with minimizers `r = [1,2]`; `eta_4 = sqrt(2)-1` with minimizer `r = [2]`; `eta_6 = 2-sqrt(3)` with minimizer `r = [3]`.
- **Even-k correction:** `eta_4 != 1/2` and `eta_6 != sqrt(3)/6`; moreover `eta_4^2 = 3-2sqrt(2)` and `eta_6^2 = 7-4sqrt(3)` are not rational.
- **Eisenstein areas:** `Y-star(m) = 3m^2 + 6m + 1 = (n^2+10n+1)/12` and `HalfHex(m) = 3m^2 + 6m = (n^2+10n-11)/12` for `n = 6m+1`, so the gap is exactly `1` for all `m >= 1`.
- **Refuted linear gap:** `2m-1` fails at `m=2`, where the areas are `25` and `24` and the true gap is `1`, not `3`.
- **Finite obstruction:** row products `(-1,+1,+1,+1)` with column products `(+1,+1,+1,+1)` are impossible for a `4x4` sign grid over `F3*`; exhaustive search checks all `65536` grids.
- **Sharp witness:** `H4` realizes the three-cut rank-size certificate `K = 2(1-delta_ij)`, has L1 distortion `1`, and is Schoenberg negative-type.
- **Route boundary:** the modular-trace hypothesis `p ∤ d` fails at `p=3`, `d=3`; this blocks that proof route while leaving the Hadamard existence witness intact.

## Kernel and checker receipts

| Module | Public theorems | Exact axiom receipt |
|---|---:|---|
| `RadonSpectralGap.lean` | `31` | `30` axiom-free; `1` uses `[propext, Quot.sound]` |
| `EisensteinPolyiamondBifurcation.lean` | `9` | `3` axiom-free; `2` use `[propext]`; `4` use `[propext, Quot.sound]` |
| `FiniteL1CutObstruction.lean` | `9` | `3` axiom-free; `2` use `[propext]`; `4` use `[propext, Quot.sound]` |

No public theorem uses `Classical.choice`. The Python receipts are `6492` exact spectral checks, `4130` exact Eisenstein checks, and `211` exact-rational finite-braid checks.

## Layout

| Path | Role |
|---|---|
| `RadonSpectralGap.lean` | Exact quadratic-ring spectral-gap and finite circulant certificates |
| `EisensteinPolyiamondBifurcation.lean` | Symbolic shoelace proof of the constant `+1` bifurcation |
| `FiniteL1CutObstruction.lean` | Finite parity obstruction, cut certificate, Schoenberg negative type |
| `VerifyAxioms.lean`, `axioms.log` | Exhaustive public-theorem axiom audit |
| `spectral_gap.py` | Exact spectra, Radon identity, polynomial identities, argmin windows |
| `eisenstein_bifurcation.py` | Concrete and symbolic hull/contact-tree verification |
| `finite_l1_braid.py` | Exact-rational finite L1 braid verification |
| `FINDINGS.md` | Compact claims, falsifiers, receipts, and provenance |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Standalone Lean `4.36.0` package configuration with no dependencies |

## Reproduction (CPU-only)

```bash
cd studies/radon-eisenstein-l1-braid
lake build
lake env lean VerifyAxioms.lean | diff -u axioms.log -
lake env leanchecker --fresh RadonSpectralGap
lake env leanchecker --fresh EisensteinPolyiamondBifurcation
lake env leanchecker --fresh FiniteL1CutObstruction
lake env leanchecker --fresh VerifyAxioms

for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags spectral_gap.py | sha256sum
  PYTHONDONTWRITEBYTECODE=1 python3 $flags eisenstein_bifurcation.py | sha256sum
  PYTHONDONTWRITEBYTECODE=1 python3 $flags finite_l1_braid.py | sha256sum
done
```

## Provenance

The spectral and lattice context is inspired by `mgpai22/math`; the finite braid uses `mgpai22/pvsnp` and public certificate ideas in `1337isnot1337/solved-conjectures`. The certificates here are independent exact rechecks and deliberately scope what is proved: they do not claim a general spectral theorem for every lattice, a classification of all polyiamonds, or a resolution of any broader L1 embedding question.

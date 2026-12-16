# Silver-Polytope Pure-`Init` Lean Package, Exact $\mathbb{Q}(\sqrt{2})$ Oracle, and Rate-Normalized RVQ Proxy Evaluation

This study directory contains:
1. **A self-contained Pure-`Init` Lean `4.36.0` formalization** (`lean/`, `212` theorems / `290` public declarations across `5` modules, zero Mathlib, zero `Classical.choice`, zero `sorryAx`) covering constructive $\mathbb{Q}(\sqrt{2})$ arithmetic, universal two-branch Farkas minimax duality, $\mathrm{CaB}_6$ packing & FCC window identities, Pell–Lucas square-triangular parity, dihedral angle-halving recursion bounds, and all-$n$ cross-polytope Maxwell/elastic sum-of-squares identities.
2. **A zero-shared-code exact $\mathbb{Q}(\sqrt{2})$ Python oracle & $S_d$-reduced census** (`src/exact_qsqrt2_oracle.py`, `results/oracle_results.json`) cross-checking the algebraic theorems with Python `fractions.Fraction` arithmetic and enumerating stellar incenter vs. centroid subdivision up to $d = 64, L = 3$ (`274,625` cells).
3. **A rate-normalized residual vector quantization (RVQ) proxy benchmark** (`src/silver_rvq_bench.py`, `results/rvq_bench_results.json`) showing that $d = 64$ Silver-Polytope Incenter RVQ is **falsified** for $L_2$ weight quantization relative to $D^* + U_{64} + \mathrm{BW}_{16}^{\mathrm{int}}$ and $D^* + U_{64} + \mathrm{NVFP4}$ in both raw SQNR and the linear `6.0206` dB/bit rate-normalized proxy at ~`4.75–4.81` bpw (and under that rate-normalized proxy at low rate, where raw SQNR rises slightly at `+0.2812` extra bpw).

---

## Evidence Labels and Scope (`docs/audit.md`)

- **Arm A (`lean/`, `212` theorems / `290` declarations): `PROVEN` (machine-checked in Lean `4.36.0` core kernel, no Mathlib).**
  - Independent human mathematical review of the proofs is **not** claimed.
  - Scope limits are noted explicitly per theorem below (in particular, `stellar_split_preserves_outer_base_edge` is combinatorial over an arbitrary type `T`, and `shear_relaxation_C44_zero` is a scalar cancellation identity; the full periodic spring-tensor derivation of $C_{44}=0$ and $C_{11}/C_{12}=(n-1)^2$ remains in [`results/rigidity-nd/PROOF.md`](../../results/rigidity-nd/PROOF.md)).
- **Arm B1 (`src/exact_qsqrt2_oracle.py`): `VERIFIED` (exact `Fraction` algebra for algebraic checks; finite floating-point evaluation for the angle-halving law and $S_d$ census).**
- **Arm B2 (`src/silver_rvq_bench.py`): `VERIFIED` on CPU-only synthetic proxy matrices (`128 x 512`, `256` calibration + `256` disjoint evaluation tokens; zero GPU execution, zero model weight file I/O); hypothesis `FALSIFIED`.**

---

## 1. Pure-`Init` Lean `4.36.0` Package (`lean/`)

`lean/lake-manifest.json` specifies `"packages": []` (strictly `Init`, zero Mathlib or external Lean packages). The Lean package retains its inherited **Apache-2.0** license (`lean/LICENSE`, `lean/lakefile.toml`).

| Module | Public Decls | Theorems | Core Results | Axioms |
|---|---:|---:|---|---|
| `SilverPolytope/FieldQ.lean` | `127` | `95` | `OrderedCharZeroField`, quotient rationals `QRat`, finite sums | `⊆ {propext, Quot.sound}` |
| `SilverPolytope/OrderedFieldQ2.lean` | `63` | `39` | 2-adic descent irrationality of $\sqrt{2}$, ordered `ExtSqrt2` / `QSqrt2` | `⊆ {propext, Quot.sound}` |
| `SilverPolytope/SilverFarkasPolytope.lean` | `39` | `27` | Universal two-branch Farkas minimax, $\mathrm{CaB}_6$ optimum/volume/FCC window, Chebyshev incentre maximin, affine-bias dead-zone bisector | `⊆ {propext, Quot.sound}` |
| `SilverPolytope/PellSimplexHierarchy.lean` | `21` | `18` | Pell–Lucas square-triangular parity (`odd`/`even`), half-angle tangent identity, silver-ratio sandwich, combinatorial outer-edge preservation | `⊆ {propext, Quot.sound}` |
| `SilverPolytope/CrossPolytopeElasticSOS.lean` | `40` | `33` | All-$n$ Maxwell & $\nu_{100}$ denominator identities, block rigidity (`a`, `sigma`, `kappa`), scalar shear cancellation, all-$n$ integer elastic SOS relaxation | `⊆ {propext, Quot.sound}` |
| **Total (`SilverPolytope.lean` + `VerifyAxioms.lean`)** | **`290`** | **`212`** | **`0` `dsimp`, `0` `simp`, `0` signature `let`s** | **`0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`** |

### Kernel Verification Summary
- `lean/VerifyAxioms.lean` runs `#print axioms` on all `290` public declarations: `174` use no axioms, `96` use `[propext, Quot.sound]`, `13` use `[propext]`, and `7` use `[Quot.sound]`.
- **Conventions & scope precision:**
  - `CrossPolytopeElasticSOS.lean` defines `zeroModes n = n * (n - 1) / 2` (rotational modes, excluding rigid translations) and `selfStresses n = n * (n - 3) / 2`, whereas `src/exact_qsqrt2_oracle.py` includes the `n` rigid translations (`zero_modes = n + n * (n - 1) // 2` and `self_stresses = n * (n - 1) // 2`). Both satisfy `zeroModes - selfStresses = n`.
  - `shear_relaxation_C44_zero` verifies scalar cancellation `(x + (-x))^2 = 0` and `(x + sigma)^2 >= 0` on integers; the full periodic spring-tensor proof of $C_{44} = 0$ is in [`results/rigidity-nd/PROOF.md`](../../results/rigidity-nd/PROOF.md).
  - `stellar_split_preserves_outer_base_edge` is a combinatorial vertex-preservation lemma over an arbitrary type `T`; the corresponding Euclidean `max_diam` preservation is verified numerically in Arm B1 (`src/exact_qsqrt2_oracle.py`).

---

## 2. Exact $\mathbb{Q}(\sqrt{2})$ Oracle & $S_d$-Reduced Census (`src/exact_qsqrt2_oracle.py`)

Independently verifies (sharing zero code with Lean 4):
1. **Ordered $\mathbb{Q}(\sqrt{2})$ Farkas Duality & All-$n$ Elastic SOS:** Exact `Fraction`-backed `QSqrt2` verification across `6` test points (`x^* = (\sqrt{2}-1)/2` unique minimax), exact $\mathrm{CaB}_6$ volume polynomial $-\frac{41}{6} + 5\sqrt{2}$, FCC window identity $(-7+5\sqrt{2})(10+7\sqrt{2}) = \sqrt{2}$, and exact integer elastic SOS across $n \in \{3, 4, 8, 16, 64\}$ giving $C_{11}/C_{12} = (n-1)^2 \in \{4, 9, 49, 225, 3969\}$ and the $n = 2$ nontrivial flex `(1, -1)`.
2. **Pell–Lucas Parity Dichotomy (`max_r = 8`):** `9/9` odd indices $d_{2r+1} = p_{2r+1}^2$ match ordinary continued-fraction convergents $q_{2r+1}/q_{2r+2}$, and `8/8` even indices $d_{2r} = 2q_{2r}^2$ match Pell–Lucas half-convergents $p_{2r}/p_{2r+1}$, including all four witnesses `(1, 1/2)`, `(8, 3/7)`, `(49, 5/12)`, `(288, 17/41)`.
3. **Dihedral Angle-Halving Law ($d \in \{3, 4, 8, 16, 64\}$, $L = 0..4$):** `5/5` exact $\mathbb{Q}(\sqrt{2})$ half-angle & silver-sandwich checks, plus floating-point verification of $r_{\mathrm{base}}^{(L)}(d) = \frac{1}{\sqrt{2(d-1)d}} \tan(\arccos(1/d)/2^{L+1})$ to `max_abs_err = 5.5511e-17 <= 1e-16` (`max_diam_drift = 1.1102e-16`).
4. **$S_d$ Symmetry-Reduced Stellar Census (Brute-Force Cross-Checked at $d=3, L=3$, `64` Cells to `<= 1e-15`):**

| $d$ | $L$ | Classes | Total Cells | Incentre `min_r` | Centroid `min_r` | `min_r` Gain | Inc `min/max` | Cen `min/max` | Honest `mean_r` (Cen/Inc) | `max_diam` (Both) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3` | `3` | `5` | `64` | `0.01771287` | `0.00637577` | `2.7782x` | `0.795972` | `0.164485` | `1.266557x` | `1.000000` |
| `4` | `3` | `5` | `125` | `0.01322354` | `0.00316152` | `4.1827x` | `0.784577` | `0.104759` | `1.400561x` | `1.000000` |
| `8` | `3` | `5` | `729` | `0.00657356` | `0.00051439` | `12.7794x` | `0.767958` | `0.032223` | `1.759160x` | `1.000000` |
| `16` | `3` | `5` | `4,913` | `0.00327909` | `0.00007418` | `44.2060x` | `0.759853` | `0.009039` | `2.076415x` | `1.000000` |
| `64` | `2` | `2` | `4,225` | `0.00194542` | `0.00008433` | `23.0698x` | `0.887323` | `0.029401` | `1.449489x` | `1.000000` |
| **`64`** | **`3`** | **`5`** | **`274,625`** | **`0.00081855`** | **`0.00000130`** | **`630.9049x`** | **`0.753862`** | **`0.000620`** | **`2.427465x`** | **`1.000000`** |

---

## 3. Rate-Normalized Quantization Proxy Benchmark (`src/silver_rvq_bench.py`, `FALSIFIED` under proxy)

Every arm's standalone single-matrix bits-per-weight (`bpw`) counts all payload bits, FP8 E4M3 micro-scales, sub-simplex indices, selectors, FP32 global scales, **and** the `512` FP32 column scaling factors `d_star` (`32 / 128 = 0.25` bpw) for every $D^*$ arm (no LayerNorm/RMSNorm fusion is assumed; non-$D^*$ arms incur `0.0` column-factor bpw). Because the primary methods span `4.2510–4.8125` bpw (and `4.5625` without $D^*$) and the low-rate methods span `1.3755–1.9605` bpw rather than sharing an identical bit budget, `net_sqnr_db` is a **rate-normalized SQNR proxy** adjusted to the reference rate (`4.50` bpw primary, `1.40625` bpw low-rate) via an assumed high-rate linear slope of $20 \log_{10}(2) \approx 6.0206\text{ dB/bit}$. At the primary rates, Silver-Incenter RVQ loses to $D^* + U_{64} + \mathrm{BW}_{16}^{\mathrm{int}}$ and $D^* + U_{64} + \mathrm{NVFP4}$ by `6.5–9.5` dB even in raw SQNR; at the low rates, `d_star_u64_silver_incenter_s1l3` (`1.6567` bpw) beats `d_star_u64_sign1bit_s1l0` (`1.3755` bpw) in raw SQNR (`+0.16` to `+0.37` dB) and loses only on the `6.0206` dB/bit rate-normalized proxy, so the low-rate falsification verdict is scoped specifically to that proxy assumption.

| Quantizer Arm | Total `bpw` | `bulk_gaussian` Raw / Proxy (dB) | `dual_outlier` Raw / Proxy (dB) | `l2_gate_proj_heavy_spike` Raw / Proxy (dB) |
|---|---:|---:|---:|---:|
| `id_nvfp4_g16` (no $D^*$) | `4.5625` | `20.44 / 20.06` | `18.17 / 17.80` | `29.03 / 28.66` |
| `u64_nvfp4_g16` (no $D^*$) | `4.5625` | `20.30 / 19.93` | `17.24 / 16.86` | `28.36 / 27.98` |
| `d_star_id_nvfp4_g16` | `4.8125` | `20.80 / 18.92` | `24.48 / 22.60` | `33.68 / 31.80` |
| `d_star_u64_nvfp4_g16` | `4.8125` | `20.96 / 19.08` | `24.50 / 22.62` | `32.02 / 30.14` |
| `d_star_id_bw16_g16` | `4.8125` | `21.91 / 20.03` | `23.23 / 21.35` | `28.13 / 26.25` |
| **`d_star_u64_bw16_g16`** | **`4.8125`** | **`22.39 / 20.51`** | **`26.30 / 24.41`** | **`34.99 / 33.11`** |
| `d_star_id_silver_incenter_rvq_s3l4` | `4.7515` | `11.18 / 9.66` | `4.35 / 2.84` | `1.64 / 0.13` |
| **`d_star_u64_silver_incenter_rvq_s3l4`** | **`4.7515`** | **`13.25 / 11.74`** | **`16.91 / 15.39`** | **`25.50 / 23.99`** |
| `d_star_u64_silver_centroid_rvq_s3l4` | `4.7515` | `13.39 / 11.88` | `17.03 / 15.52` | `25.54 / 24.03` |
| `d_star_id_silver_vtxinc_rvq_s3l4` | `4.7998` | `11.55 / 9.74` | `11.64 / 9.83` | `22.25 / 20.45` |
| `d_star_u64_silver_incenter_d16x4_s2l2` | `4.2510` | `10.83 / 12.33` | `14.19 / 15.69` | `22.17 / 23.67` |
| `ctrl_d_star_u64_wrong_inv` (negative control) | `4.8125` | `-0.13 / -2.02` | `2.29 / 0.41` | `5.22 / 3.33` |
| *Low-rate (`ref=1.40625`)* `d_star_u64_sign1bit_s1l0` | `1.3755` | `4.80 / 4.99` | `7.68 / 7.87` | `16.03 / 16.22` |
| *Low-rate* `d_star_u64_silver_incenter_s1l3` | `1.6567` | `4.96 / 3.45` | `7.92 / 6.41` | `16.40 / 14.89` |
| *Low-rate* `d_star_u64_silver_centroid_s1l3` | `1.6567` | `5.16 / 3.65` | `8.22 / 6.71` | `16.85 / 15.34` |
| *Low-rate* `d_star_u64_ternary_g64` | `1.9605` | `7.68 / 4.35` | `10.95 / 7.62` | `16.99 / 13.66` |

### Why $d = 64$ Silver-Incenter RVQ Fails for $L_2$ Weight Compression
1. **Unsplit-outer-edge diameter ceiling:** After $L = 3..4$ stellar insertions in $d = 64$, $60+$ outer simplex edges remain unsplit, preventing $L_2$ diameter contraction (`max_diam = 1.0` on the unit-edge $(d+1)$-D embedding `I_{d+1}/\sqrt{2}`, corresponding to $\sqrt{2}$ on the orthant cross-polytope simplex `I_d` used in Arm B2).
2. **Chebyshev maximin $\ne$ mean-square distortion (`2.427x` mean-inradius tradeoff):** Optimizing worst-case cell inradius shrinks mean inradius; at identical bit budgets (`4.7515` bpw and `1.6567` bpw), on seed `20261203`, `Silver-Centroid-RVQ` matched or beat `Silver-Incenter-RVQ` on `3/3` regimes (`+0.04..+0.14` dB and `+0.19..+0.44` dB); the margin comes from one seed per regime.
3. **Rate overhead vs. lattice shaping:** Spending `1.0` bpw per residual orthant sign mask plus `L * log2(d)` stellar split indices underperforms $\mathrm{BW}_{16}^{\mathrm{int}}$ Voronoi shaping by `-8.78` to `-9.12` dB on the rate-normalized proxy (`-9.14` to `-9.49` dB raw at `4.7515` vs `4.8125` bpw).

---

## Reproduction

### Lean `4.36.0` (from `studies/silver_polytope/lean/`)
```bash
lake build -R
lake env lean -DwarningAsError=true SilverPolytope.lean VerifyAxioms.lean
lake env leanchecker --fresh SilverPolytope
lake env lean VerifyAxioms.lean
```

### Python Oracle, Benchmark, and Test Suite (from `studies/silver_polytope/`)
```bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B tests/test_silver_polytope.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B src/exact_qsqrt2_oracle.py | diff -u results/oracle_results.json -
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B src/silver_rvq_bench.py | diff -u results/rvq_bench_results.json -
```

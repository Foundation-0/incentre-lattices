# Exact $\mathbb{Q}(\sqrt{d})$ Square-Packing Audit, Strict-Stabbing Rack Transfer, and Krzyż Abel-Integral Verification

Tight unit-square packings over quadratic number fields sit right on the boundary where floating-point verification loses meaning. In IEEE-754 binary64, zero-tolerance evaluation falsely rejects every valid quadratic-field packing we tested ($s(5)$, $s(10)$, Göbel's $17$-square upper bound, and both the $6$-tilt and $8$-tilt witnesses for $s(18) = (7 + \sqrt{7})/2$) through $-2.22 \times 10^{-16}$ to $-4.44 \times 10^{-16}$ rounding artefacts; conversely, adding a conventional $10^{-12}$ tolerance silently accepts a uniformly contracted $s(18)$ configuration ($5 \times 10^{-13}$ smaller) that carries $24$ genuine pairwise overlaps and $12$ wall extrusions in exact $\mathbb{Q}(\sqrt{7})$ arithmetic. Once a packing proof depends on tangent contact and exact inequality splitting, only an algebraic oracle can separate a genuine geometric obstruction from numerical noise.

This study is a strictly add-only, zero-shared-code exact audit of two proof artefacts in [`Mira-Cult/math`](https://github.com/Mira-Cult/math) (inspected at commit `9df191a96a9261c83a5e0744c937f5730636dde4`, code under MIT and notes under CC BY 4.0): the $s(18) = (7 + \sqrt{7})/2$ unit-square packing proof in `notes/geometry/unit-square-packing-18/`, and the weighted Abel-integral / Laguerre extremal numerical constants in `notes/analysis/krzyz/code/`. Alongside the audit, it tests whether the continuous-angle strict-stabbing rack and $D_4$-orbit decomposition operator transfers cleanly to adjacent square-packing geometries over $\mathbb{Q}(\sqrt{2})$.

## Audit Verdicts & Scope Accounting

Everything below is audited from first principles with zero code shared with `Mira-Cult/math`, using independent exact arithmetic in pure Python (`fractions.Fraction` and arbitrary-precision integers), standalone ISO C11 (checked `__int128` quadratic-field arithmetic plus fixed $512$-bit signed integers, zero `-lm`), and Pure-`Init` Lean `4.36.0` (zero Mathlib, zero axioms).

| Target | Verdict | Independent Evidence | Caveats & Minor Defects Found |
| :--- | :--- | :--- | :--- |
| `unit-square-packing-18`: $6$-tilt & $8$-tilt witnesses at $s(18)=(7+\sqrt{7})/2$ | **Verified exact** | Both packings pass exact $\mathbb{Q}(\sqrt{7})$ unit-norm, wall-containment, and SAT separation in Python, C11 (`-O2` + ASan/UBSan), and Lean `4.36.0` (`rfl`). | Contracting side length by $10^{-6}$ produces $12$ wall failures and $24$ pair overlaps ($6$-tilt); contracting by $5 \times 10^{-13}$ fails exact $\mathbb{Q}(\sqrt{7})$ while passing `1e-12` binary64. |
| `unit-square-packing-18`: $21$-point rack & $187$-orbit / $428$-terminal cover | **Verified sound** (structural audit) | Continuous-angle strict stabbing confirmed ($35$ rational tangent intervals, max depth $6$); all $\binom{21}{18} = 1330$ subsets partition into exact $187$ $D_4$-orbits (`{8: 147, 4: 37, 2: 3}`); all $6$ surviving orbits, stabilizer involutions, and `wall_pair_terminal` chord algebra verified. | (1) The $21$-point rack is a **strict stabbing (hitting) set**, not an independent set: $48/210$ mark pairs lie at Euclidean distance $< 1$ (min $d^2 = 7328395625390401/15625000000000000$, $d \approx 0.68485$). Injection $18 \hookrightarrow 21$ holds because each open tile maps to its unique nearest interior mark. (2) `proof.md` line 51 credits stabilizer-involution reflection to orbit `82` (`g=(1,0,0)`) while omitting that orbit `92` (`g=(0,0,1)`, `A=[1,2]`) uses the same pairing in `verify_residual_masks.py` (the code is sound; the prose omits orbit `92`). (3) Helper scripts `six_tilt18.py` and `check_stabs.py` use bare `assert`s without an `-O` guard, so `python3 -O` skips their checks (the main `verify_*.py` entry points do guard against `-O`). (4) Scope limit: the full ~12-minute C++ `428`-region branch-and-bound replay was not re-executed here; our independent audit covers the exact constructions, rack geometry, orbit/tree cover, stabilizer involutions, `int64_t` overflow headroom, and terminal-guard algebra. |
| `notes/analysis/krzyz/code/`: contour constants, Laguerre extremals, & Abel convolution | **Verified sound & zero-float** | All $6$ upstream scripts use exact integers/`Fraction` in every bound (zero bare `assert`s; `float(` occurs only in a diagnostic print at `slope_bound.py:41`). Independently verified Laguerre extremals $e a_{kn} = \frac{(-1)^{k-1}2}{k} L_{k-1}^{(1)}(2)$ for $k=1..12$ (ODE + direct $\exp(2w/(1+w))$ Taylor expansion), $Q_*(\pi/2) = 1 + \pi/2$, `contour_constants` margin $1/100$ on a tighter $10^{14}$ grid, and `abel_bound` residual **`7859829047010`** at index **`41677`** via an independent $2^{80}$-radix convolution and direct $O(N)$ dot product. | Minor hardening note: `slope_bound.py:48,86` and `crossing_bound.py:49` truncate positive `Fraction` values via `int(q)` rather than `q.numerator // q.denominator`; safe there because every argument is strictly positive, though exact floor division avoids sign ambiguity if reused. |

## Cross-Geometry Transfer & IEEE-754 Wilkinson-Tube Probe

The structural mechanism behind the $s(18)$ lower bound is not specific to $\mathbb{Q}(\sqrt{7})$: any candidate side cap $L$ admits a finite $D_4$-symmetric hitting set $R \subset (0, L)^2$ such that every strictly shrunken open unit square of arbitrary orientation $\theta \in [0, \pi/4]$ contains at least one point of $R$. Testing this exact rational-tangent slab operator across smaller and adjacent square packings gives:

| Geometry | Field / Exact Side | Rack Marks | Close Mark Pairs ($d < 1$) | Strict Stabbing Intervals / Depth | Subset / $D_4$-Orbit Reduction |
| :--- | :--- | :---: | :---: | :---: | :--- |
| $s(2) = s(3)$ | $\mathbb{Q}$, $s = 2$ | $1$ (`L = 1.999`) | $0/0$ | $74$ rows, depth $10$ | Trivial ($1 < 2$) |
| $s(5)$ | $\mathbb{Q}(\sqrt{2})$, $2 + 1/\sqrt{2}$ | $4$ (`L = 2.706`) | $6/6$ | $167$ rows, depth $11$ | Trivial ($4 < 5$) |
| $s(10)$ | $\mathbb{Q}(\sqrt{2})$, $3 + 1/\sqrt{2}$ | $13$ (`L = 3.70711`) | $28/78$ | $8$ rows, depth $3$ | $\binom{13}{10} = 286 \to 48$ orbits (`{8: 25, 4: 20, 2: 3}`) |
| Göbel $17$-square cavity | $\mathbb{Q}(\sqrt{2})$, $4 + 1/\sqrt{2}$ | — | — | Exact upper bound only ($s(17) \approx 4.6756 < 4 + 1/\sqrt{2}$) | Verified exact non-overlapping packing (`16` tight walls, `28` tight pairs) |
| $s(18)$ ($6$-tilt & $8$-tilt) | $\mathbb{Q}(\sqrt{7})$, $(7 + \sqrt{7})/2$ | $21$ (`L = 4.822876`) | $48/210$ | $35$ rows, depth $6$ | $\binom{21}{18} = 1330 \to 187$ orbits (`{8: 147, 4: 37, 2: 3}`) |

Both exact $s(18)$ constructions inject via nearest-interior-mark mapping into the same $D_4$ orbit of the $21$-point rack (canonical mask `2030575`, min-canonical orbit index `182`, corresponding to `chartrows` orbit `53`).

The binary64 comparison lives in `python/ieee754_wilkinson_probe.py`, kept strictly separate from the zero-float oracle:

- At zero tolerance, binary64 rejects every tight quadratic-field witness: $4/4$ tight pairs fail at $s(5)$ (`-2.22e-16`), $4/12$ at $s(10)$ (`-2.22e-16`), $3/28$ on Göbel's $17$-square upper bound (`-4.44e-16`), $7/24$ on $s(18)$ $6$-tilt (`-4.44e-16`), and $8/26$ on $s(18)$ $8$-tilt (`-4.44e-16`).
- At tolerance `1e-12`, binary64 passes `s18_6tilt` uniformly contracted by $5 \times 10^{-13}$ (worst binary64 gap `-4.996e-13`), whereas exact $\mathbb{Q}(\sqrt{7})$ flags $12$ wall extrusions and $24$ pairwise overlaps.

## Contents

- `python/qsqrt_packing_audit.py` — Zero-float, zero-bare-`assert` Python verifier covering $\mathbb{Q}(\sqrt{d})$ packings, rational-tangent strict-stabbing sweeps, $D_4$-orbit and stabilizer-involution checks, Krzyż Laguerre extremals, `contour_constants` margin $1/100$, and $2^{80}$-radix `abel_bound` convolution.
- `python/ieee754_wilkinson_probe.py` — Isolated IEEE-754 binary64 false-rejection and false-acceptance diagnostic (zero bare `assert`s).
- `c/qsqrt_packing_audit.c` — Zero-dependency ISO C11 implementation (checked `__int128` quadratic-field arithmetic + fixed $512$-bit signed integers, zero `-lm`, zero heap allocation) matching `python/qsqrt_packing_audit.py --c-parity` byte-for-byte.
- `lean/QSqrt7PackingCerts.lean` & `lean/VerifyAxioms.lean` — Pure-`Init` Lean `4.36.0` formalisation (`27` theorems, zero Mathlib, zero `sorry`, zero axioms): universal `ZSqrt.isPos` sign exclusivity, universal rational-tangent `wall_pair_terminal` inequality ($0 < p/q < 5/12$), $s(18)$ minimal polynomial and Cauchy–Schwarz identity, exact kernel-reduced (`rfl`) packing certificates for $s(5)$, $s(10)$, and $s(18)$ ($6$-tilt and $8$-tilt) plus negative controls, $48$ close pairs in the $21$-point rack, and Krzyż contour margin / Laguerre ODE certificates. Compiled and checked with `leanchecker --fresh` in GitHub Actions CI (`.github/workflows/verify-square-packing-qsqrt7-audit.yml`).
- `tests/test_qsqrt_packing_mutations.py` — $20$ strict, non-vacuous mutation tests (zero bare `assert`s) exercising corrupted sign predicates, side contractions, orientation-norm breaks, rack mark removal, wrong stabilizer generators, tangent-threshold violation above $5/12$, and corrupted Krzyż Laguerre/contour/Abel bounds.
- `SHA256SUMS` — Manifest of all files in this study directory.

## Independent Reproduction

Run from `studies/square_packing_qsqrt7_audit/`:

```bash
# 1. Exact Python audit across all 3 isolated modes + 5-way parity against ISO C11 (-O2 and ASan/UBSan)
cc -std=c11 -O2 -Wall -Wextra -Werror c/qsqrt_packing_audit.c -o /tmp/qsqrt_o2
cc -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror c/qsqrt_packing_audit.c -o /tmp/qsqrt_san

python3 -I -B python/qsqrt_packing_audit.py --c-parity | sha256sum
python3 -I -O -B python/qsqrt_packing_audit.py --c-parity | sha256sum
python3 -I -B -W error python/qsqrt_packing_audit.py --c-parity | sha256sum
/tmp/qsqrt_o2 | sha256sum
/tmp/qsqrt_san | sha256sum
# All 5 digests equal 667159b533b084cf2bc0b92f9f629b1280146f04c58c8d423c830d51bfcda3bb

# 2. Full audit (including Krzyz Abel convolution), IEEE-754 probe, and 20-mutation suite
python3 -I -B python/qsqrt_packing_audit.py
python3 -I -B python/ieee754_wilkinson_probe.py
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags tests/test_qsqrt_packing_mutations.py
done

# 3. Pure-Init Lean 4.36.0 kernel & axiom verification
(cd lean && lake build && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh QSqrt7PackingCerts && lake env leanchecker --fresh VerifyAxioms)

# 4. File integrity manifest
sha256sum -c SHA256SUMS
```

## Prior-Art Attribution

- [`Mira-Cult/math`](https://github.com/Mira-Cult/math) (`9df191a96a9261c83a5e0744c937f5730636dde4`): `notes/geometry/unit-square-packing-18/` and `notes/analysis/krzyz/` (Lean source under MIT License; mathematical notes and figures under CC BY 4.0).
- Classical optimal and upper-bound constructions for $n \in \{2, 3, 5, 10, 17, 18\}$: Erdős & Graham (1975), Göbel (1979), Friedman (2009), and the $s(18) = (7 + \sqrt{7})/2$ lower-bound construction audited above.

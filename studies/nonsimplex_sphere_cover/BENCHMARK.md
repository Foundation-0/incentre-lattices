# SmolLM2 spherical quantization

**NEW-COMPUTATION · MIXED.** The cover reduces the worst within-cell
diameter. With a signed-axis decoder it increases the 99.9th percentile
of weight reconstruction error relative to nearest-axis encoding in both
dimensions. Cache KL falls on this prompt. The root shells beat both
single-stage encoders on weight MSE at the same total rate.

## Cell diameter and decoder error

The [C encoder](src/antipodal_quant.c) emits a sign and an index without
a lookup table. For the [four-dimensional fan](REPORT.md) it tries each
omitted coordinate $k$ and both choices of its sign. All other signs
follow the input. For each adjacent pair of rays $(w,b_k)$ or $(b_k,p_k)$
it solves the two equations at $k$ and another coordinate $j$, checks
nonnegative coefficients and picks the larger remaining residual.
Ties use the first match. Numerical branch tests allow $64$ double epsilons
times the input block's 1-norm. The diameter proof concerns the exact
partition. The benchmark checks interior points of all 768 ordered cones
and stops if any input lacks a match.

For $m=8$ choose the four-block of larger norm, taking the first in a tie.
If two unit inputs share a cell, write $a,b$ for their selected block
norms. Their negative dot product is at most
$Cab+\sqrt{(1-a^2)(1-b^2)}\le(1+C)/2$ by the arithmetic–geometric mean
and $a^2,b^2\ge1/2$. Thus $C_4=C$ and $C_8=(1+C)/2$ suffice. Here
$C=(1-\tau^2)/(2+2\tau^2)$ and $\tau=1292/5473$.

| $m$ | Cover diameter bound | Axis diameter | Simplex diameter | Root diameter | Cover decoder error bound | Axis decoder error |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 1.701302 | 1.732051 | 1.825742 | 1.414214 | 1.120939 | 1.000000 |
| 8 | 1.856668 | 1.870829 | 1.897367 | 1.414214 | 1.214195 | 1.137055 |

Bounds round up. The first three diameters are $\sqrt{2+2C_m}$,
$2\sqrt{1-1/m}$ and $\sqrt{2+2m/(m+2)}$. For the decoder, every generator
in the four-block cell has signed winning coordinate at least
$(1-\tau)/\sqrt{4(1+\tau^2)}$ times its length, by substitution. The
triangle inequality extends this to the cone. The resulting chord error
bound is $\sqrt{2-2(1-\tau)/\sqrt{m(1+\tau^2)}}$. Nearest-axis decoding
has error at most $\sqrt{2-2/\sqrt m}$ and maximizes cosine among these
same reconstructions pointwise. Refinement subdivides cells, so the first
stage diameter bound still holds.

For $D_4$ and $E_8$, the nearest unit root has dot product at least
$1/\sqrt2$ with every unit input. To see this, sort the absolute entries
as $a_1\ge\cdots\ge a_m$. Scale so every unnormalized root score is
at most one. Then $a_1+a_2\le1$ and in dimension eight the even-sign half
roots also imply $\sum a_i-2a_8\le2$. In gap variables $d_i=a_i-a_{i+1}$
with $a_{m+1}=0$, these inequalities have rows $(1,2,\ldots,2)$
and, in eight dimensions, $(1,2,3,4,5,6,7,6)$. Vertices have at most two
positive gaps. Single gaps give $\sum a_i^2\le1$. For a two-gap vertex
both rows bind, so the first index is in $\{1,2,3\}$ and the second in
$\{5,6,7,8\}$. Substitution gives respective row maxima $1,7/8,8/9$ of
the squared norm. Convexity gives the bound throughout. The resulting
caps have diameter $\sqrt2$, attained in the closure at $e_1,e_2$ for
the root $e_1+e_2$. The Gaussian comparison uses only the universal
diameter bound of two.

## Measurements at three bits per scalar

The first four metrics pool 5,308,416 real weight entries. Cosine and
unit chord error are per block, MSE per original scalar with decoded
norm. The maximum is the observed reconstruction error. KL in nats
compares the original and reconstructed causal attention distributions,
averaged over all selected layers, heads and query positions.

| $m$ | Encoder | Mean cosine | MSE | p99.9 | Maximum | Projection KL | Cache KL |
|---:|---|---:|---:|---:|---:|---:|---:|
| 4 | axis | 0.78818 | 0.01539 | 0.96045 | 0.99590 | 0.49786 | 0.76841 |
| 4 | cover | 0.78258 | 0.01577 | 1.06166 | 1.11678 | 0.47178 | 0.73853 |
| 4 | axis2 | 0.92286 | 0.00593 | 0.71978 | 0.76899 | 0.18449 | 0.26236 |
| 4 | cover2 | 0.92110 | 0.00604 | 0.76289 | 0.82307 | 0.17337 | 0.26507 |
| 4 | simplex | 0.69317 | 0.02332 | 1.17629 | 1.22111 | 0.95333 | 1.05220 |
| 4 | D4 | 0.89404 | 0.00822 | 0.72497 | 0.76101 | 0.28722 | 0.49549 |
| 4 | gaussian | 0.72118 | 0.02152 | 1.24613 | 1.29044 | 0.76413 | 0.94747 |
| 8 | axis | 0.66528 | 0.02468 | 1.05581 | 1.11384 | 0.92723 | 1.10131 |
| 8 | cover | 0.65431 | 0.02546 | 1.14641 | 1.20370 | 1.06397 | 1.03151 |
| 8 | axis2 | 0.81737 | 0.01331 | 0.88522 | 0.97283 | 0.43498 | 0.46059 |
| 8 | cover2 | 0.80901 | 0.01390 | 0.94742 | 1.06084 | 0.44769 | 0.45441 |
| 8 | simplex | 0.57948 | 0.03181 | 1.20895 | 1.28553 | 1.28720 | 1.42985 |
| 8 | E8 | 0.85030 | 0.01138 | 0.68288 | 0.73049 | 0.28446 | 0.58396 |
| 8 | gaussian | 0.61909 | 0.02916 | 1.21505 | 1.31617 | 1.71185 | 1.23253 |

[The receipt](benchmark.json) also gives separate key and value metrics,
attention output MSE and a lower-rate comparison with 8-bit norms
(2.75 bits per scalar in dimension four, 1.5 in eight). At those lower
rates the cover again loses on weight MSE and improves cache KL.

## Protocol

The [offline driver](bench_smollm2_sphere.py) reads the pinned
[SmolLM2-135M snapshot](https://huggingface.co/HuggingFaceTB/SmolLM2-135M/tree/93efa2f097d58c2a74874c7e644dbc9b0cee75a2)
one tensor at a time. A NumPy prefill runs all 30 layers on the first
128 tokens of the embedded English prompt without special tokens. It
expands BF16 weights to FP32 and computes attention scores, softmax and
value mixing in FP64. Layers 0, 14 and 29 supply full query, key, value,
output and MLP down projections, plus post-RoPE keys and values from
three KV heads. Blocks follow contiguous segments of the final dimension.

Projection KL recomputes queries and keys from compressed matrices at
the original layer input. Cache KL holds queries fixed and compresses
the stored keys. Values affect the pre-output-projection attention MSE.
Output and down projections contribute to reconstruction metrics only.
All tests use the same original activations. One prompt and three
layers do not establish end-to-end language quality.

Four consecutive direction indices of radix $K$ use
$\lceil\log_2(K^4)\rceil$ bits. The remaining bits of the four-block
budget go to unsigned floating norms with five exponent bits, bias 15,
subnormals and nearest-even rounding. Earlier blocks receive any spare
bits, as specified by `packet_widths`. Each run packs and decodes the
actual bitstream. Shared deterministic codebooks incur no per-vector
charge. The regular simplex, full 24/240-root shells and a single draw of
$2m$ normalized Gaussian vectors (seed $2026+m$) use maximum dot product.
The Gaussian test is a random-codebook baseline. No codebook is trained.

The `2` suffix denotes an optional second pass on the orthogonal residual.
It costs another full direction index and keeps the original norm. The
decoder uses a fixed 4:3 unit blend only when cosine improves and repeats
the first index otherwise. Thus even the skip case pays for both indices.

## Offline replay

Set `SMOLLM2_DIR` to the local snapshot containing `model.safetensors`,
`config.json` and `tokenizer.json`. The script verifies all three hashes.
The measurement used Linux, Python 3.12, NumPy 2.5.5 and tokenizers 0.23.3.
Floating results can vary across numerical libraries.

```sh
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
mkdir -p build
cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic -fPIC -shared \
  src/antipodal_quant.c -lm -o build/quant.so
python3 -I -B bench_smollm2_sphere.py > build/replay.json
cmp benchmark.json build/replay.json
```

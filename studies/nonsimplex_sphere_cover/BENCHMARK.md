# SmolLM2 spherical quantization

## Packed KV cache over 30 layers

**`sampled` WIN against the centered axis and raw cover, on one slice.** This is an observation on one contiguous 512-token WikiText-2 slice of one model, with one codebook seed and no interval or margin fixed before the run. On 512 next-token predictions,
the centered Hadamard crown lowers perplexity and logit KL at both rates
compared with either control. Its three-layer cache KL falls by 39.9% at
2.25 bits per scalar and 50.6% at 3 bits against the centered axis. The raw
crown has the highest perplexity of any trial at either rate.

**OBSTRUCTION to preserving language quality.** Uncompressed perplexity is
15.50. Even the best compressed results are 156.00 at 2.25 bits
(GT cube) and 71.21 at 3 bits (GT $D_4$). With centered Hadamard at
3 bits, the crown beats $D_4$ on local attention output MSE (0.06887
versus 0.07719) yet loses on end-to-end perplexity and logit KL.
It beats $E_8$ on those two end-to-end metrics. With GT at 3 bits,
$E_8$ has better top-1 agreement than the crown. Local errors alone
do not rank these codecs reliably.

Top-1 counts matches out of 512. The two rightmost columns time C11
encoding and decoding in ns per scalar. Cache KL, cache output MSE
and projection KL come from the separate three-layer diagnostic.

### 2.25 bits per scalar

| Method | PPL | Logit KL | Top-1 | Cache KL | Output MSE | Projection KL | Encode | Decode |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `raw_axis8` | 704.06 | 3.6434 | 84 | 0.78440 | 0.12207 | 0.49740 | 3.68 | 2.19 |
| `raw_cover` | 774.24 | 3.8315 | 80 | 0.75778 | 0.12221 | 0.48347 | 24.97 | 2.34 |
| `raw_oct_crown16` | 4477.47 | 5.6219 | 57 | 0.79491 | 0.11751 | 0.92565 | 4.23 | 2.11 |
| `chad64_axis8` | 782.58 | 3.8597 | 91 | 0.69376 | 0.11861 | 0.72342 | 5.13 | 3.78 |
| `chad64_cube16` | 258.97 | 2.7348 | 135 | 0.43296 | 0.08134 | 0.52306 | 6.54 | 4.28 |
| `chad64_parity16` | 284.51 | 2.8816 | 129 | 0.43859 | 0.08218 | 0.61403 | 6.42 | 4.19 |
| `chad64_oct_crown16` | 284.71 | 2.9100 | 140 | 0.41726 | 0.08208 | 0.47177 | 6.42 | 4.21 |
| `gt_thorp192_axis8` | 526.38 | 3.5045 | 108 | 0.54474 | 0.10658 | 0.79818 | 5.88 | 4.43 |
| `gt_thorp192_cube16` | 156.00 | 2.2790 | 155 | 0.36158 | 0.07526 | 0.37911 | 6.06 | 3.99 |
| `gt_thorp192_parity16` | 226.74 | 2.6194 | 145 | 0.35979 | 0.06887 | 0.34311 | 6.23 | 4.08 |
| `gt_thorp192_oct_crown16` | 249.03 | 2.6595 | 148 | 0.40156 | 0.07492 | 0.30845 | 6.77 | 4.45 |

### 3 bits per scalar

| Method | PPL | Logit KL | Top-1 | Cache KL | Output MSE | Projection KL | Encode | Decode |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `raw_axis8` | 493.88 | 3.3680 | 111 | 0.76841 | 0.12425 | 0.49786 | 3.85 | 2.35 |
| `raw_cover` | 538.90 | 3.4670 | 99 | 0.73853 | 0.12294 | 0.47178 | 26.79 | 2.63 |
| `raw_oct_crown16` | 2509.68 | 4.9189 | 63 | 0.79708 | 0.11899 | 0.94280 | 4.73 | 2.49 |
| `chad64_axis8` | 982.35 | 4.0271 | 94 | 0.68407 | 0.11704 | 0.70994 | 5.94 | 4.53 |
| `chad64_cube16` | 232.42 | 2.6444 | 154 | 0.43044 | 0.07871 | 0.45147 | 6.89 | 4.53 |
| `chad64_parity16` | 178.83 | 2.4300 | 130 | 0.36899 | 0.07001 | 0.52182 | 6.26 | 4.20 |
| `chad64_oct_crown16` | 195.74 | 2.5061 | 153 | 0.33769 | 0.06887 | 0.41735 | 6.40 | 4.31 |
| `chad64_D4_24` | 91.72 | 1.6797 | 185 | 0.31007 | 0.07719 | 0.26890 | 7.66 | 5.90 |
| `chad64_E8_240` | 214.13 | 2.5788 | 139 | 0.39706 | 0.07545 | 0.39130 | 7.69 | 4.92 |
| `gt_thorp192_axis8` | 603.90 | 3.6205 | 94 | 0.53395 | 0.10361 | 0.83945 | 5.44 | 4.11 |
| `gt_thorp192_cube16` | 119.92 | 1.9770 | 178 | 0.39099 | 0.08545 | 0.37379 | 6.22 | 4.21 |
| `gt_thorp192_parity16` | 165.96 | 2.3144 | 158 | 0.33159 | 0.06482 | 0.32193 | 6.90 | 4.66 |
| `gt_thorp192_oct_crown16` | 187.71 | 2.4976 | 147 | 0.42331 | 0.07716 | 0.27731 | 6.77 | 4.54 |
| `gt_thorp192_D4_24` | 71.21 | 1.4632 | 227 | 0.24226 | 0.05132 | 0.25533 | 8.47 | 6.61 |
| `gt_thorp192_E8_240` | 217.48 | 2.5480 | 163 | 0.33651 | 0.06532 | 0.40997 | 8.57 | 5.36 |

### What was measured

On the [pinned SmolLM2-135M snapshot](https://huggingface.co/HuggingFaceTB/SmolLM2-135M/tree/93efa2f097d58c2a74874c7e644dbc9b0cee75a2)
the [driver](bench_smollm2_sphere.py) runs 30-layer causal prefill on
a single contiguous [WikiText-2 raw test](https://huggingface.co/datasets/Salesforce/wikitext/tree/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1)
slice. It concatenates the first 64 text rows with no inserted characters,
takes the first 513 tokens without special tokens and scores 512 next-token
predictions. Each trial starts from the same input embeddings. At every
layer, post-RoPE keys and values pass through the packed C codec before
attention, including the current token. Later layers consume the resulting
hidden states. Queries, model weights, residuals and MLPs remain uncompressed.
The final RMSNorm and tied embedding head produce 49,152 logits per token.
Weights expand from BF16 to FP32. Attention and log-softmax use FP64.

PPL is the exponential of mean next-token negative log likelihood. Logit
KL uses the full softmax distributions, in nats from the uncompressed model
to the trial, averaged over positions. Top-1 counts matches to that model's
argmax. The one short passage limits generalization. [The receipt](benchmark.json)
records the input hashes, prediction count, matched top-1 counts, every
trial and its local attention errors under `evaluation`.

The three-layer diagnostic instead uses the original 128-token prompt,
the uncompressed layer inputs and layers 0, 14 and 29. Cache KL and output
MSE isolate K and V round trips with the original queries. Projection KL
and output MSE isolate round trips on Q, K and V weight matrices, in
consecutive chunks of 192 input channels with the indicated transform
and no activation bias. Output MSE precedes the attention output matrix.
Only the cache trial propagates errors through the 30-layer language test.

### Centering and byte costs

SmolLM2 has no learned attention bias. The centered trials subtract a
fixed FP32 vector of 192 means per layer separately for post-RoPE keys
(`k_bias`) and values, and add it back at decode. Those vectors come
from the uncompressed 128-token diagnostic prompt. Its local measurements
therefore use in-sample centering. All means are frozen before reading
any evaluation activations. This adds **zero per-token bits** and costs
**46,080 bytes** per model if retained, shared across requests. Charging
that entire table to just one 512-token request adds 0.0625 bits per
cached scalar. Raw trials skip both centering and rotation.

`chad64` applies the normalized Sylvester transform within each head.
`gt_thorp192` also mixes the three heads with the orthogonal matrix
$\frac13\left(\begin{smallmatrix}2&2&-1\\2&-1&2\\-1&2&2\end{smallmatrix}\right)$.
Both transforms are self-inverse and need no per-head scale. No wrapping,
outlier exceptions or moving averages are used.

| Direction | Scalars | Direction bits | Norm bits at 2.25 | Norm bits at 3.0 |
|---|---:|---:|---:|---:|
| Signed axis or split cover | 4 | 3 | 6 | 9 |
| Cube, parity or crown | 4 | 4 | 5 | 8 |
| $D_4$ | 4 | 5 | — | 7 |
| $E_8$ | 8 | 8 | — | 16 |

The [C11 codec](src/antipodal_quant.c) stores direction fields followed by
Euclidean norms, low bits first. Norms use five exponent bits, bias 15,
subnormals and round-to-nearest-even. The nibble formats pack two direction
indices per byte, earlier block in the low nibble. A 192-scalar K or V row
occupies exactly 54 or 72 bytes. The 24 roots of $D_4$ need more than a
nibble, leaving too few bits for an E5 norm in a nine-bit block.
Over 512 tokens and 30 layers the two payload sizes correspond to
1,658,880 or 2,211,840 bytes for both K and V. These are serialized payloads.
The driver temporarily decodes each layer to FP32 to run attention.

A nibble supplies one sign bit per coordinate. `cube16` uses magnitudes
$1/2$. At even sign parity `parity16` uses the normalized vector
$(1+t,1+t,1-t,1-t)$ at $t=\sqrt5-2$, swapping halves at odd parity.
For `oct_crown16` the even magnitudes are
$(1-1/\sqrt2,a,1/\sqrt2,a)$ with $a=\sqrt{(\sqrt2-1)/2}$, again swapping
halves at odd parity. At each parity the optimal signs agree with the
input or flip the coordinate of least weighted magnitude. Comparing these
two scores gives a nearest direction without scanning all 16 vectors.
These codebooks use their own nearest-direction cells. The signed-axis
cover diameter certificate does not bound their reconstruction errors.

### Timing and memory

On a single CPU thread (Intel Core i9-11900H, GCC 16.2.1, `-O3`),
each timed call processes 128 layer-14 key rows, including transforms,
bit packing or unpacking and the Python-to-C call. Allocation, calibration
and model evaluation are excluded. Each run discards one warm-up and
takes the median of eleven calls. The tables give medians across the
three isolated replays, with maximum Linux peak RSS **571,356 KiB**.
Timing and memory are written to stderr to keep the JSON deterministic.

## Legacy signed-axis and reconstruction controls

The split cover reduces the worst within-cell diameter. With a signed-axis
decoder it increases the 99.9th percentile of weight reconstruction error
relative to nearest-axis encoding in both dimensions. Cache KL falls on
the diagnostic prompt. The root shells beat both single-stage encoders
on weight MSE at the same total rate. These controls retain the original
$\tau=1292/5473$ encoder for compatibility.

### Cell diameter and decoder error

The [C encoder](src/antipodal_quant.c) emits a sign and an index without
a lookup table. For the [four-dimensional fan](REPORT.md) it tries each
omitted coordinate $k$ and both choices of its sign. All other signs
follow the input. For each adjacent pair of rays $(w,b_k)$ or $(b_k,p_k)$
it solves the two equations at $k$ and another coordinate $j$, checks
nonnegative coefficients and picks the larger remaining residual.
Ties use the first match. Numerical branch tests allow $64$ double epsilons
times the input block's 1-norm. The diameter proof concerns the exact
partition. Both `make check` (`verify_exact_q.py --check-codec build/quant.so`
and `build/quant_san`) and the manual benchmark check interior points of all 768
ordered cones (in $m=4$ and both $m=8$ halves) and stop if any input lacks a
match or returns an unexpected label.

For $m=8$ choose the four-block of larger norm, taking the first in a tie.
If two unit inputs share a cell, write $a,b$ for their selected block
norms. Their negative dot product is at most
$Cab+\sqrt{(1-a^2)(1-b^2)}\le(1+C)/2$ by the arithmetic–geometric mean
and $a^2,b^2\ge1/2$. Thus $C_4=C$ and $C_8=(1+C)/2$ suffice. Here
$C=(1-\tau^2)/(2+2\tau^2)=28284465/63245986$ at $\tau=1292/5473$, directly
certified under `"codec"` in [the exact receipt](certificate.json).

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

### Measurements at three bits per scalar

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

The top-level `results` in [the receipt](benchmark.json) also give
separate key and value metrics, attention output MSE and a lower-rate comparison with 8-bit norms
(2.75 bits per scalar in dimension four, 1.5 in eight). At those lower
rates the cover again loses on weight MSE and improves cache KL.

### Protocol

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

Set `SMOLLM2_DIR` to the local model snapshot containing `model.safetensors`,
`config.json` and `tokenizer.json`. Set `WIKITEXT_TEST` to the pinned
`test-00000-of-00001.parquet` above if it is outside the default Hugging
Face hub cache under `HF_HOME`. The script verifies all four hashes. The
measurements used Linux, Python 3.12.16, NumPy 2.5.5, tokenizers 0.23.3
and PyArrow 26.0.1. Floating results can vary across numerical libraries.

Run `make benchmark` from this directory, optionally setting `ML_PY` to
that interpreter. The target builds the shared library and compares three
isolated replays against the committed benchmark and rank receipts. All
inputs are local. The benchmark stores no model weights or test text.

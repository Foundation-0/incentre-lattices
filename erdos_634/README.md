# Double-angle tilings of an isosceles triangle

A triangle of sides $4788,4788,5320$ splits into **14,896** congruent triangles of sides $81,19,90$. The same construction works at every larger integral scale for this tile.

**Written result.** For coprime $0<u<v<2u$ put $b=v^2-u^2$. The tile has sides $(u^2,b,uv)$. The target has legs $gub$ and base $gvb$. A sufficient condition for a dissection into $bg^2$ copies is

$$
\boxed{g\ge v+2\left\lceil\frac{u}{v-u}\right\rceil .}
$$

The [proof](PROOF.md) uses three stacks of the same strip, a parallelogram and a single scaled tile. The bound is sharp for the layout defined there. For arbitrary dissections [a separate argument](SEAMS.md) gives a residue condition on two tile orientations and a linear lower bound on T-junctions, with an exact constant for the local edge matching problem.

![The five regions of the 70,70,105 triangle and the full dissection into 245 tiles](layout.svg)

The diagram shows $(u,v,g)=(2,3,7)$ with a common vertical stretch by $3/\sqrt7$. The three stacks occupy the blue, green and gold regions. The parallelogram is red and the scaled tile is violet.

| $u,v$ | Tile | $g$ | Target | Count |
|---|---|---:|---|---:|
| 2, 3 | 4, 5, 6 | 7 | 70, 70, 105 | 245 |
| 3, 4 | 9, 7, 12 | 10 | 210, 210, 280 | 700 |
| 4, 7 | 16, 33, 28 | 11 | 1452, 1452, 2541 | 3,993 |
| 7, 10 | 49, 51, 70 | 16 | 5712, 5712, 8160 | 13,056 |
| 9, 10 | 81, 19, 90 | 28 | 4788, 4788, 5320 | 14,896 |

For every odd $w\ge5$, all counts $wt^2$ with $t\ge(3w-1)/2$ occur. Combining the construction with results of Paliy and Bonfioli gives $n^3$ for every composite $n$ other than twice a prime. The [cube argument](PROOF.md#cubes) makes no exclusion in that remaining class. The unrestricted first scale for each shape and the general classification in [Erdős problem 634](https://www.erdosproblems.com/634) remain open.

## What changes

* Laczkovich's classification and [Beeson's isosceles study](https://arxiv.org/abs/1206.1974) place the angle relation $\gamma=2\alpha$ in the problem. [Beeson and Zhang](https://arxiv.org/abs/2604.01314) address rationality. The construction needs no classification theorem. The prime question has separate answers from [Beeson and Roşu](https://arxiv.org/abs/2607.23453v4) and [Bonfioli](https://github.com/ElVec1o/erdos634_primes_and_N200). In particular 7, 11 and 19 are excluded, and $13=2^2+3^2$ occurs.
* Bryce Herdt's grids and examples appear in Beeson's paper. [Bonfioli's parametrisation](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_primes_and_N200.tex#L688-L825) requires $b^3v^2>u^8$. His [supplement](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v5_supplement.tex#L20-L82) gives the strip, extension by one, the exclusion through $m=\lceil u/(v-u)\rceil$ and Herdt's examples at $g=12$ for $(2,3)$ and $130$ for $(7,10)$. [Paliy](https://github.com/DenisUkranian/erdos-634-tilings/blob/d5f1ec7bed4e368297166d347e19590dc2bb9b24/research/2026-12-13/global/README.md) gives further small-scale obstructions and treats a different tile with the same count.
* [Cinna Davis's project](https://github.com/1337isnot1337/solved-conjectures/tree/830dca49cbc4ed0c1908702b8ac194e28962661e/results/erdos-634-double-angle) already refutes [Bonfioli's proposed exclusion](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L596-L600) for $g\le2v$. It supplies $g=2v-\lfloor(v-u)^2/v\rfloor$ for $b>uv$. I retained the oblique directions and boundary cancellation. Requiring a width $bc-a^2$ to be nonnegative in that layout fails already at $(4,5)$. Using the strips inside the triangle removes this width condition. At $v=2u-1$ the sufficient scale here is $v+4$, so $g/v$ tends to 1.

## Census comparison

[The table](census.tsv) gives 200 distinct counts through one million, from 14,896 to 997,228. I intersected the theorem with Bonfioli's [v6 undecided list](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/data/census/undecided_6.0.txt), removing counts through 400 and entries of [his v8.1 update](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/data/TABLE_v8.1.tsv). The finite loop stops once $(2u+1)(u+1)^2>10^6$, since $b\ge2u+1$ and $g\ge u+1$.

All 200 also had residual status in a separate replay of [Paliy's 13 December census](https://github.com/DenisUkranian/erdos-634-tilings/blob/d5f1ec7bed4e368297166d347e19590dc2bb9b24/research/2026-12-13/global/census.py) at $10^6$, using the final stage and matching the [published digest](https://github.com/DenisUkranian/erdos-634-tilings/blob/d5f1ec7bed4e368297166d347e19590dc2bb9b24/research/2026-12-13/global/census.txt). These comparisons establish no priority for individual integers. A count can occur with several shapes. For instance [Bonfioli's notch family](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L389-L405) already supplies 245 with a different tile.

## Exact replay

From this directory, using only the Python standard library, run

```sh
python3 -I -B verify.py | cmp - ERDOS_634_CERT.json
python3 -I -O -B verify.py | cmp - ERDOS_634_CERT.json
python3 -I -B -W error verify.py | cmp - ERDOS_634_CERT.json
```

* [Geometry](geometry.py) verifies each [layout](layout.py) by the integral Gram form, convex separation, containment and total determinant. It checks all 200 witnesses and 54 small instances. The [mutation tests](mutations.py) require 24 rejections including an equal-area substitution.
* [Independent expansion](independent.py) constructs its own strips in Cartesian coordinates over $\mathbb Q(\sqrt{4u^2-v^2})$. It chooses the other stack for the increment and solves the widths by modular inversion. It checks all three sides and cancellation on every line across 1,134,928 individual triangles, for all coprime pairs through $u=9$ at the bound and one above. The two computations compare the resulting shapes and counts. Their individual cuts may differ.
* [Arithmetic](arithmetic.py) checks 52,693 strip instances and 100 seam rates. The certificate counts each geometry case, paired expansion, mutation and arithmetic case once. Its SHA-256 covers the sorted compact JSON encoding of `payload` without a trailing newline. The finite checks support the written proofs. There is no formal proof or independent human review here.

To reproduce just the table from local copies of the two linked Bonfioli files, run

```sh
python3 -I -B census.py undecided_6.0.txt TABLE_v8.1.tsv | cmp - census.tsv
```

The script checks both input digests. The geometric verification uses the supplied table offline.

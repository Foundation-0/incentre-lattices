# Radon gaps, Eisenstein hulls and a four-point cut metric

At thirteen triangles the two hulls have areas 25 and 24. That is the first
place the proposed gap $2m-1$ fails. At seven triangles both formulas give
one, so the smallest example hides the error.

## One triangle for every arm length

Give the Y-star three straight arms of $2m$ cells each around a central
triangle. Give HalfHex three consecutive runs around a hexagon and one tip
cell. Both use $6m+1$ cells. Measure convex hull area in unit triangles.

| Family | Shoelace area | At $m=2$ |
| --- | --- | ---: |
| Y-star | $3m^2+6m+1$ | 25 |
| HalfHex | $3m^2+6m$ | 24 |

**Proven.** The two shoelace polynomials differ by exactly one for every
integer $m\ge1$. Lean computes the coefficients from affine vertex lists.
The Python proof of containment checks the two endpoints of each vertex
family against each directed hull edge. This suffices because the cross
product is affine in the family parameter. The comparison concerns these
two constructions only.

## The even case has a central frequency

For $S_{ij}=\sin(|i-j|\pi/k)$ write $\eta_k=\min_{1\le r<k}(-\lambda_r)$.
The two closest frequencies to $k/2$ tie when $k$ is odd. For even $k$ the
center itself is available.

**Verified.** Exact quadratic-field arithmetic gives the following spectra
at their minimizing frequencies.

| $k$ | Minimizers $r$ | $\eta_k$ | $\tfrac12\tan(\pi/k)$ |
| ---: | --- | --- | --- |
| 3 | 1, 2 | $\sqrt3/2$ | $\sqrt3/2$ |
| 4 | 2 | $\sqrt2-1$ | $1/2$ |
| 6 | 3 | $2-\sqrt3$ | $\sqrt3/6$ |

Extending the odd formula to even $k$ fails twice here. Squaring reduces
the two strict comparisons to $8<9$ and $144<147$. Lean checks the integer
witnesses and selected eigenvectors after clearing denominators. The full
finite spectra and Radon sums are computed in Python.

## Count the minus signs twice

**Proven.** A $4\times4$ grid over $\mathbb F_3^*$ cannot have row products
$(-1,1,1,1)$ and column products $(1,1,1,1)$. Multiplying by rows gives
$-1$. Multiplying the same sixteen entries by columns gives $1$.
The Lean proof encodes a minus sign as a bit and multiplication as XOR.
Exhaustion of all 65,536 grids agrees.

For the normalized Hadamard matrix $H_4$ every row and column product is
positive. Its three nonconstant rows give balanced cuts of weight one.
Each pair of distinct columns differs in exactly two of those rows, so
$D_{ij}=2(1-\delta_{ij})$. This gives an isometric $\ell_1$ embedding.
For integer weights summing to zero, Lean proves
$\sum_{i,j}a_i a_j D_{ij}=-2\sum_i a_i^2\le0$.
A modular trace argument requiring $p\nmid d$ stops at $p=d=3$.
The three cuts still work.

## Replay

From this directory, with the Python standard library and Lean v4.36.0 installed,

```sh
python3 -I -B run_all_verifiers.py
cd lean
lake build
lake env leanchecker --fresh RadonEisensteinL1
lake env lean VerifyAxioms.lean
```

The certificate [RADON_EISENSTEIN_L1_CERT.json](RADON_EISENSTEIN_L1_CERT.json)
records source hashes and **10,833 checks**. The same command with `-O` or
`-W error` reproduces its bytes.

| Verifier | Checks | Coverage |
| --- | ---: | --- |
| [Spectra](spectral_gap.py) | 6,492 | Radon sums and spectra at 3, 4, 6, polynomial identities through 60, window positions through 200 |
| [Hulls](eisenstein_bifurcation.py) | 4,130 | Symbolic coefficients and containment, hulls and contact graphs through $m=200$, odd chord graphs through 199 |
| [Cuts](finite_l1_braid.py) | 211 | Sign grids, the three cuts and zero-sum integer samples |

The proofs import only `Init` and local modules. [VerifyAxioms.lean](lean/VerifyAxioms.lean)
reports no axiom dependencies for all 50 study theorems and 35 arithmetic helpers.

The spectral and lattice questions draw on [mgpai22/math](https://github.com/mgpai22/math).
The sign instance comes from [mgpai22/pvsnp](https://github.com/mgpai22/pvsnp)
and the cut certificate follows the approach in
[1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures).
This is an independent recheck. I make no priority claim.

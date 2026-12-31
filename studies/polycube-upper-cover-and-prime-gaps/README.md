# Polycube upper cover and prime gaps

Ahraz Arifuddin

At 119 cells, all three quotients are prime. At 143 cells the third quotient is
49. That square gives a witness even though both sizes are 23 modulo 24.

I checked two arithmetic questions from mgpai22/math,
[upper-spectrum](https://github.com/mgpai22/math/tree/main/math-sprint/results/upper-spectrum)
and [missing-119](https://github.com/mgpai22/math/tree/main/math-sprint/results/missing-119).
Write $m=6(V-n)$ for hull volume $V$ and cell count $n$. The proofs concern the
integer parameters in those constructions. The geometric steps connecting them
to face-connected cells and convex hull volume remain outside this formalization.

## Upper cover

Set $T=m+9(n+2)$ and $e=\lfloor n/12\rfloor$. The inclusive window is

$$
L=6(e+1)^2(n-8e-10)+3n+18,\qquad
H=\prod_{i=8}^{10}\left\lfloor\frac{n+i}{3}\right\rfloor.
$$

`upper_cover` proves $L\le H$ and supplies `HasParameters n T` for every
integer in the window for **all** $n\ge143$. The witness consists of three
arms summing to $n-1$ and an allowed gap $d$ with
$T+d=(a+3)(b+3)(c+3)$. `nonempty` gives both endpoints explicitly.
`onset68` checks the single window $[4110,16250]$ at 68.
`balanced_top` covers gaps through $b+3$ for balanced arms from $n=9$.

A fixed band of modulus $B=b+3$ can miss only targets with $B$ dividing
$T+1$ or $T+2$. All failing even moduli divide the same neighbor. The Lean
proof bounds their common multiple and fills the remaining blocks near the
top individually. `Rows.lean` contains one polynomial certificate for each
$n=r+24t$, $143\le r\le166$, $t\ge0$. Run `python3 -I -B generate.py`
to regenerate it. Lean checks the coefficients and inequalities.

The standalone verifier sweeps band endpoints and uses the exact least common
multiple of active even moduli until it exceeds both neighbors. Otherwise it
tests the two candidate progressions against all active bands, including the
top two gaps. It reads no Lean files.

| Cells | Integer pairs covered | Gaps |
|---|---:|---:|
| 143 | 88,174 | 0 |
| 144–511 | 436,986,638 | 0 |
| 512–1,024 | 6,287,250,930 | 0 |

## Excess 16

`Exceptional n` requires prime integers $(p,q,r)=((n+3)/2,(n+5)/4,(n+4)/3)$.
`obstruction` rules out all five parameter families in `Prime.lean` in that
case. For $n\ge12$, `exceptional_bounds` forces $n\ge119$ and
$n\equiv23\pmod{24}$. `first_two` excludes every other size below 839.

| Cells | Quotients | Result |
|---|---|---|
| 119 | 61, 31, 41 | No parameters. The excluded candidate volume is $365/3$. |
| 143 | 73, 37, 49 | $143+4=3\cdot7^2$ gives parameters at $437/3$. |
| 839 | 421, 211, 281 | No parameters. |

Python checks both directions for every size from 12 through 100,000 by
comparing a prime sieve with direct factor searches. The certificate lists
all 49 exceptions. The converse beyond that sweep is outside the Lean claim.

## Reproduce

Use Lean 4.36.0 (only `Init`) and Python 3.9+ (standard library).
Run from this directory with `leanchecker` on the executable path.

```sh
lake build
lake build VerifyAxioms
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh Polycube
lake env leanchecker --fresh VerifyAxioms
python3 -I -B verify_polycube_upper_cover_prime_gaps.py
python3 -I -O -B verify_polycube_upper_cover_prime_gaps.py
python3 -I -B -W error verify_polycube_upper_cover_prime_gaps.py
sha256sum -c SHA256SUMS
```

All 92 named theorems have empty axiom lists. Each Python run recomputes
823,743 checks and compares the JSON byte for byte. Use `--write` to
regenerate the certificate.

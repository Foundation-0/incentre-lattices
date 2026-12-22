# Cubic Gram envelope duality: the square incentre network on the lower arc

A trace-one positive semidefinite 3x3 matrix S has a moment pair (E, F) = (e_2(S), det S). With r = sqrt(1 - 3E) and D3 = det(3S - I) = 27F - 9E + 2, every S satisfies

    |D3| <= 2 r^3,        equivalently   max(0, 1 - 3r^2 - 2r^3) <= 27F <= 1 - 3r^2 + 2r^3.

Put tau = D3 / (2 r^3). The two cubic arcs meet at the cusp S = I/3 (r = 0):

| Arc | tau | Spectrum | Delta4 = 2(s2 - s3) |
|---|---|---|---|
| upper | +1 | s1 > s2 = s3 | 0 |
| lower | -1 | s1 = s2 > s3 | 2r |

This study records where three exact families sit on that envelope.

| Object | Position | Exact values |
|---|---|---|
| Regular heptagon cone (height 1), the weighted all-omega >= 3 construction | upper arc, tau = +1 | S = diag(1/4, 1/4, 1/2), (E, F) = (5/16, 1/32), r = 1/4, D3 = 1/32 |
| `IncentreSq` conductance family, S_k = (5/3)^k | lower arc, tau = -1, for every k | r_k = (S_k + 1)/(8 S_k + 5) decreasing to 1/8, D3 = -2 r_k^3 increasing to -1/256, Delta4 = 2 r_k tending to 1/4 |
| `Q_rect(a)`, (gh, gv, gd) = (3 - a^2, 3a^2 - 1, a^2 + 1), 1 <= a^2 <= 3 | strict D3 > 0 interior for a^2 > 1 | D3 = (2a^2+1)(a^2+2)(a^2-1)^4 / (a^4+4a^2+1)^3, Delta4 = 2(a^2-1)/(a^4+4a^2+1) |
| `K_{1,4}` (a^2 = 1, gh = gv = gd = 1/4) | the cusp | D3 = Delta4 = 0, S = I/3 |

The square incentre network flows along the exact lower arc, polar to the upper arc where the heptagon cone sits. At a fixed E the two arcs differ only in the sign of D3 (F differs by 4 r^3 / 27); at E = 5/16 the heptagon has F = 1/32 and the mirror lower-arc point has F = 25/864.

Honest scope. The checker verifies the algebra and the exact rational table. It does not re-derive that the iterated square incentre construction produces the conductance family above, and it does not re-derive the all-omega >= 3 weighted heptagon join. Both are inputs, stated in `REPORT.md` with their origin. Nothing here is peer reviewed.

Related public work: the envelope is the subject of [Foundation-0/continuum PR #96](https://github.com/Foundation-0/continuum/pull/96); the heptagon cone is in [Foundation-0/math0 PR #314](https://github.com/Foundation-0/math0/pull/314).

## Files

| File | Role |
|---|---|
| `REPORT.md` | Statements, short proofs, scope and open points |
| `verify_incentre_cubic_duality.py` | Exact checker: standard library only, `fractions.Fraction`, no floats, no bare `assert`, 14 tamper controls |

## Reproduce

```bash
cd studies/cubic-gram-envelope-duality
python3 -I -B verify_incentre_cubic_duality.py
python3 -I -O -B verify_incentre_cubic_duality.py
python3 -I -B -W error verify_incentre_cubic_duality.py
```

All three modes exit 0 with empty stderr and byte-identical stdout (SHA-256 `9784d61f61d44ea01f62a7e9895229616ecce78e7ef2c20ea3ef24c019d6755c`). The last line is `all 1315 checks passed (14 tamper controls rejected)`.

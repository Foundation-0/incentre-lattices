# The square incentre network on the lower cubic arc of the Gram moment envelope

## 1. The envelope

Let S be a real symmetric positive semidefinite 3x3 matrix with trace 1 and eigenvalues s1 >= s2 >= s3 >= 0. Write

- E = e_2(S) = s1 s2 + s1 s3 + s2 s3, F = det S = s1 s2 s3,
- r^2 = 1 - 3E, D3 = det(3S - I) = 27F - 9E + 2,
- Delta4 = 2 (s2 - s3).

Let u_i = 3 s_i - 1. Then sum u_i = 0, sum u_i^2 = 6 r^2 and D3 = u_1 u_2 u_3. For a cubic t^3 + p t + q with roots u_i, the discriminant is -4p^3 - 27 q^2 = prod (u_i - u_j)^2. Here p = -3 r^2 and q = -D3, so

    4 r^6 - D3^2 = 27 prod_{i<j} (s_i - s_j)^2 >= 0.        (1)

This is the cubic envelope |D3| <= 2 r^3, and it is the content of the sharp bounds on 27F given as the trace-one Gram moment envelope in [Foundation-0/continuum PR #96](https://github.com/Foundation-0/continuum/pull/96). Equality in (1) holds exactly when two eigenvalues coincide. Using D3 = 27F - (9E - 2) and 9E - 2 = 1 - 3 r^2, the equality locus is 27F = 1 - 3 r^2 + sgn(D3) 2 r^3. Define tau = D3 / (2 r^3) for r > 0.

- Upper arc, tau = +1: u = (2r, -r, -r), so s = (1/3 + 2r/3, 1/3 - r/3, 1/3 - r/3). The top eigenvalue is simple, s1 > s2 = s3, and Delta4 = 0.
- Lower arc, tau = -1: u = (r, r, -2r), so s = (1/3 + r/3, 1/3 + r/3, 1/3 - 2r/3). The bottom eigenvalue is simple, s1 = s2 > s3, and Delta4 = 2r.
- At fixed r both arcs have the same E = (1 - r^2)/3, D3 = +2r^3 versus -2r^3, and F_upper - F_lower = 4 r^3 / 27.
- Both arcs start at the cusp S = I/3 (r = 0), where D3 = Delta4 = 0.

The lower arc ends at F = 0 when r = 1/2.

## 2. The 4-terminal square network

Take four terminals around a square. Sides (0,1) and (2,3) have conductance gh, sides (0,3) and (1,2) have gv, and the diagonals (0,2), (1,3) have gd. The three vectors

    A = (1,1,-1,-1)/2,  B = (1,-1,1,-1)/2,  C = (1,-1,-1,1)/2

are exact eigenvectors of the Laplacian, with eigenvalues

    lambda_A = 2(gv + gd),  lambda_B = 2(gh + gv),  lambda_C = 2(gh + gd).

Set S = L^+ / tr L^+ on span(A, B, C), so the eigenvalues of S are proportional to 1/lambda. Then Delta4 = 2(s2 - s3) equals the top gap of the three cut sums 2(s_i + s_j). The checker confirms the eigenvector equations and this cut-sum form exactly for every network it uses.

### 2.1 `K_{1,4}`, the apex

gh = gv = gd = 1/4 gives equal lambda, so S = I/3, D3 = 0, Delta4 = 0. This is the cusp of the envelope.

### 2.2 `IncentreSq`, the lower arc

Let S_k = (5/3)^k and take gh = gv = (3 S_k + 2)/4, gd = S_k/4, k = 0, 1, 2, ... Then lambda_A = lambda_C = 2 S_k + 1 and lambda_B = 3 S_k + 2 > lambda_A. The two equal inverse eigenvalues are therefore the larger ones, so s1 = s2 > s3 and the network sits on the lower arc for every k. Solving s3 = 1/3 - 2r/3 gives

    r_k = (S_k + 1) / (8 S_k + 5),   D3 = -2 r_k^3,   Delta4 = 2 r_k.

Since r_k - 1/8 = 3 / (8 (8 S_k + 5)) > 0, the sequence r_k decreases strictly to 1/8, D3 increases strictly to -1/256 and Delta4 decreases to 1/4. The limit conductances are 3 : 3 : 1, with s = (3/8, 3/8, 1/4), (E, F) = (21/64, 9/256).

| k | r_k | D3 | Delta4 |
|---|---|---|---|
| 0 | 2/13 | -16/2197 | 4/13 |
| 1 | 8/55 | -1024/166375 | 16/55 |
| 2 | 34/245 | -78608/14706125 | 68/245 |
| limit | 1/8 | -1/256 | 1/4 |

### 2.3 `Q_rect(a)`, the D3 > 0 interior

Take (gh, gv, gd) = (3 - a^2, 3 a^2 - 1, a^2 + 1) for 1 <= a^2 <= 3. With N = a^4 + 4 a^2 + 1 the spectrum is

    s = (a^2 (a^2 + 1), 2 a^2, a^2 + 1) / N.

Then 3 s_i - 1 are (2a^2+1)(a^2-1)/N, -(a^2-1)^2/N and -(a^2-1)(a^2+2)/N, so

    D3 = (2a^2 + 1)(a^2 + 2)(a^2 - 1)^4 / N^3,   Delta4 = 2 (a^2 - 1) / N.

Both are strictly positive for a^2 > 1 and vanish at a^2 = 1, which is `K_{1,4}`. Since D3 > 0 and equality in (1) would need two equal eigenvalues, which fails for a^2 > 1, the curve stays strictly inside the envelope on the D3 > 0 side. It is a one-parameter curve from the cusp, not a sweep of the whole interior. For example at a^2 = 3 the spectrum is (6, 3, 2)/11 and tau^2 = 1225/2197.

## 3. The heptagon cone on the upper arc

Take the seven rows (cos th_j, sin th_j, 1), th_j = 2 pi j / 7. The power sums sum_j zeta^{k j} for k = 1, 2 equal 1 + zeta + ... + zeta^6 = 0, so the cross terms and sum cos(2 th), sum sin(2 th) vanish. Hence X^T X = diag(7/2, 7/2, 7) and S = diag(1/4, 1/4, 1/2). The spectrum has a repeated bottom pair, so this is the upper arc with r = 1/4, D3 = 1/32 = 2 r^3, (E, F) = (5/16, 1/32) and Delta4 = 0. With height sqrt(t) the spectrum is (t, 1/2, 1/2)/(1 + t), which is the upper arc for t > 1/2, the lower arc for t < 1/2 and the cusp at t = 1/2.

The relevant range for the nonnegative-Gram cone is t >= cos(pi/7) > 1/2, so every doubly nonnegative heptagon cone lies on the upper arc. That range, and the fact that for every integer omega >= 3 there is an edge-weighted graph of clique number omega built from heptagon cones whose normalized Gram moment is exactly this point, are results of [Foundation-0/math0 PR #314](https://github.com/Foundation-0/math0/pull/314). This checker verifies the point (5/16, 1/32) and the height family. It does not re-derive the join or the clique number.

## 4. The duality

| | Upper arc (heptagon cone) | Lower arc (`IncentreSq`) |
|---|---|---|
| tau | +1 | -1 |
| Repeated eigenvalue pair | the two smaller | the two larger |
| Delta4 | 0 | 2r |
| Reference point | r = 1/4, F = 1/32 | r -> 1/8, D3 -> -1/256 |
| Mirror at E = 5/16 | F = 1/32 | F = 25/864 |

The two arcs are the two ways S can have a repeated eigenvalue: one dominant axis (prolate), or one depressed axis (oblate). The heptagon cone concentrates mass on one axis. The square incentre network depresses one cut mode, which is what makes Delta4 positive. `Q_rect(a)` interpolates from the cusp into the D3 > 0 interior and `K_{1,4}` is the point where both arcs begin.

## 5. What is and is not verified

Verified exactly by `verify_incentre_cubic_duality.py` (1315 checks, no floats):

- identity (1), D3 = prod(3 s_i - 1), and the arc classification on all 91 rational spectra with denominator 12;
- the Delta4 values on both arcs and the 4 r^3 / 27 gap, at four rational r;
- eigenvectors, spectra and invariants of every network above, `IncentreSq` for k = 0..8 against the closed form r_k, and `Q_rect` at 81 rational values of a^2 against the closed forms;
- the heptagon point and the height family;
- a hand-entered table of eight rows, each recomputed from its source data, and 14 tamper controls (altered table entries, wrong arc labels, a non-trace-one spectrum, perturbed conductances, a negative conductance) that must all be rejected.

Not verified here, and taken as inputs:

- that the iterated square incentre construction produces the conductance family in 2.2 (the checker verifies the algebra of that family);
- the weighted heptagon join for all omega >= 3 and the DNN range of the cone (from the math0 PR cited above);
- the statements about the envelope itself beyond the identity (1) are as in the continuum PR cited above, with no Lean formalisation in this study.

The decimal tendencies (r_k to 1/8) are exact limits of the closed forms. No claim of novelty is made: the envelope is classical symmetric-function algebra, and the observation is about where these specific families sit on it.

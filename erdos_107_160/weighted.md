# An explicit capacity for the circular cluster bound

**Proposition.** In the [arbitrary-slope theorem of the Cinna Davis project](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-szekeres-ordered-cluster-profiles/ARBITRARY-SLOPES.md)
one can take every integer $s\ge 2^{22}$. This is a sufficient cutoff. The argument does not establish the least one.

More precisely, set $T(i)=\sum_{v<i,\ v\ge0}\binom{s-1}{v}$ and $B=2^{s-1}$.
Take a planar set in general position with at most $s$ points in convex position. Partition it into consecutive, horizontally separated blocks, with distinct abscissae. In increasing abscissa order the orientation of every triple meeting multiple blocks must depend only on its three block indices. Suppose the representatives are in convex position. In each block with maximum cap and cup lengths $a,b$ require the size to be at most

$$
F(a,b)=\begin{cases}
\binom{a+b-2}{a-1}&a+b\le s,\\
T(a)+T(b)-B&a+b>s.
\end{cases}
$$

Then the entire set has at most $B$ points. The second local inequality is a hypothesis. The argument gives no decomposition for arbitrary planar sets.

## Inputs from the circular argument

I use §§1–3 of the linked proof and replace the limiting comparison in §4. In its circular model each ordinary centre splits the other centres in cyclic order starting just after itself into an initial and a final interval with weights $a,b$. Its mass is $F(a,b)$. An anchor has just one side of weight $h$ and mass $T(h)$. In every selected subset, each centre can contribute one or the weight of a side containing all other selected centres. Simultaneous contributions sum to at most $s$. The mixed orientations allow this expansion because the designated cap or cup has all other selected blocks on its supporting side.

By §§1–2 it suffices to consider $t$ ordinary centres with weights $l_i\le h_i$, deficits $d_i=s-l_i-h_i\ge0$, and anchors of weights at most $H=\lfloor s/2\rfloor+2$. The sum of anchor weights is at most $s-t$. For any integer cap $C$ on the anchor weights with $2C\ge s-t$, the anchor mass is at most
$T(C)+T(s-t-C)$, taking $T$ to be zero at nonpositive indices.
Indeed moving one unit from a smaller weight to a larger one below the cap never decreases this sum of masses, by symmetry and unimodality of row $s-1$.

## Averaging the deficit count

Put $M=\lfloor s/2\rfloor$, $q=s-2M$, $u=\lfloor\sqrt s\rfloor$, so $u\ge2048$. Equation (2) of §3 gives for all integers $j,D\ge0$,

$$
N_j(D)=\#\{i:d_i\le D,\ M-l_i\le j\}\le\min(t,2j+20D+12).
$$

Here the distance to $s/2$ in that equation is $j+q/2$. Near the middle of a binomial row, increasing the deficit by one reduces the mass by at least a fixed fraction. We can therefore average the bound over all deficit cutoffs. Take $p=17/32$ and give the nonnegative integer $D$ probability $(1-p)p^D$, so $\mathbb E D=17/15$. The averaged count is

$$
W_j=\mathbb E N_j(D)=\sum_{M-l_i\le j}p^{d_i}\le\min(t,2j+35),
$$

since $12+20(17/15)<35$. We use $K=36$, so $K+6<u/48$.

## A single row of Pascal's triangle

Write $R_j=\binom{s-2}{M-1-j}$, extended by zero beyond its support, and $P=R_0$. While $R_j>0$ the fractional drop is

$$
z_j=1-R_{j+1}/R_j=\frac{1+q+2j}{M+q+j}.
$$

It increases with $j$. For $0\le j\le 2u$,
$19(2j+1)/(10s)\le z_j\le4(j+1)/s$.
Thus for $0\le r\le 2u$,

$$
\exp\left(-\frac{2r(r+1)}{s(1-8/u)}\right)\le R_r/P
\le \exp(-19r^2/(10s)),
$$

by $-z/(1-z)\le\log(1-z)\le-z$. In particular
$R_{\lfloor u/4\rfloor+2}>3P/4$, $R_u>P/9$, and $R_{\lfloor11u/16\rfloor}>P/3$.
For the first bound use $R_r/P\ge1-\sum_{j<r}z_j$. For the other two the positive magnitudes of the lower exponents are at most $21/10$ and $1$, respectively, with $e<11/4$ and $e^{1/10}\le10/9$.

If $a\ge7u/5$ is integral, then

$$
T(M-a)=\sum_{j\ge a}(R_j+R_{j+1})\le uP/80.
$$

Indeed at $r=\lceil7u/5\rceil$ we have $z_r\ge5/u$ and $R_r\le e^{-7/2}P<P/32$ (the exponential series for $e^{7/2}$ through degree 7 sums to $66007/2048$). Sum the resulting geometric series.

Let $S$ be the ordinary mass. Every ordinary centre costs at most $R_{M-l_i}$. If $l_i-1\ge15s/32$, the better estimate

$$
\binom{s-2-d_i}{l_i-1}\le p^{d_i}R_{M-l_i}
$$

follows because removing one row at a time multiplies the coefficient by $1-(l_i-1)/n\le p$ at row $n\le s-2$.
The other centres have $j=M-l_i\ge s/32-2\ge s/33$. Throughout the support of the row, $z_v\ge(2v+1)/s$, so $R_j\le Pe^{-j^2/s}\le Pe^{-s/33^2}\le P/s$, the last step by $e^x\ge x^3/6$ and $s^2\ge6\cdot33^6$. Their total mass is at most $P$. Consequently

$$
S\le P+\sum_{j\ge0}W_j(R_j-R_{j+1})
\le KP+2\sum_{0\le j<\lceil t/2\rceil}R_j .
$$

The last step uses $W_j\le35+2\min(j+1,\lceil t/2\rceil)$. Also $2\sum_{j\ge0}R_j\le B/2+P$ by symmetry.

## When the number of ordinary centres is small

With cap $H$ the budget left from $B$ after paying the anchors is at least

$$
T(s-H)-T(s-H-t)\ge 2\sum_{j=3}^{t+2}R_j
$$

by Pascal's identity and monotonicity. Indeed the $r$-th term from the top, starting at $r=0$, is $R_{2-q+r}+R_{3-q+r}$. If $t\le u/4$ this covers $S\le tP$.
If $u/4<t<3u/2$, compare the last sum to the upper bound for $S$. Losing the first three terms costs at most $6P$. The indices from $\lceil t/2\rceil$ to $\min(t+2,u)$ include at least $u/8-2$ terms, each greater than $P/9$. Since $2(u/8-2)/9>K+6$, the budget suffices.

## When there are at least $3u/2$ ordinary centres

Put $L=\lceil u/16\rceil$. If all anchors have weight at most $M-L$, use this as cap. We have $2(M-L)\ge s-t$, with $t-q-L\ge7u/5$. The second term in the anchor bound therefore costs at most $uP/80$ by the tail estimate. The first costs at most $B/2-LP$, since $T(M)\le B/2$ and the last $L$ summands each exceed $P$. Adding $S\le B/2+(K+1)P$ suffices.

Otherwise fix an anchor of weight $h>M-L$. With cap $H$ the anchors cost at most $B/2+4P+uP/80$. To recover the difference, consider just the interval

$$
A=\lceil u/2\rceil\le j\le J=\lfloor11u/16\rfloor-3.
$$

Here $W_j\le j+u/4$. To see this, fix any $D\ge0$. From the centres counted by $N_j(D)$ discard those counted by $N_{L+D}(D)$, at most $2L+22D+12$ of them. At every remaining counted centre the larger weight $s-l_i-d_i$ exceeds both $s-h$ and $s/2$. Its side toward the anchor must therefore have weight $l_i$. By simultaneous expansion with the anchor that side contains at most $s-h-l_i\le j+L+1<t/2$ other ordinary centres.

List all ordinary centres clockwise from the anchor. Each remaining counted centre therefore lies at one end of the list with its anchor side including the interval back to that end. If none remain the count already holds. If only one end is occupied the farthest retained centre sees all others retained there on its anchor side. If both ends are occupied, take the farthest retained centre at each end. One must see the other on its anchor side, as otherwise their two larger weights could be taken together. That side runs through the anchor and contains every other retained centre. This is the two-end argument of §4. Restoring the discarded centres gives $N_j(D)\le j+3L+22D+14$. Averaging yields $W_j\le j+3L+39\le j+u/4$.

In the summation by parts for $S$ this saves at least $u/4$ in the coefficient of every drop from $A$ to $J$, compared with the untruncated majorant $2j+35$. Moreover

$$
R_A-R_{J+1}
\ge \frac P3\frac{19((J+1)^2-A^2)}{10s}
\ge \frac{2P}{15},
$$

using $u\ge2048$, $J+1\ge11u/16-3$, $A\le u/2+1$ and $s<(u+1)^2$.
Thus $S\le B/2+(K+1)P-uP/30$. The two masses sum to at most $B$ since $K+5<u/48=u/30-u/80$. This completes the effective comparison.

The accompanying [arithmetic check](weighted.py) tests the rational inequalities at $1/u=1/2048$, where the error bounds used here are largest. The proof of the counting and comparison steps is in the text.

## Small capacities and a heptagon consequence

For $3\le s\le9$ the same conclusion holds under the same geometric and local hypotheses. Here is the finite argument. Order every mixed triple by increasing abscissa when applying the uniformity assumption. A nonsingleton contributes two chain lengths at least two. If one side is empty, make it an anchor of the weight on its occupied side. Its mass can only increase, by $F(a,b)\le T(a)$ and symmetry. For a singleton use an anchor of weight one.

If an ordinary centre has $a+b\ge s+1$, restrict to each side together with the centre, making it an anchor of the corresponding weight. The total mass of the two restrictions is the old mass plus $B$. Feasibility is inherited, since a selection using the new anchor could have expanded on that side before restriction. In each restriction fewer ordinary centres remain. Thus a counterexample yields one in which every ordinary centre has two nonempty sides and $a+b\le s$. With at most two centres only anchors are needed, and $T(i)+T(j)\le T(i+j)$ for $i+j\le s$ by symmetry and unimodality.

For each remaining number $3\le r\le s$ of centres, [circle.py](circle.py) lists every anchor weight and every split of the $r-1$ cyclic successors into a nonempty prefix and suffix with both chain lengths at least two and sum at most $s$. A subset $I$ starts with slack $s-|I|$. Each assigned centre in $I$ subtracts the maximum permitted contribution minus one. This is the exact test because all expansions on a given subset can be made together. Any negative slack excludes that branch. Rotate a heaviest centre to position zero. Thereafter its mass bounds each unassigned mass, so we may stop as soon as even that upper bound leaves the total at most $B$. Options run in decreasing mass. The 28 searches visit 111,115 partial assignments in total and reach no excess.

### A hand proof at capacity six

After the same reductions, $B=32$ and the anchor masses for lengths one to four are $1,6,16,26$. With at least three centres the largest anchor length is at most four. An ordinary centre has mass at most six, with equality only at $(3,3)$. Every other ordinary mass is at most four. Anchors alone satisfy the bound by superadditivity.

* With an anchor of length four there are at most two ordinary centres. Each has length two towards the anchor, and hence has mass equal to its other length, at most four. If there is just one ordinary centre, additional anchors cost at most one. If there are two, neither can see the other on its side towards the anchor, since $4+2+1>6$. Their opposite lengths therefore sum to at most six by expanding the pair without the anchor.
* If the longest anchor has length three, there are at most three ordinary centres. With one or two, the total is at most $16+6+6$ or $16+1+12$ respectively. With three, every $(3,3)$ centre must see the anchor alone on its side towards it. Two such centres could therefore expand simultaneously with the third ordinary centre present, giving $3+3+1$. Thus the ordinary mass is at most $6+4+4$.
* Otherwise every centre has mass at most six. To exceed 32 requires six centres and at least five ordinary centres of type $(3,3)$. Restrict to five of these. In any triple, at most one vertex can see the other two on a common side, again by $3+3+1$. If a vertex sees three others on one side, retain it and those three in cyclic order. The middle of the three sees the original vertex together with at least one of its two neighbours, since a side is an interval starting in one of the two directions. This gives two agreeing vertices in a triple. Consequently all five splits are two against two. On three consecutive vertices the two outer ones now both agree, also impossible.

### Consequences

**In particular, 33 points force a convex heptagon if they admit such an ordered partition with convex representatives and at most 25 points per block.** No local chain hypothesis is needed in this statement. Indeed, assume there is no heptagon and set $s=6$. Sort $a\le b$ by reflection if necessary. For $a+b\le7$ the classical cup–cap bound suffices, including the matching formula at sum seven. At sum eight the pairs $(2,6),(3,5),(4,4)$ have classical bounds $6,15,20$, exactly $F$. At sum at least nine the smallest $F$ is 16 at $(3,6)$. This case follows from [Baek's theorem](https://doi.org/10.1016/j.ejc.2024.104085), with forbidden lengths 4 and 7 and polygon size 7, as stated in [Baek–Balko §2.1, equation (2)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/html/LIPIcs.SoCG.2025.13/LIPIcs.SoCG.2025.13.html#S2.E2). All other pairs have $F\ge25$.

There is another sufficient condition at $s=6$. Five or more blocks suffice regardless of block size. A side of chain length $a$ has at most $6-a$ representatives on it, by expanding just that chain and keeping the whole side. The two sides together contain at least four representatives, hence $a+b\le8$ for every nonsingleton block. The same calculation at four blocks leaves only $(3,6)$ and $(4,5)$ at sum nine. Accepting [Schroeder's computer-assisted Theorem 5.2](https://michaelschroeder.ai/research/ErdosSzekeres/erdos_szekeres_upper_bounds_v1.pdf) at forbidden sizes 5 and 6 removes the size cap for four blocks too. That additional input has not been replayed here.

The threshold 33 for the class with block sizes at most 25 is sharp. The certificate gives a 32-point instance with two blocks of 16, using the classical binary construction as in [the weighted-obstruction argument](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-szekeres-ordered-cluster-profiles/WEIGHTED-OBSTRUCTIONS.md). Use abscissae $0,\ldots,31$ and the listed ordinates. Each join in [lattices.py](lattices.py) puts every cross slope above both sets of internal slopes by translating the right set upwards by $(n+1)(1+\max y)$, with $n$ the combined length. Thus the final two blocks have uniform mixed orientations. The [circuit test](finite.md) counts 39,648 convex six-sets and no convex seven-set. Independently, for each pair of extremal abscissae the oracle computes longest chains of each turn sign by extending the last edge. The chains lie on opposite sides of their chord, so the maximum of their combined lengths minus two is precisely the largest convex subset size. Here it is six.

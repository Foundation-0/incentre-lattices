# How many blocks does a colour have to remember?

**Written proof for review.** For the least palette $h(N)$ giving every nonconstant four-term arithmetic progression in $[N]$ at least three colours, I obtain

$$
\log h(N)=O\!\left((\log N)^{13/14}\log\log N\right).
$$

The construction is existential. The finite tables could be recovered by exhaustive search. The [separate power maps](finite.md) are much easier to use.

I start from the [progression colouring](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/coloring/) and the later [symmetric-pair lemma](https://github.com/1337isnot1337/solved-conjectures/blob/c41a0102a8a2773ef101881db4fe7e5c50c23e9d/results/ruzsa-slow-bases/endpoint/coloring.md) in [Cinna Davis's project](https://itsdavis.com/). The latter gives an exponent of $997/1000$ for the bit count in its setting. Its integer digit argument applies to the symmetric case here. I use its dyadic grids, safe cuts and random orientations. The boundary labels also owe a debt to [Shi and Dong](https://arxiv.org/abs/2607.20752).

Three changes interact. Minimising the energy over safe cuts lets the cut index drop out of the ordered score. Sampling one set of thresholds for the whole vector preserves the *sum* of the energy gains. Leaving a one-unit margin lets us record each selected digit approximately, even when it is the inner pair that records it.

## One list on either side

For sufficiently large $m$ and $2\le K\le m$, assign to each vector $v\in\{0,\ldots,K-1\}^m$ a set $T(v)$ of $O(K\sqrt{m\log(2K)})$ coordinates. We can arrange that

$$
\sum_i(b_i-a_i)\ge2m
\quad\Longrightarrow\quad
b_i\ge a_i+2\quad\text{for some }i\in T(a)\cup T(b).
$$

Indeed put $U=[m]\times[K]$, $M=mK$, and $A_v=\{(i,j)\in U:j\le v_i\}$. Use left inputs $X=A_{a+\mathbf1}$ and right inputs $Y=U\setminus A_b$. It suffices to select a point outside both sets on at least one side whenever $|X|+|Y|\le M-m$. The sets may overlap.

Put $t=\lceil4\sqrt{m\log(2K)}\rceil$ with natural logarithms, and $\ell=8Kt$. For each size $0\le z\le M-m$ on each side independently, sample

$$
\left\lceil e^t\left(\frac M{M-z}\right)^\ell\right\rceil
$$

independent lists of $\ell$ uniform points of $U$ with replacement. Keep distinct indices for identical lists. Orient every edge between the two families independently and fairly.

Fix a left input of size $x\le M-m$. Among right lists of classes $y\le M-m-x$, the expected number contained in $X$ is at most

$$
2(M+1)e^t(1-1/K)^\ell \le e^{-6t},
$$

since $x/(M-y)\le1-m/M$ and $2(M+1)\le e^t$ eventually. The probability of at least $t$ such lists is at most $e^{-6t^2}$ by summing products over all $t$-subsets of indices. Given the right lists and fewer than $t$ such indices, each left list of class $x$ independently avoids $X$ and points towards every such index with probability at least $((M-x)/M)^\ell 2^{-t}$. Thus the probability that none succeeds is at most $\exp(-(e/2)^t)$. The same estimates apply with the sides exchanged. The union bound over at most $2K^m$ inputs tends to zero.

Fix a successful choice for each eligible input, using an empty list for ineligible sizes. If neither chosen list hits outside the union, each lies in the other input and the edge between them must point both ways. This proves the claim by collecting the first coordinates of both lists for $v$, using $A_{v+\mathbf1}$ on the left and $U\setminus A_v$ on the right.

## Affine digits

Let $n$ be a large integer. Use
$$
\lambda=\lceil\log_2 n\rceil,\quad m=n^{12}\lambda,\quad D=mn,\quad
q=1+6\cdot 2^{\lceil n/\lambda\rceil}.
$$
Write the numbers from $0$ to $q^D-1$ with $D$ base-$q$ digits. Translation by one gives the desired interval. First record the sum of squared digits. At every digit $x$ record

* $x\bmod 6$ and $\lfloor16x/q\rfloor$,
* $\lfloor\log_2(x+1)\rfloor\bmod 3$ and $\lfloor\log_2(q-x)\rfloor\bmod 3$.

Suppose the four terms use at most two colours. Either three positions have the same colour or there are two disjoint equal pairs. We check that the digits at the indicated positions are affine in the position index.

At the units place take the first pair of equal labels at positions $a<b$ (the first two of the triple, or the pair containing position zero). Put $s=b-a$ and $v=(x_b-x_a)/s$, an integer with $|sv|<q/16$. Modulo $q$ it agrees with the original step because $s$ is a unit. For a triple the third digit thus equals $x_a+(c-a)v$ as an integer, since both its difference from $x_a$ and $(c-a)v$ have absolute value below $q/2$. For two pairs $(a,b),(c,e)$ the second difference $x_e-x_c$ likewise equals $(e-c)v$. When the pairs are nested or interleaved, $c$ lies between $a$ and $b$, so $x_c$ is the ordinary interpolated digit.

For adjacent pairs a wrap between positions 1 and 2 remains possible. Reflect the digits in $q-1$ if needed to take $v>0$ in the wrap case. Reflection preserves the bounds on within-pair distances and exchanges the two boundary labels. Equality of the coarse bins is no longer needed. Then $r=q-x_1$ and $w=x_2+1$ are positive, $r+w=v+1$ and $\max(r,w)\in[v/2,v]$. One pair of recorded boundary distances is therefore $z,z+v$ with $2\le(z+v)/z\le3$. Their binary logarithm floors differ by one or two, a contradiction.

Subtract the indicated affine digits and divide by $q$. The common difference of the original progression minus $v$ is divisible by $q$, so the remaining positions are still affine with integer slope. Iteration proves the claim. The digit vector slope is nonzero. Its squared norm is the positive leading coefficient of the quadratic giving the sum of squared digits. Equal values at two distinct positions determine their sum. This excludes a triple and forces two disjoint pairs to be symmetric. We are left with digit vectors $X_0,X_1,X_2,X_3$ in arithmetic progression, with the two outer colours equal and the two inner colours equal.

## Finding the scale

At each power of two $L$ from 1 up to and including $2^{\lceil\log_2 q\rceil}$ record the following data. For a digit vector $X$ choose the first $k\in\{0,\ldots,n-1\}$ minimising the number of digits within $L/(4n)$ of
$$
kL/(4n)+(L/4)\mathbb Z .
$$
Record $k$. At most $3D/n=3m$ digits are this close, by averaging over shifts. Record a colour of the word
$$
(\lfloor4x/L-k/n\rfloor\bmod8)_{x\text{ in }X}
$$
which distinguishes distinct words at Hamming distance at most $4m$. Greedy colouring uses at most $\sum_{r=0}^{4m}\binom Dr7^r$ colours, or $O(m\log n)$ bits.

Take the scale $L/2<W\le L$ where $W=\max_r |(X_3-X_0)_r|$. The outer words use the same shift and differ because the largest displacement changes the floor by two to four in absolute value. They differ in more than $4m$ places. Outside the first vector's near-grid positions a change requires a displacement of at least $L/(4n)$. More than $m$ coordinates attain this last bound.

## The minimum over safe cuts

At every scale group the digits into $m$ consecutive blocks of length $n$. For a block $x$ take a circle of circumference $P=8(n+1)L$. A cut $8jL$, $0\le j\le n$, is safe if every coordinate has circular distance strictly greater than $2L$ from it. Each coordinate rules out at most one cut, so some cut is safe. Set

$$
E_j(x)=\frac{144n^2}{L^2}\sum_r ((x_r-8jL)\bmod P)^2,
\qquad E(x)=\min_{j\ \mathrm{safe}}E_j(x).
$$

Use representatives in $[0,P)$. Record the least minimiser separately and the score $\lfloor E(x)\rfloor$. Scores lie in $[0,K)$ for $K=1+144n^3(8(n+1))^2$. Apply the list lemma to this vector of scores alone.

At the chosen scale, fix a block and write $\Delta$ for its outer displacement. The common outer minimiser is safe throughout the segment. Indeed its digit endpoints are more than $2L$ from any copy of the cut and at most $L$ apart. They lie in the same safe interval. The lifted digits are affine. For this fixed cut the outer mean energy minus the inner mean is exactly

$$
G=\frac{144n^2}{L^2}\frac29\sum_r\Delta_r^2.
$$

The inner endpoints can only reduce their energies by minimising. Thus the difference of the actual means is at least $G$. The means lie in the same unit bins as their respective pairs. Writing $a_i,b_i$ for the inner and outer integer scores, we have $b_i-a_i\ge\lfloor G\rfloor$. Each coordinate counted at the end of the preceding section pays at least two units. Summing yields the required $2m$ margin.

## What to store at a selected block

For every index in $T(v)$ at that scale record the following for each digit $x$ of the block.

1. Record $\lfloor100n^2 x/L\rfloor\bmod (200n^2)$.
2. Partition the line at the points $8jL\pm2L$ for all integers $j$, treating each boundary as a singleton. Record the cell index modulo one period $P$. For open cells record the floors of the binary logarithms of the two positive distances to the ends.

This costs $O(n\log n)$ bits per block, since there are $O(n)$ cells per period and each logarithm floor has value $O(1+\log q)$, hence bit length $O(\log(2+\log q))=O(\log n)$. The indices are recoverable from the scores.

The list lemma supplies a block with $b_i\ge a_i+2$ recorded on at least one side. Equality of colours within that pair gives identical digit records. Since the separation within the pair is at most $L$, the first record forces separation below $L/(100n^2)$. Thus every $|\Delta_r|<3L/(100n^2)$, even if the recording pair was inner.

The two digits also lie in the same actual cell, as distinct periodic copies are farther apart than $L$. For the outer pair this puts the entire segment in the cell. For the inner pair the two distances to either fixed boundary have ratio strictly between $1/2$ and $2$. Extrapolating by one step on either side preserves positivity. A singleton implies a constant digit. Hence in either case all four blocks have identical safe-cut sets.

Now evaluate all four energies at the common **inner** minimiser. It too lifts the digits affinely and is available at the outer endpoints. This bounds the actual mean difference from above by the same $G$. But
$$
G<\frac{288}{10000n}<1,
$$
whereas scores differing by at least two force means differing by more than one. This contradiction proves validity.

## Cost

The initial data cost $O(D+\log(Dq^2))$ bits. There are $O(n/\lambda)$ scales, each using $O(m\log n)$ bits for the grid, cuts and scores. The number of selected blocks per scale is $O(K\sqrt{m\log(2K)})=O(n^{11}\lambda)$. Their records therefore cost $O(n^{12}\lambda^2)$ bits per scale. In all this is $O(n^{13}\lambda)$ bits. Since $\log(q^D)=\Theta(n^{14})$, restricting the construction at the least sufficiently large $n$ with $q^D\ge N$ gives the claimed bound. The preceding value of $n$ gives the needed lower estimate on $\log N$ even across rounding changes.

## A limit of the cubic approach

Why change the digit rule? Here is the sharp cubic version of the Chevalley–Warning observation in [Shi–Dong, Remark 4.2](https://arxiv.org/abs/2607.20752). Over a prime field of characteristic greater than three, suppose the coordinates of a map $C:\mathbb F_p^d\to\mathbb F_p^r$ are polynomials of total degree at most three. If it excludes symmetric equal-colour pairs on every nonconstant four-term progression, then $d\le4r$.

Set the homogeneous linear and cubic parts of every coordinate to zero. If $d>4r$, the sum of degrees is less than $d$. By Chevalley–Warning the solution count is divisible by $p$. Zero is a solution, so take a nonzero one $v$. All odd parts vanish on its line. This gives equal colours at $-3v,3v$ and at $-v,v$, a contradiction.

For equality take independent copies of the Shi–Dong map $(z,t)\mapsto N_{\mathbb F_{p^3}/\mathbb F_p}(z)+t$. Along a step $(w,u)$ the third difference is six times $N(w)$. Symmetric equality makes this zero, forcing $w=0$, after which the middle equality gives $u=0$. This restriction concerns polynomial maps on the full vector space. It gives no lower bound of that order for arbitrary interval colourings.

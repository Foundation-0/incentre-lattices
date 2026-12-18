# Three directions for the same strip

**Theorem.** Let $u,v$ be coprime integers with $0<u<v<2u$. Write

$$
a=u^2,\quad b=v^2-u^2,\quad c=uv,\quad d=v-u,\quad m=\lceil u/d\rceil .
$$

For every integer $g\ge v+2m$, the isosceles triangle $T(g)$ with legs $gub$ and base $gvb$ admits a dissection into $bg^2$ congruent copies of $\Delta=(a,b,c)$. Reflections and vertices in the interiors of edges are allowed.

The important length is $bc$. At that length the base of one stack of strips is also the sloping side of a single copy of $b\Delta$. Turning the strip through two more directions then closes the triangle. This works on both sides of $b=c$.

## Metric

Take unit vectors $E,W$ at angle $\alpha$ with $W$ counterclockwise from $E$ and $2\cos\alpha=v/u=\rho$. Put $J=\rho E-W$ and $H=\rho W-E$. The four directions $J,E,W,H$ have successive angles $\alpha$. In particular

$$
\|xE+yW\|^2=x^2+\rho xy+y^2,\qquad
W+J=\rho E,\quad E+H=\rho W.
$$

The Gram determinant $1-\rho^2/4$ is positive. The identities $a+b=v^2$ and $c^2=a(a+b)$ give a triangle with sides $b,c$ enclosing $\alpha$ and third side $a$. The angle opposite $c$ is $2\alpha$, by the cosine rule on $a,b$. The area ratio of $T(g)$ to $\Delta$ is $(gub)^2/(ab)=bg^2$, since the apex angle is supplementary to $2\alpha$.

## The strip

I use [Bonfioli's cap and two grids](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v5_supplement.tex#L52-L82). Let $K,F,G$ be unit vectors with $K+G=\rho F$. Take a segment $PD$ of vector $s\,ubK$. Move $P$ by $ubG$ and $D$ by $vbF$. Their new separation is $(s+1)ubK$. This gives a trapezium. A stack of depth $k$ repeats this step $k$ times, always from the new segment, so the indices are $s,\ldots,s+k-1$.

To fill one step at integer $s\ge m$, put

$$
p=sd-u,\qquad r=sd,\qquad pu+rv=sb-a.
$$

Along $PD$ use lengths $pa,ua,rc$ in that order. They sum to $s\,ub$. Across the first interval keep the cross edge $ubG$ and use $p$ by $u$ cells with sides $aK,bG$. Omit this interval when $p=0$. Across the last keep the cross edge $vbF$ and use $r$ by $v$ cells with sides $cK,bF$. In each cell join the endpoints of the two generating vectors. The diagonals have lengths $c$ and $a$ respectively.

For the middle interval translate its start to zero. Put $U=ubG$, $V=uaK$, $Z=V+vbF$. Then

$$
Z-U=uv^2 K,\qquad \|V-U\|=uc=va.
$$

Consequently the diagonal $UV$ divides the cap into $u\Delta$ and $v\Delta$. An integral multiple $n\Delta$ splits along parallels to its sides into $n^2$ copies of $\Delta$. The two cross edges lie on the same side of the axis, the two parallel bases have positive lengths, and the cap and grids meet along their complete cross edges. This proves the strip construction including zero initial width.

## Assembly

Write $g=v+h+j$ with $h,j\ge m$. Take $O=0$ and put

$$
\begin{aligned}
S&=bcJ, &Y&=hubW, &L&=-mubE, &M&=-jvbE,\\
R&=-abH, &D&=L-bcW, &A&=M-bcW,\\
B&=S+hvbE, &C&=Y-jubJ.
\end{aligned}
$$

The outer vectors are $B-A=gvbE$, $C-A=gubW$ and $B-C=gubJ$. To see the internal alignments, use

$$
aH+cJ=bE,\qquad R=abE-bcW.
$$

Hence $A,D,R,S,B$ occur in this order on the base, with spacings $(jv-mu)b,(m+u)ub,b^2,hvb$. The internal line from $M$ to $O$ contains $L$ since $jv>mu$.

For each row below the first segment points along $K$. The fourth column gives the initial index. The last column lists vertices in positive cyclic order.

| Initial segment | $(K,F,G)$ | Depth | Index | Boundary |
|---|---|---:|---:|---|
| $OS$ | $(J,E,W)$ | $h$ | $v$ | $OSBY$ |
| $YO$ | $(-W,-E,-J)$ | $j$ | $h$ | $YCMO$ |
| $OL$ | $(-E,-W,-H)$ | $u$ | $m$ | $OLDR$ |

Indeed the endpoints after the three stacks are respectively $(Y,B),(C,M),(R,D)$. For the last stack $u\cdot ub=ab$ and $u\cdot vb=bc$. All three indices suffice since $m\le u<v$.

Complete the dissection with two pieces.

* $ADLM$ is a parallelogram on $(jv-mu)bE$ and $bcW$. Use $(jv-mu)$ by $b$ cells on $bE,cW$ and split each along its diagonal of length $a$.
* $ORS$ has side lengths $ab,b^2,bc$ and hence is $b\Delta$.

Each listed boundary has the positive orientation in the $(E,W)$ basis. Add the five oriented boundaries, splitting $OM$ at $L$. The internal arcs cancel and leave $ADRSBYCMA$, the subdivided boundary of $ABC$. The winding number off these finitely many segments therefore counts one containing region in the target and zero outside. Any overlap of interiors would persist off the segments. Taking closures proves coverage. Subdivision now proves the theorem.

## Where the lower bound applies

The scale is minimal in the following enlargement of this layout. Allow positive integral depths $h,j,n$ in the three directions in the table. Keep their incidences and directions, including the triangle $ORS$, but allow a free initial length $uX$ for the third stack and any tiling of the residual parallelogram, possibly empty. Each step still uses the cap above and any nonnegative numbers of its two types of grid columns. No choice of ordering of columns of the same type matters.

First, Bonfioli’s Proposition R2 gives the exact test

$$
sb-a\in u\mathbb Z_{\ge0}+v\mathbb Z_{\ge0}
\quad\Longleftrightarrow\quad s\ge m
$$

for positive integral $s$. The displayed choice of $p,r$ proves sufficiency. If $s<m$, then $sd<u$, and reduction modulo $u$ forces $r\equiv sd\bmod u$. Even the smallest such $r$ gives $p=sd-u<0$.

Now $OR=nub$, so similarity forces the scale of $ORS$ to be $nb/u$ and $OS=nvb$. The first cap and columns make $OS$ a multiple of $u$. Since $\gcd(u,vb)=1$, we have $u\mid n$. The first index is therefore $nv/u\ge v$. The second stack starts at $h$, giving $h\ge m$.

Finally $X-a\in\langle u,v\rangle$, where brackets denote the nonnegative integer span. The remaining width is a sum of whole tile edges on its boundary,

$$
jvb-uX=xa+yb+zc,\qquad x,y,z\ge0.
$$

All three coefficients are integers. Reducing modulo $u$ gives $jv-y=ku$ and then $kb=X+xu+zv$. Thus $kb-a\in\langle u,v\rangle$, forcing $k\ge m$. Hence $jv\ge mu$. As $(m-1)(v-u)<u$, we have $(m-1)v<mu$ and $j\ge m$. The outer scale $nv/u+h+j$ is at least $v+2m$. This argument places no restriction on a dissection that changes the three stacks or the intervening triangle.

## Consequences for counts

* For odd $w\ge5$, choose $u=(w-1)/2$, $v=u+1$. Then $b=w$, $m=u$. Every $wt^2$ with $t\ge(3w-1)/2$ occurs. At $w=19$ the bound starts at $28$ and leaves $19^3$ undecided.
* For even $w\ge4$, choose $u=w-1$, $v=w+1$. Then $b=4w$, $m=w/2$. Every $wt^2$ with **even** $t\ge4w+2$ occurs by taking $g=t/2$.

These improve the asymptotic dependence on $w$ in [Paliy's sufficient bounds, §2](https://github.com/DenisUkranian/erdos-634-tilings/blob/d5f1ec7bed4e368297166d347e19590dc2bb9b24/research/2026-11-19/nov19/powers/POWERS.md#L26-L31).

### Cubes

**Corollary.** Every composite $n$ other than twice a prime has $n^3$ a tile count. The exception specifies the scope of the deduction. Some twice-prime bases also work, for instance $6^3=6\cdot6^2$.

If $n=k^2w$ for $k>1$, then $n^3=w(wk^3)^2$. The multiplier $wk^3$ suffices in both bounds above whenever the relevant parity holds. For odd $w$ use the odd bound, and for even $w$ the multiplier is even. Use the classical constructions at $w=1,2,3$.

Otherwise $n$ is squarefree. For $n$ odd write $n=xy$ with $3\le x<y$ coprime. For $y\le3x$, [Paliy's product result](https://github.com/DenisUkranian/erdos-634-tilings/blob/d5f1ec7bed4e368297166d347e19590dc2bb9b24/research/2026-11-19/nov19/powers/POWERS.md#L30) applies since $3x\le4x^2(x-2)$. For $y>3x$ take $u=(y-x)/2$, $v=(y+x)/2$. Now $u<v<2u$, $\gcd(u,v)=1$ and $b=xy$. We have $v+2m\le v+2u=(3y-x)/2<xy$, so take $g=xy$.

For $n$ even write $n=2xy$ with $3\le x<y$ coprime odd integers. Set $u=2y-x$, $v=2y+x$. These are coprime since they are odd and any common divisor divides both $2x$ and $4y$. Then $b=8xy$ and the required multiplier is $xy$.

* If $2y\le3x$, then $2u\le v<3u$ and $x\ge5$. Use [Bonfioli's notch theorem](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L389-L405) for the different tile $(uv,b,v^2)$. Its parameters $n_0,j_0$ are both one, and $M_0=\max(\lceil v/u\rceil,2)\le3$. Thus $t_0\le2y+x+3\le xy$.
* If $2y>3x$, then $v<2u$ and the construction gives threshold $2y+x+2\lceil y/x-1/2\rceil\le2y+x+2y/x+1$. This is at most $xy$ for $x\ge5$ since $(x-2-2/x)y\ge2y>x+1$. At $x=3$ the estimate suffices for $y\ge12$. At $y=7,11$ the exact thresholds are $21,33$ respectively.
* The remaining case is $x=3,y=5$. In [Bonfioli's band theorem](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L433-L445) take his $(e,f,n,M,k,s,x,r,m)=(7,13,2,11,4,8,11,2,5)$. The width equation reads $7\cdot4\cdot120=1274+1001+240+845$. The gap $15-8$ is divisible by 7, $13\nmid77$, and the inequalities follow by substitution. This supplies $120\cdot15^2=30^3$.

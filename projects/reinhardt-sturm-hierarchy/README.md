# How much of the perimeter gap remains?

**Ahraz Arifuddin**

For a convex polygon of diameter one with an even number of sides, write
$G_n=n\sin(\pi/n)$ for the regular perimeter and $R_n=2n\sin(\pi/(2n))$ for Reinhardt’s upper bound.
The fraction of the original gap left by a perimeter $P$ is

$$
\eta_n(P)=\frac{R_n-P}{R_n-G_n}.
$$

The equilateral octagon leaves about 43% of the gap open. The unrestricted octagon leaves less than half of one percent. This distinction matters when asking how much is gained by doubling the number of sides.

| Sides | Class | Optimal perimeter, truncated | Remaining fraction, exact or enclosed |
|---|---|---|---|
| 4 | Equilateral | $2\sqrt 2$ | 1 |
| 6 | General | $3(\sqrt6-\sqrt2)$ | 0 |
| 8 | Equilateral | 3.095609317476962 | (0.43075739, 0.43075740) |
| 8 | General | 3.121147134059831 | (0.00496881, 0.00496882) |
| 16 | Equilateral | 3.13528788808861636639373682812225770 | (0.08346515, 0.08346516) |

Since $G_{16}=R_8$, the denominator at sixteen sides is $R_{16}-R_8$.
The equilateral ratio $\eta_8/\eta_{16}$ lies in $(5.16092490,5.16092491)$.
This is one doubling. It establishes no asymptotic law.

## From chords to integer polynomials

Karl Reinhardt’s *Extremale Polygone gegebenen Durchmessers* (1922) gives the perimeter bound. A rhombus has squared diagonals summing to four times its squared side, so the square maximizes the equilateral quadrilateral perimeter. The hexagon obtained by bisecting the three arcs of a Reuleaux triangle attains the bound. The regular squared perimeters are 8 and 9. With $y=R_n^2=2n^2(1-\cos(\pi/n))$, the first two ceiling equations are

$$
y^2-64y+512=0,\qquad y^2-144y+1296=0.
$$

The smaller roots lie in $(8,10)$ and $(9,10)$. For $n=8,16$ substitute $1-y/(2n^2)$ in the cosine polynomial obtained by iterating $x\mapsto 2x^2-1$ to reach $\cos(\pi/2)=0$. The first positive root gives the ceiling.

### Equilateral octagon

Audet, Hansen, Messine and Perron determined the maximizing configuration in *The minimum diameter octagon with unit-length sides* (2004). We use the labelling implicit in [Bingane and Audet, Fig. 3c](https://arxiv.org/abs/2105.10618). Put the bottom and top at $(0,0)$ and $(0,1)$. Let $u=P^2/64$ be the squared side. The upper right vertex $A=(w,c)$ lies on the unit circle about the bottom, so $c=1-u/2$ and $w^2=1-c^2$. The lower right vertex $B$ is one side away from the bottom on the unit circle centred at $(-w,c)$. Rotating the radius through the same chord angle gives

$$
B=(x,y)=((2c-1)w,c-2c^2+1).
$$

The intervening vertex has horizontal coordinate $1/2$ because its reflection is a diameter away. Its displacement from the midpoint of $AB$ is perpendicular to $AB$ and has squared length $u-D/4$, where $D=|A-B|^2$. Taking horizontal components gives

$$
D(1-w-x)^2=(4u-D)(c-y)^2.
$$

Multiply the difference by its conjugate under $w\mapsto-w$. Removing $(u^2-4u+2)^2$ leaves

$$
2u^6-18u^5+57u^4-78u^3+46u^2-12u+1.
$$

The verifier excludes the reflected branch, checks the orientation of every edge against the other vertices and bounds every inactive distance. Substitution of $P^2/64$ and removal of content give the degree-12 perimeter polynomial.

### General octagon

Audet, Hansen and Messine established the optimum in *The small octagon with longest perimeter* (2007). We use the symmetric diameter graph and angles of [Mulansky and Potschka, §6](https://doi.org/10.1007/s10107-025-02244-x). The five-cycle has three pendant diameters. The two symmetric arc midpoints divide their arcs equally by concavity of the chord length. The star angle sum and horizontal closure give

$$
\alpha+\beta+\gamma=\pi/4,\qquad
\cos(2\gamma)-\sin(2\beta)=1/2.
$$

The four chords of length $2\sin(\alpha/2)$ and two each of lengths $2\sin\beta,2\sin\gamma$ give
$P/8=\sin(\alpha/2)+\sin(S/2)\cos(D/2)$ with $S=\beta+\gamma$ and $D=\beta-\gamma$.
Closure becomes $2\sin\alpha\cos(D+\pi/4)=1/2$.
Set $t=\tan(\alpha/2)$, $U=1+t^2$, $V=1+2t-t^2$, $r=\sqrt2$, $d=\sqrt{64t^2-U^2}$. Then $\cos D=(U+d)/(8rt)$ since $|D|<S<\pi/4$.
The two summands have squares

$$
A=t^2/U,\qquad B=(1-rV/(2U))(1+r(U+d)/(16t))/4.
$$

For $z=P^2/64$, clear denominators in $(z+A-B)^2-4zA$ and multiply over the two signs of each radical. The resulting $H(t,z)$ has bidegree $(32,8)$. At the interior maximum the diameter pattern permits local variation in $t$. Differentiating $H(t,z(t))=0$ gives $H_t=0$ there.

The verifier reconstructs $\operatorname{Res}_t(H,H_t)$ from 505 integer evaluations because the Sylvester matrix has size 63 and each entry has degree at most 8 in $z$. It checks exact divisibility by $Q(64z)$, where $Q$ is the degree-48 squared-perimeter polynomial stored in ascending order in `GENERAL`.

To locate the maximum independently of its decimal expansion, put $x=21/50$, $h=\sqrt{1-x^2}$ and $k=\sqrt{1-(x+1/2)^2}$. Take the right half from $(0,h-1)$ through $(x,0)$ and $(1/2,k)$ to $(0,h)$, inserting the arc midpoint about $(-x,0)$ on the last span. Reflection completes a feasible octagon with $P^2>9.74$. Reinhardt gives $P^2<9.75$. Throughout this interval $|12800z-1949|<1$. In that coordinate the absolute constant of the resultant cofactor exceeds the sum of the other absolute coefficients. Thus only $Q$ can vanish here.

The full equilateral perimeter polynomial stays irreducible modulo 5. For $Q(P^2)$ the irreducible factor degrees are 20 and 76 modulo 11, and 24, 36 and 36 modulo 19. These squarefree reductions allow no common proper factor degree. Hence the minimal degrees in **perimeter** are 12 and 96, and in **squared perimeter** they are 6 and 48.

### Equilateral hexadecagon

[Bingane and Audet (2022)](https://arxiv.org/abs/2105.10618) constructed $A_{16}$. [Zhonghan Wang’s Lean formalization](https://github.com/Wangzhonghan311/reinhardt16/tree/127b2a2c75c180d87a564eb8392288337fae622a) supplies the global optimality and uniqueness result and the cosine equation. With $P^2=512(1-c)$ it reads

$$
\begin{aligned}
0={}&4096c^{12}-2048c^{11}-12288c^{10}+6656c^9+12800c^8-7680c^7\\
 &-4992c^6+3680c^5+192c^4-592c^3+192c^2-14c-1.
\end{aligned}
$$

The polynomial is squarefree and non-palindromic. Ten roots are real and nine lie in $(-1,1)$. Variations fall from 2 to 1 on $(9808/10000,9809/10000)$. The narrower bracket $(98080/100000,98081/100000)$ separates the squared perimeter from both $R_8^2$ and $R_{16}^2$.

## Reproduction and scope

Run from this directory with Python 3.10 or later and Lean 4.36.0.

```sh
python3 -I -B verify_reinhardt_sturm.py
cd lean
lake build
lake env leanchecker --fresh ReinhardtSturmHierarchy
```

[The certificate](REINHARDT_STURM_CERT.json) records rational endpoints, coefficients in ascending order and decimal prefixes shared by both endpoints. Python uses rational Sturm division, sign bisection and integer square roots. The [Lean module](lean/ReinhardtSturmHierarchy.lean) imports only Init. It proves homogeneous evaluation identities, local sign variation rules and finite bracket refinement. It checks the separated sign brackets, monotonicity in translated coordinates, and the quadratic and degree-12 Sturm chains by coefficient identities. The derivative checks use positive denominators on common rational grids.

The real-root interpretation uses continuity and Sturm’s theorem. The geometric optimality results come from the cited work. The local Lean module checks the arithmetic certificates and does not formalize those external theorems or the octagon elimination.

# Which obstructions survive the lift?

## Convex polygons in a finite lattice window

For a finite board $W$, let $f_W(k)$ be the least $t$ such that every $t$-point subset in general position contains a convex $k$-gon. Only nonvacuous thresholds are reported. Put $S_n=\{0,\ldots,n-1\}^2$. The board $H_3$ consists of the points of $S_7$ with $|x+y-6|\le3$. In a basis at 60 degrees this is the hexagon of radius three in the triangular lattice. In either basis all orientation signs agree, since the change of basis has positive determinant.

**VERIFIED by exhaustive enumeration.** Each pair of counts gives all general-position subsets and then those avoiding the polygon. No quotient by symmetry is taken.

| Board | $k$ | $f_W(k)$ | One below | At threshold |
|---|---:|---:|---:|---:|
| $S_5$ | 6 | 9 | 8242, 648 | 840, 0 |
| $S_5$ | 7 | 10 | 840, 192 | 32, 0 |
| $S_6$ | 6 | 11 | 98950, 164 | 5664, 0 |
| $S_6$ | 7 | 12 | 5664, 56 | 50, 0 |
| $S_7$ | 7 | 14 | 15532, 32 | 132, 0 |
| $H_3$ | 7 | 13 | 3012, 6 | 30, 0 |

For four columns $(1,x_i,y_i)^\top$ form the alternating vector of complementary minors. This one-dimensional Gale transform spans the affine kernel by cofactor expansion. In general position it has no zero. A singleton sign class expresses that point as a strict convex combination of the other three. A two-two split gives a convex quadrilateral. By planar Carathéodory a subset is convex precisely when every four-subset has the latter split. The sign convention is the affine version of the [complementary minors calculation](https://github.com/Foundation-0/continuum/pull/81). See also [Dumitru](https://arxiv.org/abs/2512.24061) for the four-set criterion.

The first search grows subsets in lexicographic order, deleting all later points on each new secant. Each remaining column can supply at most two points. Within a survivor, adding a third member of any unbalanced circuit deletes its fourth member from the polygon search. The second search takes columns from the centre outwards and tests hulls by cross products. A hull of at least $k$ vertices suffices. For a smaller hull, a convex $k$-subset must omit a hull vertex, so deletion of each in turn is exhaustive. The certificate includes an avoiding set at each lower endpoint.

These numbers concern ordinary convexity. Points inside the polygon are allowed. There is no corresponding restriction on the unbounded integer lattice, since any finite real configuration in general position admits a small rational perturbation preserving all triple signs, followed by clearing denominators.

## Inserting a digit at minimum cost

**VERIFIED.** The following word proves $h(98)\le8$.

~~~text
03540411635057237663002115447242676554303526703770114626122542433505341154160754036771276260027374
~~~

Exactly 946 progressions have three colours and 606 have four. Changing position 71 from 1 to 5 gives the other minimum repair, with counts 947 and 605.

The starting word and the words at lengths 22, 35 and 53 are [Scott Schluer's data](https://github.com/scottschluer/erdos160/tree/c5745c8e359e4f0602382c18bc512c0e9559207b/results/erdos160-small-values/witnesses), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), reproduced without spaces. To the 97-word append 4, then set positions 71, 80, 89 and 90 to $(1,4,6,2)$ or $(5,4,6,2)$, counting from one. The other inputs are unchanged.

Allow one insertion in any of the 98 slots, choosing any of the eight labels, and substitutions at the remaining positions. Four substitutions are necessary and the two listed operations exhaust the minimum. To see why the search suffices, freeze the insertion. Pick a deficient progression. A repair must change at least one free site there. Branch on the first one it changes, freezing all earlier free sites of this progression and fixing the replacement permanently. At a row with $j$ colours at least $3-j$ changes are needed. These costs add on rows with disjoint free sites. Discard any row whose fixed colours plus free sites cannot reach three. If one change remains it must hit every deficient row. The 9,576 visits include all 784 insertion choices and terminate successfully only with zero budget remaining. This proves minimality relative to the specified seed. The value of $h(98)$ could be smaller.

## A sharp table within one family of modular colourings

Fix a prime $p\ge5$ and a subgroup $H$ of order $m$ and index $k$ in $\mathbb F_p^\times$. Colour nonzero $x$ by $x^m$. Zero can take a fresh colour or one of the existing colours. Require three colours on every progression with nonzero step modulo $p$.

**Written reduction and finite verification.** The following are the breakpoints through palette budget 49. The middle row gives the largest attainable prime at the indicated budget, remaining constant until the next breakpoint. No prime is possible below four colours.

| Budget | 4 | 6 | 7 | 10 | 11 | 16 | 20 | 26 | 30 | 38 | 40 | 48 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $p$ | 5 | 7 | 19 | 31 | 71 | 113 | 181 | 443 | 991 | 1559 | 1721 | 3217 |
| $m$ | 1 | 1 | 3 | 3 | 7 | 7 | 9 | 17 | 33 | 41 | 43 | 67 |

Here is the finite cutoff. If $m$ is even, the progression $-3,-1,1,3$ fails. Thus $k$ is even. Further, $H$ contains no nonconstant three-term progression, since it would extend by one term. Write $S(t)=\sum_{x\in H} e^{2\pi itx/p}$. For $t\ne0$, the coefficient is constant on $tH$, so Parseval gives $m|S(t)|^2\le pm-m^2$. Counting the $m$ constant triples by orthogonality gives
$$
pm=m^3+\sum_{t\ne0}S(t)^2 S(-2t),\qquad
m^2-p\le(p-m)^{3/2}.
$$
For $p\ge(k+1)^4$ this fails. Indeed $(m^2-p)/p\ge(p-2)/k^2-1>\sqrt p$ since $\sqrt p(\sqrt p-k^2)>k^2+2$. This is a Fourier bound on one fibre, with no restriction on an arbitrary colouring implied by the table.

Away from zero divide by the step to reduce to the positions $x+i$ for $0\le i\le3$. A collision at $i<j$ is equivalent to
$$
x=\frac{j-i}{u-1}-i,\qquad u\in H\setminus\{1\}.
$$
Two collisions on one row are precisely the obstruction. A collision never involves a zero entry. Two collisions on a row containing zero mean the other three entries are monochromatic, also fatal. Thus all $6(m-1)$ starts must be distinct. The checker tries powers of candidate generators of $H$, stopping at any collision or a full orbit. Cyclicity guarantees a generator. For the rows through zero inspect the nonzero triples $(1,2,3)$ and $(-1,1,2)$ up to reversal and scaling. Zero can share a colour exactly when both are rainbow. Otherwise a scaling would put the shared colour on one of the other entries.

The sieve leaves 77,082 prime and index pairs before the Fourier test, 64,435 after, and 56 successful rules counting the least palette for each pair. The independent check evaluates every start and step at each displayed breakpoint. In parallel across all starts, binary planes test for each of positions 1, 2 and 3 whether it introduces a new colour. The sum of these three indicators plus one is the diversity. Scalar enumeration checks the bit calculation through $p=991$.

## An explicit all-length bound

Take $p=21727$, $m=213$ and merge zero with the label of 1. This costs 102 colours and passes all $472040802$ directed modular progressions. No optimality of this modulus at budget 102 is claimed.

Let $\alpha=\log_{21727}102$. Then
$$
h(N)\le3(N/4)^\alpha \quad(N\ge1),\qquad 6/13<\alpha<19/41 .
$$
Equality holds at $N=4$. For $N\ge5$ one can replace $N$ by $N-1$ on the right.

Indeed a modular rule of cost $c$ gives $h(N)\le c\,h(\lceil N/p\rceil)$ by recording the residue colour of $x-1$ and a colour of its quotient. If the step vanishes modulo $p$, the quotients form a nonconstant progression. This uses the [modular product observation](https://github.com/0thernes/erdos142-erdos160-upper-direct4ap/blob/1330c4c7952cf0501808457492aa514f5d0b4e10/paper/main.tex).

Use the following pairs of palette and right endpoint, starting immediately after 4.
~~~text
(3,12) (4,22) (6,53) (8,98) (11,213) (16,339)
(20,543) (26,1329) (30,2973) (48,9651) (102,65181) (240,112595)
~~~
The first four use the interval words. The next seven multiply a one-colour interval of length three by a modular rule. The last multiplies the five-colour interval of length 35 by the rule at 3217. For cost $c$ following endpoint $u$, the checker verifies $4^6 c^{13}\le3^{13}u^6$. Also $102^{13}>21727^6$ and $102^{41}<21727^{19}$. These inequalities give the stronger bound on the entire base range. Above it, $M=\lceil N/21727\rceil\ge5$ and $M-1\le(N-1)/21727$, so induction closes with $21727^\alpha=102$. The first four lengths are immediate.

The [asymptotic construction](colouring.md) eventually beats this power law. The value of the latter is the explicit palette and the constant valid from the first length.

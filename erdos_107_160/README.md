# Convex polygon thresholds and colours on four-term progressions

Four affine columns detect a point inside a triangle. Two equal-colour pairs detect a failure on a four-term progression. In the lattice windows I enumerate these affine dependencies. For long intervals the question is how little of each digit block a colour needs to remember to rule out two such pairs at an unknown scale.

## Results for review

* **[A written upper bound for Erdős 160](colouring.md).** I obtain $\log h(N)=O((\log N)^{13/14}\log\log N)$ by scoring a block at its minimum energy over safe cuts and selecting coordinates from the entire score vector. The choice of tables is probabilistic. The exact growth of $h$ remains open.
* **[Explicit colourings and finite checks](finite.md).** Two eight-colour words reach 98 positions. An all-length formula gives $h(N)\le3(N/4)^{\log_{21727}102}$. Its constant is tight at four. The prime table is optimal through budget 49 within the specified coset family.
* **[A restricted heptagon theorem for Erdős 107](weighted.md).** Under the ordered-block and convex-representative assumptions, block sizes at most 25 suffice for the sharp 33-point threshold. The capacity-six proof fits in three cases. Enumeration checks the circular inequality for capacities 3 through 9. A separate written comparison makes the sufficiently-large result effective at $2^{22}$ under the stated local bound. The intervening range is left open here.
* **[Six finite thresholds](finite.md).** For instance, all 132 general-position sets of size 14 in the seven-by-seven square contain a convex heptagon. Exactly 32 of the 15,532 sets of size 13 avoid one. On the triangular lattice hexagon of radius three the threshold is 13. Neither bound extends to the whole plane by changing coordinates.

## Replay

From this directory, with standard-library Python 3.10 or later, run

~~~sh
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
~~~

Each run recomputes and compares [the certificate](ERDOS_107_160_CERT.json) byte for byte, then prints it. To write a separate candidate use the argument `--emit`. The [independent checker](oracle.py) imports no code from the searches. It uses hull deletions, chain lengths, endpoint enumeration and parallel bit comparisons. The certificate records 17 rejected mutations, including swaps preserving all colour frequencies and signed minor errors. The smaller cutoff control only tests whether the displayed estimates still close.

The finite claims are **VERIFIED** on the stated domains. The analytic estimates and the combinatorial reductions are written arguments, including the probabilistic existence step. The small tests of cut geometry and quantisation do not verify the asymptotic claim. I used AI assistance for research, proofs, code and review. No independent human review or priority is claimed.

## Comparison

For [Erdős 107](https://www.erdosproblems.com/107), [Szekeres and Peters](https://doi.org/10.1017/S144618110000300X) established the ordinary hexagon threshold of 17. The [empty hexagon threshold of 30](https://arxiv.org/abs/2403.00737) concerns another problem. [Dumitru](https://arxiv.org/abs/2512.24061) treats anchored subfamilies at 33. [Uyar](https://www.aliuyar.dev/math/erdos-szekeres-es7-72/) reports an upper bound of 72. For growing polygon size the sequence of estimates includes [Suk](https://arxiv.org/abs/1604.08657), [Holmsen, Mojarrad, Pach and Tardos](https://arxiv.org/abs/1710.11415), [Hu, Shao and Shen](https://arxiv.org/abs/2611.29344v4) and a [fourth-root manuscript by Correia](https://doi.org/10.5281/zenodo.25154297). The comparison here uses the [ordered-cluster argument](https://github.com/1337isnot1337/solved-conjectures/tree/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-szekeres-ordered-cluster-profiles) in [Cinna Davis's project](https://itsdavis.com/).

For [Erdős 160](https://www.erdosproblems.com/160), I checked the [MathOverflow discussion](https://mathoverflow.net/questions/410808/what-are-bounds-on-this-van-der-waerden-esque-problem), [Hunter's observation](https://www.erdosproblems.com/forum/discuss/160), [Shi and Dong](https://arxiv.org/abs/2607.20752), the [subpolynomial construction](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/coloring/) and the later [symmetric-pair bound](https://github.com/1337isnot1337/solved-conjectures/blob/c41a0102a8a2773ef101881db4fe7e5c50c23e9d/results/ruzsa-slow-bases/endpoint/coloring.md). The last is the closest comparison. The opposite direction follows from three-term progression bounds on a prefix, including [Bloom–Sisask](https://arxiv.org/abs/2309.02353) and [Raghavan](https://arxiv.org/abs/2603.27045). The [subquarter transfer](https://github.com/0thernes/erdos142-subquarter-ghost-erdos160) depends on a [stronger Roth estimate](https://github.com/c0ldzy17/roth-subquarter). For finite values I checked [the sequence](https://oeis.org/A402186), [Schluer's data](https://github.com/scottschluer/erdos160) and [the seven-colour extension to 78](https://isitsolved.com/journal/2612.01264/seven-colors-suffice-on-78-positions-in-erdos-problem-160). I have not rerun the external proof archives.

The interval words credited in [finite.md](finite.md) are used under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

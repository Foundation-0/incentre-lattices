# Can a moving pin retain the bulk bound and resist every shear?

**Yes.** In the unloaded 3D periodic axial-bar model, a two-site cell with nine bars has $K/(E\rho)=1/9$ and a strictly positive relaxed stiffness for every trace-free strain. Nine is the minimum for two site orbits when only translations are free at zero wave vector and the full elastic tensor is positive definite. A local proof also excludes zero modes at every nontrivial Bloch phase.

The general existence question has a classical answer in the [FCC octet](https://arxiv.org/pdf/1409.1848). The result developed here is a material-preserving way to replace an octet edge with a **movable interior pin**. It gives a family at the minimum count, an exact shear penalty and a sharp optimum within a specified class. Research priority is unresolved. These are model predictions, with no bench measurements or public claim.

**Start with [the rotatable cell](cell.html)** or [the proof](PROOF.md). The viewer works as a single HTML document with no external assets. Select uniform expansion, then shear, to see how the central correction changes. The deformation magnification is for display only. The [source and literature notes](SOURCES.md) explain what is established in prior work.

## The result in numbers

All values divide by $E\rho$, with $\rho=\sum A L/V$. The weakest shear modulus is half the smallest trace-free Kelvin eigenvalue. Each design can be rescaled to the same nominal volume fraction. Pressure and prescribed-dilation bulk agree for the positive-definite cells here.

| Cell | Sites / bars | Bulk | Weakest shear modulus | Scope |
|---|---:|---:|---:|---|
| Original graded cross-polytope | 6 / 15 | $1/9$ | 0 | Off-diagonal shear is free, two diagonal shears resist |
| FCC octet seed | 1 / 6 | $1/9$ | $1/24$ | Known, cubic |
| **FCC with one edge split** | **2 / 9** | **$1/9$** | **$(35-\sqrt{601})/1248$** | Anisotropic, nonaffine |
| Same graph with equal areas and a reshaped cell | 2 / 9 | $1/9$ | $\approx0.002041$ | Existence and positivity proved, value numerical |
| Two tetrahedral area sets in a BCCxyz cell | 2 / 11 | $1/9$ | $1/18$ | Elastically isotropic, nonaffine |
| FCC with axes and two tetrahedral stars | 4 / 20 | $1/9$ | $1/20$ | Attains a degree-four shear bound |

Take $b_0=0$, $b_1=(0,1,1)$, $b_2=(1,0,1)$, $b_3=(1,1,0)$. The last three vectors are the periods. Retain the six tetrahedral edges except $b_2b_3$. Connect a joint at $(2/3,1/2,1/2)$ to all four vertices. Use $A/L$ of $3/16$ for $b_0b_1$, $1/8$ for the four other outer edges, $3/8$ for the first two arms and $3/4$ for the last two. Multiply these by $2\rho/3$ for a prescribed small fraction. No pretension, bending stiffness, extra support or pinned internal motion is used.

The joint equilibrium condition under dilation is $\sum A n=0$. The replacement preserves it and the full second moment of the bars. Under a general strain the four arms together measure one weighted combination of the original six edge strains. The other five edges still measure their own strains, so a zero-energy motion cannot hide the missing sixth. The energy lost to relaxation is a weighted variance, which yields three consequences.

* Repetition inside nested tetrahedra realizes $3N+3$ bars for any finite $N$ with no extra infinitesimal modes. A uniform feature size or stiffness floor as $N$ grows has not been established.
* Among one-split cells with this fixed FCC support, attaining the affine bulk bound with hydrostatic decoupling and at most a 2-to-1 **arm spring** ratio, the displayed cell maximizes the relaxed tensor in quadratic-form order. Unrestricted alternatives can be stiffer.
* Arbitrarily reworking a cell's interior cannot fix the original three axial crossings. They limit elastic rank to three. Separately, local equilibrium at degree-four vertices restricts the stress space and forces a quantitative shear penalty.

## Reproduce offline

As in [the universal rigidity note](../rigidity-universal/README.md), the checks here run separately from the repository’s `make verify` certificate registry. This research note adds no entry to the selected results or the commitment.

The recorded environment used CPU-only Linux, Python 3.12.14, NumPy 2.3.5, SymPy 1.14.0 and mpmath 1.3.0. With the dependencies installed, run from this directory. [dual.py](dual.py) needs only the standard library on Python 3.10 or newer.

```sh
sha256sum -c SHA256SUMS
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B bulk_shear_check.py
python3 -B -O bulk_shear_check.py
python3 -B -O dual.py
python3 -B -O equal_area.py
python3 -B -O acoustic.py
```

For a fresh Python 3.12 environment, `python3 -m pip install -r requirements.txt` installs the pinned dependencies. To regenerate and compare the exact receipt without overwriting it, use `python3 -B primal.py | cmp cells.json -`. The serialization records periods as a list of Cartesian **columns**, and each bar as `[tail, head, integer_gain, k]`. Use $r=p_{\rm head}+Bg-p_{\rm tail}$ and $A=k|r|$. Integers are numbers and noninteger rationals are strings. The formulas for the eigenvalues are symbolic strings. The relative corrector fixes site zero as the translational gauge, with the remaining sites in order.

### What is checked

* [Primal](primal.py) assembles length-weighted extensions, minimizes the quadratic form exactly and emits [cells.json](cells.json) with geometry, joint corrections, normalized matrices, spectra and principal minors.
* [Dual](dual.py) rebuilds the three examples from separate descriptions. It uses Python fractions, row reduction, equilibrium stresses and a complementary projection. [The combined check](bulk_shear_check.py) compares all 36 matrix entries, checks the local 15-degree-of-freedom identity, all 14 nonconstant phase partitions of the seed, six nested sizes, every single-orbit deletion and the original unbraced baseline.
* [The exact log](evidence/verify.txt) includes actual subprocess exits under both interpreters. [The dual log](evidence/dual.txt) has full matrices and pivots. No validation depends on Python assertions. Replacing all gains and coordinates by twice their values with adjusted weights gives the same zero-wave tensor but a zero mode at phases $(-1,1,1)$. This deliberately disconnected algebraic control shows why the all-wave proof matters.
* [The equal-area log](evidence/equal_area.txt) distinguishes certified root signs from approximate least squares. [The separate acoustic appendix](ACOUSTIC.md) and [its log](evidence/acoustic.txt) concern equal unit point masses and a different optimization objective on the cube.

Each command below is deliberately expected to return **exit 1**. The dropped outer bar leaves the five pure deviatoric checks positive but admits the mixed zero strain $(-3,3,3,10,0,0)$ in engineering order. It exposes a weakness of checking only deviatoric positivity and imposed dilation. The upper-bound overclaim is rejected by an explicit wave.

```sh
python3 -B -O dual.py --defect drop
python3 -B -O dual.py --defect unbalance
python3 -B -O dual.py --defect tetra
python3 -B -O dual.py --defect loose
python3 -B -O equal_area.py --shift-pin
python3 -B -O acoustic.py --overclaim
```

### Optional pinned comparison

Use fresh isolated clones. The optional comparison invokes `make verify-rigidity` in the Foundation checkout and regenerates its `results/rigidity-nd/certificate.json`. Run the commands below from the dossier directory. The command checks source files against the revisions, runs Foundation's existing rigidity replay, and uses only unbraced and general numerical routines from Fibral. Its raw example is [recorded here](evidence/sources.txt). No product checker is added to the receiving repository.

```sh
work=$(mktemp -d)
git clone https://github.com/Foundation-0/incentre-lattices.git "$work/incentre"
git clone https://github.com/aska-physical/fibral-rigidity.git "$work/fibral"
git -C "$work/incentre" switch --detach 9701e93a83e7f806b07b7370298e249c8ed8343c
git -C "$work/fibral" switch --detach 95908460d17eac0d81bc9c0b877593303971fe70
OPENBLAS_NUM_THREADS=1 python3 -B replay_sources.py "$work/incentre" "$work/fibral"
```

## Limits and handoff

The [first checkpoint](CHECKPOINT.md) preserves the initial cubic hypothesis. The nine-bar proof and the equal-area variation came later. This study is separate from the Fibral prestress and bracing study. Independent algorithms and a third numerical solver provide cross-checks, not external human review.

The next mathematical review should try to break the placement and arm-ratio theorem in §§3–5, check the extremal statements against existing classifications, and address minimum member length or finite joint volume if those constraints are needed. A real truss would need a receiving-side test, finite geometry, joint compliance, mass, boundary, imperfection and compression checks, plus measurement. No folding path, all-load affine behavior, nonlinear stability or validated civil design is claimed.

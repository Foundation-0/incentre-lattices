#!/usr/bin/env python3
"""Optional replay against unmodified, revision-pinned research sources.

Usage: python3 -B replay_sources.py /path/to/incentre-lattices /path/to/fibral-rigidity
"""
import argparse
import importlib.util
from pathlib import Path
import subprocess

import numpy as np
import primal as p


def revision(path, sha, files):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()
    # Permit the additional dossier to be committed atop the source revision.
    for f in files:
        p.require(git("rev-parse", sha+":"+f) == git("hash-object", f),
                  f"{f} differs from pinned source")
    print(f"Matched {sha}:", *files, flush=True)


def arr(obj):
    return np.asarray(obj, dtype=np.float64)


def run(incentre, fibral):
    revision(incentre, "9701e93a83e7f806b07b7370298e249c8ed8343c",
             ["Makefile", "tools/certlib.py"] +
             ["results/rigidity-nd/"+name for name in
              ("verify.py", "rigidity_nd.py", "proof_steps.py", "PROOF.md")])
    revision(fibral, "95908460d17eac0d81bc9c0b877593303971fe70", ["verify.py", "PROOF.md"])
    subprocess.run(["make", "verify-rigidity"], cwd=incentre, check=True)
    spec = importlib.util.spec_from_file_location("fibral_pinned", fibral/"verify.py")
    src = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(src)
    symbolic = src.run_symbolic_checks()
    print("Unbraced symbolic:", symbolic["symbolic_dimensions_checked"],
          symbolic["incentre_equal_area_K_over_Kmax_exact"])
    eps = 1.e-11
    strain = arr([1, 1, 1, 0, 0, 0])
    for a in (1., 2*np.sqrt(2.)):
        coord, bars = src.build_fn_bars(3, 2-np.sqrt(2.), 1., 1., a)
        C, rho = src.homogenize_periodic_truss(3, coord, bars)
        ratio = strain@C@strain/rho
        expected = 2*(3+2*np.sqrt(2.))/15 if a == 1. else 1.
        p.require(abs(ratio-expected) < eps and np.max(abs(C[:, 3:])) < eps
                  and C[0, 0] > C[0, 1], "F3 baseline")
        print(f"Unbraced F3 alpha={a:.12g}: K/Kmax={ratio:.12g}, C44=0 within tolerance")
    # In the pinned routine cell_edge is used only for volume. Use actual
    # Cartesian gains for the nonorthogonal lattice, and the correct volume.
    for name, cell in [("nine", p.split_family(2)), ("cube", p.cube()),
                       ("fcc_stars", p.fcc_stars())]:
        coord = arr(cell.sites)
        V = abs(float(cell.B.det()))
        bars = [(i, j, arr(cell.B)@arr(g), float(k)*np.linalg.norm(arr(cell.vector(e))))
                for e in cell.edges for i, j, g, k in [e]]
        C, rho = src.homogenize_periodic_truss(3, coord, bars, V**(1/3))
        order = [0, 1, 2, 5, 4, 3]  # upstream engineering shears xy,xz,yz
        C = C[np.ix_(order, order)]/rho
        exact, info = p.analyze(cell)
        error = np.max(abs(C-arr(exact)))
        p.require(error < eps and abs(rho*V-float(info["sum_A_L"])) < eps,
                  "source solver mismatch")
        print(f"{name}: all normalized entries within {eps:g}, observed max {error:.3g}")
        if name == "nine":
            # One arm changes area. Keep the total volume fixed by rescaling.
            i, j, g, EA = bars[-1]
            bars[-1] = (i, j, g, EA*2)
            _, bad_rho = src.homogenize_periodic_truss(3, coord, bars, V**(1/3))
            defect = [(i, j, g, EA*rho/bad_rho) for i, j, g, EA in bars]
            bad, rho2 = src.homogenize_periodic_truss(3, coord, defect, V**(1/3))
            ratio = strain@bad@strain/rho2
            p.require(abs(rho-rho2) < eps and np.isfinite(ratio) and ratio < 1-eps,
                      "failed to reject altered arm")
            print(f"altered arm at same budget: K/Kmax={ratio:.12g}, rejected by local predicate")
    print("PASS (local use of pinned solver, no upstream acceptance or hardware validation)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("incentre", type=Path)
    parser.add_argument("fibral", type=Path)
    args = parser.parse_args()
    run(args.incentre.resolve(), args.fibral.resolve())

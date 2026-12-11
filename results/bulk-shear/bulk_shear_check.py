#!/usr/bin/env python3
"""Finite checks for the split, source baseline, tensor, and controls. See PROOF.md."""
from itertools import combinations
from pathlib import Path
from subprocess import run
import sys

import sympy as s
import dual
import primal as p
from primal import M, Q, require

HERE = Path(__file__).resolve().parent


def baseline():
    # Symbolic gap and equal-area reference, no ties, no prestress.
    n, t, a = s.symbols("n t a", positive=True)
    c = s.sqrt(2)*(n-1)
    lam = a*t/(s.sqrt(2)*(1-t))
    # E=A1=1 in the ratio.
    K = 4*(n-1)*lam/(2**n*t*s.sqrt(2)*n*(n-1+lam))
    rho = 2*n*(c*t+a*(1-t))/2**n
    eff = s.cancel(K*n*n/rho)
    gap = t*(1-t)*(a-c)**2/((c*t+a*(1-t))*(c*(1-t)+a*t))
    require(s.simplify(1-eff-gap) == 0, "incorrect baseline gap")
    reference = 2*(3+2*s.sqrt(2))/15
    require(s.simplify(eff.subs({a: 1, n: 3, t: 2-s.sqrt(2)})-reference) == 0,
            "incorrect baseline reference")
    # Reconstruct physical bars at rational t=1/2, E=A1=1, A2=2sqrt(2).
    # Apply a common factor 1/sqrt(2) so both spring constants are rational.
    sites = [tuple(sign*M(e)/2) for e in p.AX for sign in (-1, 1)]
    bars = [(i, j, p.ZERO, 1) for i, j in combinations(range(6), 2) if i//2 != j//2]
    bars.extend((2*i+1, 2*i, g, 2) for i, g in enumerate(p.AX))
    U, F, D, fab = p.matrices(p.Cell(2*s.eye(3), sites, bars))
    require(U.T*D*F*p.HYDRO == s.zeros(18, 1) and fab == 4*s.eye(3), "F3 balance")
    rank = U.rank()
    require((rank, 18-rank, 15-rank) == (12, 6, 3), "F3 rank")
    require(U.row_join(F[:, 3:]).rank() == rank, "F3 off-diagonal shear")
    require(U.row_join(F*p.DEV).rank()-rank == 2, "F3 active trace-free rank")
    print("F3 unbraced: gap identity, equal-area ratio and graded t=1/2 passed, dev rank 2/5")


def local_split():
    # No periodic ansatz. Assemble all 15 displacement columns of one tetrahedron.
    B = [s.zeros(3, 1)] + [p.FCC[:, i] for i in range(3)]
    w = M([1, 1, 2, 2])/6
    P = M.hstack(*B)*w
    points = B + [P]
    pairs = list(combinations(range(4), 2))

    def axial(i, j):
        r = points[j]-points[i]
        row = s.zeros(1, 15)
        row[0, 3*i:3*i+3], row[0, 3*j:3*j+3] = -r.T, r.T
        return row/r.dot(r)

    T = M.vstack(*(axial(i, j) for i, j in pairs))
    S = M.vstack(*(axial(4, i) for i in range(4)))
    a = M([9*w[i]*w[j] for i, j in pairs])
    v = M([Q(9, 4)*w[i]*(B[i]-P).dot(B[i]-P) for i in range(4)])
    require(T.rank() == 6 and S[:, 12:].rank() == 3, "local ranks")
    require(v.T*S == a.T*T/2 and sum(v) == sum(a)/2, "star compatibility")
    H = S.T*s.diag(*v)*S + T.T*(s.eye(6)-s.diag(*a))*T/2
    Mcond = H[:12, :12] - H[:12, 12:]*H[12:, 12:].inv()*H[12:, :12]
    ratio = s.eye(6)-s.diag(*a)+a*a.T/sum(a)
    require(Mcond == T[:, :12].T*ratio*T[:, :12]/2, "variance identity")
    ev = {1: 1, Q(1, 2): 3, (23-s.sqrt(217))/52: 1, (23+s.sqrt(217))/52: 1}
    require(ratio.eigenvals() == ev, "local comparison")
    seed = T[:, :12]
    require(seed.rank() == 6, "incomplete seed strain data")
    _, F, _, _ = p.matrices(p.split_family(1))
    require(F.T*ratio*F/24 == p.analyze(p.split_family(2))[0], "local-global transfer")
    print("Local 15-DOF split: compatibility, variance and comparison constant (23-sqrt(217))/52 passed")

    # At a nonconstant 4-vertex phase partition the active complete-graph
    # differences span R^3. Partition labels are symbols, not sampled phases.
    patterns = [(0,)]
    for _ in range(3):
        patterns = [pat+(k,) for pat in patterns for k in range(max(pat)+2)]
    for z in patterns[1:]:
        active = [B[i]-B[j] for i, j in pairs if z[i] != z[j]]
        require(M.hstack(*active).rank() == 3, "Bloch phase partition")
    require(len(patterns) == 15, "partition count")
    print("FCC seed: 14/14 nonconstant phase equality partitions span R^3")
    for n in range(1, 7):
        cell = p.split_family(n)
        U, F, D, fab = p.matrices(cell)
        require(len(cell.edges) == 3*n+3 and fab == s.eye(3), "family count or budget")
        require(U.T*D*F*p.HYDRO == s.zeros(3*n, 1), "family balance")
        aug = U[:, 3:].row_join(F)
        require(aug.det() != 0, "family rank")
    print("Nested family: N=1..6, exact augmented rank 3N+3, unit fabric and balance passed")


def compare():
    for name, cell, independent in [("nine", p.split_family(2), dual.nine()),
                                    ("cube", p.cube(), dual.cube()),
                                    ("fcc_stars", p.fcc_stars(), dual.fcc())]:
        C, info = p.analyze(cell)
        c, bulk, pivots, rank, ns, budget = dual.dual(independent)
        require(C == M(c) and bulk == info["bulk"] and rank == info["Gamma_rank"]
                and ns == info["self_stresses"] and budget == info["sum_A_L"],
                f"{name}: dual mismatch")
        print(f"{name}: all 36 normalized entries agree, K={bulk}, pivots", *pivots)
    cell = p.split_family(2)
    for j in range(9):
        missing = p.Cell(cell.B, cell.sites, cell.edges[:j]+cell.edges[j+1:])
        U, F, _, _ = p.matrices(missing)
        require(U.rank() == 3 and U.row_join(F).rank() == 8, "deletion rank")
        # Losing a single bar removes a full strain constraint even after reweighting.
    # The 5D test passes for this deletion even though the mixed test fails.
    dropped = p.Cell(cell.B, cell.sites, cell.edges[1:])
    R, F, _, _ = p.matrices(dropped)
    require(R.row_join(F*p.DEV).rank() == 8, "missing mixed control's pure shear")
    mechanism = M([-3, 3, 3, 10, 0, 0])
    require(R.row_join(F*mechanism).rank() == 3, "mixed mechanism not detected")
    print("9/9 single-orbit deletions: augmented rank 8, relaxed full strain rank 5")
    # A Gamma pass alone can conceal copies of a network. Scale all Cartesian
    # bar vectors and sites by two while retaining the original period basis.
    doubled = p.Cell(cell.B, [tuple(2*M(x)) for x in cell.sites],
                     [(i, j, tuple(2*M(g)), k/4) for i, j, g, k in cell.edges])
    require(p.analyze(doubled)[0] == p.analyze(cell)[0], "doubled Gamma control")
    require(all((-1)**int(edge[2][0]) == 1 for edge in doubled.edges), "doubled phases")
    print("Doubled-gain control: same Gamma tensor, 3 zero modes at (-1,1,1) phases")


def process_checks():
    for opt in ([], ["-O"]):
        prefix = [sys.executable, "-B"] + opt

        def call(*args, reason=None):
            r = run(prefix+list(args), cwd=HERE, capture_output=True, text=True)
            if reason is None:
                require(r.returncode == 0, f"{args} failed: {r.stderr}")
            else:
                require(r.returncode == 1 and r.stderr.strip() == "REJECT: "+reason,
                        f"{args} unexpected outcome: {r.returncode} {r.stderr}")
                print("  ", *args, "exit", r.returncode, r.stderr.strip())
            return r.stdout

        print("Interpreter", "optimized" if opt else "normal")
        require(call("primal.py") == (HERE/"cells.json").read_text(), "cell receipt mismatch")
        call("dual.py")
        call("equal_area.py")
        for defect, reason in dual.DEFECTS.items():
            call("dual.py", "--defect", defect, reason=reason)
        call("equal_area.py", "--shift-pin", reason="dilatation is not balanced")


if __name__ == "__main__":
    baseline()
    local_split()
    compare()
    process_checks()
    print("PASS")

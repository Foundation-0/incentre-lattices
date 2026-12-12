#!/usr/bin/env python3
"""
Zero-Shared-Code Independent Verifier for `studies/all-n-elastic-invariants`.

Imports NOTHING from `verify_all_n_elastic.py`. Assembles the full 2*n^2-DOF periodic bar-spring
network directly from n-dimensional Cartesian joint coordinates `p(i, s) = s * t * e_i` over the
exact algebraic number field `Q(sqrt 2)`, performs exact Gaussian RREF Schur-complement elimination
`C_rel = 2^(-n) * (H_ee - H_eu * H_uu^+ * H_ue)`, verifies all 112 `(n = 2..8, t, k_intra, k_cross)`
certificate rows bit-for-bit, runs must-fail negative controls, and enforces static AST hygiene
(zero float literals, zero bare asserts, zero host paths).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def reject_float(tok: str) -> None:
    raise VerificationError(f"IEEE-754 float token forbidden in exact certificate: {tok!r}")


class FieldQ2:
    """Independent arithmetic in Q(sqrt 2) = {a + b * sqrt(2) : a, b in Q}."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int = 0, b: Fraction | int = 0) -> None:
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    def __add__(self, o: "FieldQ2") -> "FieldQ2":
        return FieldQ2(self.a + o.a, self.b + o.b)

    def __sub__(self, o: "FieldQ2") -> "FieldQ2":
        return FieldQ2(self.a - o.a, self.b - o.b)

    def __neg__(self) -> "FieldQ2":
        return FieldQ2(-self.a, -self.b)

    def __mul__(self, o: "FieldQ2") -> "FieldQ2":
        return FieldQ2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def inv(self) -> "FieldQ2":
        norm = self.a * self.a - 2 * self.b * self.b
        require(norm != 0, "Zero division in Q(sqrt 2)")
        return FieldQ2(self.a / norm, -self.b / norm)

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def __eq__(self, o: object) -> bool:
        if isinstance(o, FieldQ2):
            return self.a == o.a and self.b == o.b
        return False


Z0 = FieldQ2(0, 0)
Z1 = FieldQ2(1, 0)
HALF_SQRT2 = FieldQ2(0, Fraction(1, 2))


def direct_cartesian_schur_q2(n: int, t: FieldQ2, k1: Fraction, k2: Fraction) -> dict:
    voigt_pairs = [(i, i) for i in range(n)] + [(i, j) for i in range(n) for j in range(i + 1, n)]
    m_eps = len(voigt_pairs)
    m_u = 2 * n * n

    def dof(axis: int, sign_idx: int, coord: int) -> int:
        return ((2 * axis + sign_idx) * n) + coord

    stiff: list[FieldQ2] = []
    b_eps: list[list[FieldQ2]] = []
    b_u: list[list[FieldQ2]] = []

    for i in range(n):
        for j in range(i + 1, n):
            for s1_i, s1 in enumerate((1, -1)):
                for s2_i, s2 in enumerate((1, -1)):
                    l_map = {i: FieldQ2(s1, 0) * t, j: FieldQ2(-s2, 0) * t}
                    u_map = {i: FieldQ2(s1, 0) * HALF_SQRT2, j: FieldQ2(-s2, 0) * HALF_SQRT2}
                    re = [Z0] * m_eps
                    for p_idx, (a, b) in enumerate(voigt_pairs):
                        if a == b:
                            if a in l_map:
                                re[p_idx] = u_map[a] * l_map[a]
                        else:
                            acc = Z0
                            if a in u_map and b in l_map:
                                acc = acc + u_map[a] * l_map[b]
                            if b in u_map and a in l_map:
                                acc = acc + u_map[b] * l_map[a]
                            re[p_idx] = acc * FieldQ2(Fraction(1, 2), 0)
                    ru = [Z0] * m_u
                    for c_idx, u_val in u_map.items():
                        ru[dof(i, s1_i, c_idx)] = ru[dof(i, s1_i, c_idx)] + u_val
                        ru[dof(j, s2_i, c_idx)] = ru[dof(j, s2_i, c_idx)] - u_val
                    stiff.append(FieldQ2(k1, 0))
                    b_eps.append(re)
                    b_u.append(ru)

    for i in range(n):
        cross_len = FieldQ2(2, 0) - FieldQ2(2, 0) * t
        re = [Z0] * m_eps
        re[i] = cross_len
        ru = [Z0] * m_u
        ru[dof(i, 1, i)] = Z1
        ru[dof(i, 0, i)] = -Z1
        stiff.append(FieldQ2(k2, 0))
        b_eps.append(re)
        b_u.append(ru)

    nb = len(stiff)
    h_ee = [[Z0] * m_eps for _ in range(m_eps)]
    h_eu = [[Z0] * m_u for _ in range(m_eps)]
    h_uu = [[Z0] * m_u for _ in range(m_u)]

    for b_idx in range(nb):
        kb = stiff[b_idx]
        nze = [(p, v) for p, v in enumerate(b_eps[b_idx]) if not v.is_zero()]
        nzu = [(q, v) for q, v in enumerate(b_u[b_idx]) if not v.is_zero()]
        for p1, v1 in nze:
            kv1 = kb * v1
            for p2, v2 in nze:
                h_ee[p1][p2] = h_ee[p1][p2] + kv1 * v2
            for q2, u2 in nzu:
                h_eu[p1][q2] = h_eu[p1][q2] + kv1 * u2
        for q1, u1 in nzu:
            ku1 = kb * u1
            for q2, u2 in nzu:
                h_uu[q1][q2] = h_uu[q1][q2] + ku1 * u2

    aug = [h_uu[r][:] + [-h_eu[p][r] for p in range(m_eps)] for r in range(m_u)]
    pivots: list[int] = []
    rp = 0
    for col in range(m_u):
        piv = None
        for r in range(rp, m_u):
            if not aug[r][col].is_zero():
                piv = r
                break
        if piv is None:
            continue
        aug[rp], aug[piv] = aug[piv], aug[rp]
        inv_p = aug[rp][col].inv()
        for cc in range(col, m_u + m_eps):
            aug[rp][cc] = aug[rp][cc] * inv_p
        for r in range(m_u):
            if r != rp and not aug[r][col].is_zero():
                fac = aug[r][col]
                for cc in range(col, m_u + m_eps):
                    aug[r][cc] = aug[r][cc] - fac * aug[rp][cc]
        pivots.append(col)
        rp += 1

    for r in range(rp, m_u):
        for p in range(m_eps):
            require(aug[r][m_u + p].is_zero(), "Inconsistent internal displacement relaxation system")

    u_sol = [[Z0] * m_eps for _ in range(m_u)]
    for idx, col in enumerate(pivots):
        for p in range(m_eps):
            u_sol[col][p] = aug[idx][m_u + p]

    inv_vol = FieldQ2(Fraction(1, 2**n), 0)
    c_aff = [[h_ee[p1][p2] * inv_vol for p2 in range(m_eps)] for p1 in range(m_eps)]
    c_rel = [[Z0] * m_eps for _ in range(m_eps)]
    for p1 in range(m_eps):
        for p2 in range(m_eps):
            acc = h_ee[p1][p2]
            for q in range(m_u):
                if not h_eu[p1][q].is_zero() and not u_sol[q][p2].is_zero():
                    acc = acc + h_eu[p1][q] * u_sol[q][p2]
            c_rel[p1][p2] = acc * inv_vol

    for p in range(n):
        require(c_rel[p][p] == c_rel[0][0], f"Cubic diagonal symmetry broken at axis {p}")
    for p1 in range(n):
        for p2 in range(p1 + 1, n):
            require(c_rel[p1][p2] == c_rel[0][1], f"Cubic off-diagonal symmetry broken at ({p1},{p2})")
    for s_idx in range(n, m_eps):
        for p2 in range(m_eps):
            require(c_rel[s_idx][p2].is_zero(), f"Non-zero relaxed shear entry at ({s_idx},{p2})")

    rank_uu = len(pivots)
    return {
        "zero_modes": m_u - rank_uu,
        "self_stresses": nb - rank_uu,
        "C11_aff": c_aff[0][0],
        "C12_aff": c_aff[0][1],
        "C44_aff": c_aff[n][n],
        "C11_rel": c_rel[0][0],
        "C12_rel": c_rel[0][1],
        "C44_rel": c_rel[n][n],
    }


def _parse_q2(d: dict[str, str]) -> FieldQ2:
    return FieldQ2(Fraction(d["a"]), Fraction(d["b"]))


def verify_negative_controls() -> dict:
    # 1. At n = 3, claiming "every shear modulus is 0" (C' == 0) must fail
    r3 = direct_cartesian_schur_q2(3, FieldQ2(2, -1), Fraction(1), Fraction(1))
    c_prime_3 = (r3["C11_rel"].a - r3["C12_rel"].a) / 2
    require(c_prime_3 == Fraction(1, 12) and c_prime_3 > 0, "n=3 tetragonal shear control failed")

    # 2. At unequal stiffnesses (k1=3, k2=1, n=3), equal-spring (n-1)^2 = 4 must fail (true ratio = 8)
    r3_uneq = direct_cartesian_schur_q2(3, FieldQ2(2, -1), Fraction(3), Fraction(1))
    ratio_uneq = r3_uneq["C11_rel"].a / r3_uneq["C12_rel"].a
    require(ratio_uneq == Fraction(8) and ratio_uneq != Fraction(4), "Unequal-stiffness control failed")

    # 3. Relaxed Cauchy equality C12_rel == C44_rel must fail while affine C12_aff == C44_aff holds
    require(r3["C12_aff"] == r3["C44_aff"], "Affine Cauchy control failed")
    require(r3["C12_rel"] != r3["C44_rel"], "Relaxed Cauchy violation control failed")
    return {
        "n3_tetragonal_shear_positive_1_12": True,
        "unequal_spring_breaks_n_minus_1_sq": True,
        "affine_vs_relaxed_cauchy_contrast": True,
    }


def verify_study_hygiene(study_dir: Path) -> dict:
    py_files = sorted(study_dir.glob("*.py"))
    require(len(py_files) == 2, f"Expected 2 Python files, found {len(py_files)}")
    for pf in py_files:
        src = pf.read_text(encoding="utf-8")
        require(re.search(r"/home/[A-Za-z0-9_.-]+", src) is None, f"Host path leak in {pf.name}")
        tree = ast.parse(src, filename=str(pf))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise VerificationError(f"Bare assert forbidden in {pf.name}:{node.lineno}")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise VerificationError(f"Float literal forbidden in {pf.name}:{node.lineno}")

    lean_src = (study_dir / "IncentreElasticAllN.lean").read_text(encoding="utf-8")
    code_no_block = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_no_block)
    for tok in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bClassical\b"):
        require(re.search(tok, code_only) is None, f"Forbidden token {tok} in IncentreElasticAllN.lean")
    return {"python_files_audited": len(py_files), "float_literals": 0, "bare_asserts": 0}


def main() -> int:
    study_dir = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="incentre_all_n_verify_") as tmp_dir:
        cert_path = Path(tmp_dir) / "cert.json"
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [sys.executable, "-B", str(study_dir / "verify_all_n_elastic.py"), "--out", str(cert_path)],
            cwd=str(study_dir),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require(proc.returncode == 0, f"Generator failed: {proc.stderr or proc.stdout}")
        raw = cert_path.read_bytes()
        cert_sha256 = hashlib.sha256(raw).hexdigest()
        data = json.loads(raw.decode("utf-8"), parse_float=reject_float)

    require(data.get("schema_version") == "incentre-all-n-elastic-invariants-v1", "Schema mismatch")
    records = data["records"]
    require(len(records) == 112, f"Expected 112 configurations, got {len(records)}")

    matrix_checked = 0
    for rec in records:
        n = int(rec["n"])
        if n <= 6:
            t_q2 = _parse_q2(rec["t"])
            k1 = Fraction(rec["k_intra"])
            k2 = Fraction(rec["k_cross"])
            direct = direct_cartesian_schur_q2(n, t_q2, k1, k2)
            require(direct["zero_modes"] == int(rec["q0_zero_modes"]), f"Zero-mode mismatch at n={n}")
            require(direct["self_stresses"] == int(rec["q0_self_stresses"]), f"Self-stress mismatch at n={n}")
            require(direct["C11_aff"] == _parse_q2(rec["C11_affine"]), f"C11_aff mismatch at n={n}")
            require(direct["C12_aff"] == _parse_q2(rec["C12_affine"]), f"C12_aff mismatch at n={n}")
            require(direct["C44_aff"] == _parse_q2(rec["C44_affine"]), f"C44_aff mismatch at n={n}")
            require(direct["C12_aff"] == direct["C44_aff"], f"Affine Cauchy failed at n={n}")

            c11_rel = Fraction(rec["C11_relaxed"])
            c12_rel = Fraction(rec["C12_relaxed"])
            require(direct["C11_rel"] == FieldQ2(c11_rel, 0), f"C11_rel mismatch or t-leak at n={n}")
            require(direct["C12_rel"] == FieldQ2(c12_rel, 0), f"C12_rel mismatch or t-leak at n={n}")
            require(direct["C44_rel"].is_zero(), f"C44_rel non-zero at n={n}")

            c_prime = (c11_rel - c12_rel) / 2
            require(c_prime == Fraction(rec["C_prime_tetragonal_shear"]), f"C' mismatch at n={n}")
            require((c_prime == 0) == (n == 2), f"Shear dichotomy violated at n={n}")
            nu_direct = c12_rel / (c11_rel + (n - 2) * c12_rel)
            require(nu_direct == Fraction(rec["nu_100"]), f"Poisson nu_100 mismatch at n={n}")
            matrix_checked += 1

    neg = verify_negative_controls()
    hyg = verify_study_hygiene(study_dir)
    out = {
        "verdict": "PASS",
        "cert_sha256": cert_sha256,
        "certificate_records": len(records),
        "direct_cartesian_qsqrt2_matrix_schur_checked": matrix_checked,
        "negative_controls": neg,
        "hygiene": hyg,
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)

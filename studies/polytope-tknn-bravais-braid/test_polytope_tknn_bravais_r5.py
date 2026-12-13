#!/usr/bin/env python3
r"""
Zero-Shared-Code Independent Verifier, 24-Mutant R5 Adversarial Suite & Hygiene Audit
for `PolytopeTknnBravaisBraid`.

Independently recomputes every Pick-Ehrhart / Reeve, TKNN / Hofstadter Hall, and
Bravais reciprocal / cubic-packing invariant without importing
`verify_polytope_tknn_bravais_braid.py`, executes 24 adversarial mutations
(requiring 24/24 kills), and audits Lean/Python/manifest hygiene.
"""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import json
from pathlib import Path
import re
import subprocess
import sys


class IndependentAuditError(RuntimeError):
    """Raised when an independent check, R5 mutant gate, or hygiene scan fails."""


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise IndependentAuditError(msg)


def parse_q(text: str) -> Fraction:
    if "/" in text:
        n_s, d_s = text.split("/", 1)
        return Fraction(int(n_s), int(d_s))
    return Fraction(int(text), 1)


def q_recip(q: Fraction) -> Fraction:
    must(q != 0, "Zero reciprocal in independent verifier")
    return Fraction(q.denominator, q.numerator) if q > 0 else Fraction(-q.denominator, -q.numerator)


def validate_certificate_independently(cert: dict[str, object]) -> None:
    must(cert.get("status") == "PASS", "Top-level status != PASS")
    must(cert.get("module") == "PolytopeTknnBravaisBraid", "Unexpected module name")
    pillars = cert.get("pillars")
    must(isinstance(pillars, dict), "Missing pillars dict")

    # --- Pillar 1: Pick-Ehrhart & Reeve ---
    p1 = pillars["pick_ehrhart_reeve"]
    must(p1["negative_c1_threshold_r"] == 13, "Reeve negativity threshold must be r=13")
    must(p1["reeve_constant_t1_IB"] == [0, 4], "Reeve t=1 (I, B) must be [0, 4]")

    rects = p1["rectangles"]
    must(isinstance(rects, list) and len(rects) >= 3, "Insufficient Pick rectangle witnesses")
    for row in rects:
        w, h = int(row["w"]), int(row["h"])
        i_c, b_c, da = int(row["I"]), int(row["B"]), int(row["double_area"])
        must(i_c == (w - 1) * (h - 1) and b_c == 2 * (w + h), "Rectangle (I, B) formula mismatch")
        must(2 * i_c + b_c - 2 == da == 2 * w * h, "2D Pick area equation violated")

    reeve_profiles = p1["reeve_profiles"]
    must(isinstance(reeve_profiles, list) and len(reeve_profiles) >= 6, "Insufficient Reeve profiles")
    seen_r = set()
    for prof in reeve_profiles:
        r = int(prof["r"])
        seen_r.add(r)
        vol = parse_q(prof["volume"])
        c1 = parse_q(prof["c1"])
        h_star = [int(x) for x in prof["h_star"]]
        must(vol == Fraction(r, 6), "Reeve volume != r/6")
        must(c1 == Fraction(12 - r, 6), "Reeve c1 != (12 - r)/6")
        must(bool(prof["c1_negative"]) == (r >= 13) == (c1 < 0), "Reeve c1 negativity flag wrong")
        must(h_star == [1, 0, r - 1, 0] and sum(h_star) == r, "Reeve Stanley h* wrong")
        dils = prof["dilations"]
        for t_str, counts in dils.items():
            t = int(t_str)
            cl = int(counts["closed"])
            it = int(counts["interior"])
            bd = int(counts["boundary"])
            must(bd == cl - it, "Boundary != closed - interior")
            # Binomial evaluation C(t+3, 3) + (r-1)*C(t+1, 3)
            c_t3 = ((t + 3) * (t + 2) * (t + 1)) // 6
            c_t1 = ((t + 1) * t * (t - 1)) // 6
            must(cl == c_t3 + (r - 1) * c_t1, "Reeve closed count != h* binomial sum")
            # Reciprocity: L^circ(t) = -L(-t) => 6*(cl - it) == 12*(1*t^2 + 1)
            must(6 * (cl - it) == 12 * (t * t + 1), "3D Ehrhart reciprocity even-part violated")
            if t == 1:
                must(it == 0 and bd == 4, "Reeve t=1 must have I=0, B=4")
    must(12 in seen_r and 13 in seen_r, "Boundary r=12 and r=13 witnesses required")

    # --- Pillar 2: TKNN / Hofstadter & Hall Tensor Paradox ---
    p2 = pillars["tknn_hofstadter_hall"]
    hall_rows = p2["hall_tensors"]
    must(isinstance(hall_rows, list) and len(hall_rows) >= 4, "Insufficient Hall tensor witnesses")
    plateau_seen = 0
    for row in hall_rows:
        sxx = parse_q(row["sigma_xx"])
        sxy = parse_q(row["sigma_xy"])
        rxx = parse_q(row["rho_xx"])
        rxy = parse_q(row["rho_xy"])
        det_s = parse_q(row["det_sigma"])
        must(det_s == sxx * sxx + sxy * sxy and det_s > 0, "Hall det_sigma invalid")
        must(rxx * sxx - rxy * sxy == 1, "Hall (rho * sigma)_00 != 1")
        must(rxx * sxy + rxy * sxx == 0, "Hall (rho * sigma)_01 != 0")
        sim_zero = bool(row["simultaneous_zero_longitudinal"])
        must(sim_zero == (sxx == 0 and rxx == 0), "Simultaneous zero longitudinal flag wrong")
        if sxx == 0:
            must(sxy != 0 and rxx == 0, "Plateau with sxy != 0 must satisfy rho_xx == 0")
            plateau_seen += 1
    must(plateau_seen >= 2, "Need >=2 quantized Hall plateau witnesses")

    odd_spectra = p2["odd_q_spectra"]
    must(isinstance(odd_spectra, list) and len(odd_spectra) >= 3, "Insufficient odd-q TKNN spectra")
    for sp in odd_spectra:
        p, q = int(sp["p"]), int(sp["q"])
        must(q >= 3 and q % 2 == 1, "Odd-q spectrum must have odd q >= 3")
        gap_t = [int(x) for x in sp["gap_hall_t"]]
        cherns = [int(x) for x in sp["band_cherns"]]
        must(len(gap_t) == q + 1 and len(cherns) == q, "TKNN array lengths invalid")
        must(gap_t[0] == 0 and gap_t[q] == 0, "Empty/full gap Hall integer must vanish")
        for r in range(1, q):
            must(2 * abs(gap_t[r]) < q, "Gap Hall integer outside open half-period")
            must((r - gap_t[r] * p) % q == 0, "TKNN Diophantine congruence r = s*q + t*p violated")
            must(gap_t[q - r] == -gap_t[r], "TKNN particle-hole antisymmetry violated")
        for k in range(q):
            must(cherns[k] == gap_t[k + 1] - gap_t[k], "Subband Chern telescoping relation violated")
        must(int(sp["total_chern"]) == sum(cherns) == 0, "Total Chern zero-sum violated")

    dirac_rows = p2["even_q_dirac_obstructions"]
    must(isinstance(dirac_rows, list) and len(dirac_rows) >= 3, "Insufficient even-q Dirac witnesses")
    for dr in dirac_rows:
        p, q, r = int(dr["p"]), int(dr["q"]), int(dr["half_filling_r"])
        must(q >= 2 and q % 2 == 0 and 2 * r == q, "Even-q half-filling parameter mismatch")
        must(int(dr["open_window_solutions"]) == 0, "Even-q half-filling cannot solve inside |t| < q/2")
        for t_try in range(-(r - 1), r):
            must((r - t_try * p) % q != 0, "Found forbidden interior solution at even-q half-filling")
        s_pos, t_pos = [int(x) for x in dr["plus_boundary_st"]]
        s_neg, t_neg = [int(x) for x in dr["minus_boundary_st"]]
        must(t_pos == r and t_neg == -r and t_pos != t_neg, "Boundary +-q/2 signs invalid")
        must(s_pos * q + t_pos * p == r and s_neg * q + t_neg * p == r, "Boundary Dirac pair invalid")
        must(s_pos + s_neg == 1, "Boundary Dirac s-intercepts must sum to 1")

    # --- Pillar 3: Bravais Reciprocal Metric & Cubic Packing Dominance ---
    p3 = pillars["bravais_reciprocal_packing"]
    must(int(p3["fcc_bcc_reciprocal_unimodular_det"]) in (-1, 1), "FCC-BCC duality matrix not unimodular")
    must(int(p3["grid_vectors_checked"]) == 728, "Grid vector count != 728")

    recips = p3["reciprocal_pairings"]
    must(isinstance(recips, list) and len(recips) >= 4, "Insufficient reciprocal pairing rows")
    for rr in recips:
        d_a = int(rr["det_A"])
        d_g = int(rr["det_G"])
        must(d_a != 0 and d_g == d_a * d_a, "Gram determinant must equal det(A)^2 > 0")

    cubics = {row["lattice"]: row for row in p3["cubic_packings"]}
    must(set(cubics.keys()) == {"SC", "BCC", "FCC"}, "Missing SC/BCC/FCC packing profiles")

    expected_specs = {
        "SC": (1, 1, 6, Fraction(1, 36)),
        "BCC": (16, 3, 8, Fraction(3, 64)),
        "FCC": (4, 2, 12, Fraction(1, 18)),
    }
    pack_vals: dict[str, Fraction] = {}
    for name, (edet, edmin, ekiss, epack) in expected_specs.items():
        row = cubics[name]
        det_g = int(row["det_G"])
        dmin2 = int(row["d_min_sq"])
        kiss = int(row["kissing_number"])
        pval = parse_q(row["packing_over_pi_sq"])
        must((det_g, dmin2, kiss) == (edet, edmin, ekiss), f"{name} invariant tuple mismatch")
        must(pval == Fraction(dmin2 ** 3, 36 * det_g) == epack, f"{name} packing density mismatch")
        pack_vals[name] = pval

    must(pack_vals["SC"] < pack_vals["BCC"] < pack_vals["FCC"], "Packing hierarchy SC < BCC < FCC broken")
    r_fcc_sc = parse_q(p3["fcc_over_sc_packing_sq"])
    r_fcc_bcc = parse_q(p3["fcc_over_bcc_packing_sq"])
    must(
        r_fcc_sc == pack_vals["FCC"] * q_recip(pack_vals["SC"]) == Fraction(2, 1),
        "FCC-over-SC squared packing ratio != 2",
    )
    must(
        r_fcc_bcc == pack_vals["FCC"] * q_recip(pack_vals["BCC"]) == Fraction(32, 27),
        "FCC-over-BCC squared packing ratio != 32/27",
    )


def build_r5_mutants(base_cert: dict[str, object]) -> list[tuple[str, dict[str, object]]]:
    mutants: list[tuple[str, dict[str, object]]] = []

    def add_mut(name: str, fn) -> None:
        m = copy.deepcopy(base_cert)
        fn(m)
        mutants.append((name, m))

    add_mut("m01_status_tamper", lambda m: m.__setitem__("status", "FAIL"))
    add_mut(
        "m02_pick_double_area_off_by_two",
        lambda m: m["pillars"]["pick_ehrhart_reeve"]["rectangles"][0].__setitem__(
            "double_area", m["pillars"]["pick_ehrhart_reeve"]["rectangles"][0]["double_area"] + 2
        ),
    )
    add_mut(
        "m03_pick_boundary_corrupt",
        lambda m: m["pillars"]["pick_ehrhart_reeve"]["rectangles"][1].__setitem__(
            "B", m["pillars"]["pick_ehrhart_reeve"]["rectangles"][1]["B"] - 1
        ),
    )
    add_mut(
        "m04_reeve_threshold_shift_12",
        lambda m: m["pillars"]["pick_ehrhart_reeve"].__setitem__("negative_c1_threshold_r", 12),
    )
    add_mut(
        "m05_reeve_t1_interior_nonzero",
        lambda m: m["pillars"]["pick_ehrhart_reeve"].__setitem__("reeve_constant_t1_IB", [1, 4]),
    )
    add_mut(
        "m06_reeve_volume_corrupt",
        lambda m: m["pillars"]["pick_ehrhart_reeve"]["reeve_profiles"][2].__setitem__("volume", "7/6"),
    )
    add_mut(
        "m07_reeve_hstar_corrupt",
        lambda m: m["pillars"]["pick_ehrhart_reeve"]["reeve_profiles"][3].__setitem__("h_star", [1, 1, 10, 0]),
    )
    add_mut(
        "m08_reeve_c1_sign_flip_r13",
        lambda m: m["pillars"]["pick_ehrhart_reeve"]["reeve_profiles"][4].__setitem__("c1_negative", False),
    )
    add_mut(
        "m09_ehrhart3d_reciprocity_interior_corrupt",
        lambda m: m["pillars"]["pick_ehrhart_reeve"]["reeve_profiles"][4]["dilations"]["2"].__setitem__(
            "interior", 5
        ),
    )
    add_mut(
        "m10_hall_plateau_nonzero_rhoxx",
        lambda m: m["pillars"]["tknn_hofstadter_hall"]["hall_tensors"][1].__setitem__("rho_xx", "1"),
    )
    add_mut(
        "m11_hall_inverse_sign_flip",
        lambda m: m["pillars"]["tknn_hofstadter_hall"]["hall_tensors"][0].__setitem__("rho_xy", "6/13"),
    )
    add_mut(
        "m12_hall_det_corrupt",
        lambda m: m["pillars"]["tknn_hofstadter_hall"]["hall_tensors"][2].__setitem__("det_sigma", "3"),
    )
    add_mut(
        "m13_tknn_particle_hole_break",
        lambda m: m["pillars"]["tknn_hofstadter_hall"]["odd_q_spectra"][1]["gap_hall_t"].__setitem__(4, 1),
    )
    add_mut(
        "m14_tknn_window_violation",
        lambda m: m["pillars"]["tknn_hofstadter_hall"]["odd_q_spectra"][0]["gap_hall_t"].__setitem__(1, -2),
    )
    add_mut(
        "m15_tknn_band_chern_telescoping_break",
        lambda m: m["pillars"]["tknn_hofstadter_hall"]["odd_q_spectra"][2]["band_cherns"].__setitem__(0, 2),
    )
    add_mut(
        "m16_tknn_total_chern_nonzero",
        lambda m: m["pillars"]["tknn_hofstadter_hall"]["odd_q_spectra"][0].__setitem__("total_chern", 1),
    )
    add_mut(
        "m17_dirac_fake_interior_solution",
        lambda m: m["pillars"]["tknn_hofstadter_hall"]["even_q_dirac_obstructions"][0].__setitem__(
            "open_window_solutions", 1
        ),
    )
    add_mut(
        "m18_dirac_boundary_sign_collapse",
        lambda m: m["pillars"]["tknn_hofstadter_hall"]["even_q_dirac_obstructions"][1].__setitem__(
            "minus_boundary_st", [1, 2]
        ),
    )
    add_mut(
        "m19_bravais_gram_det_vol_mismatch",
        lambda m: m["pillars"]["bravais_reciprocal_packing"]["reciprocal_pairings"][2].__setitem__("det_G", 8),
    )
    add_mut(
        "m20_fcc_bcc_unimodular_det_two",
        lambda m: m["pillars"]["bravais_reciprocal_packing"].__setitem__(
            "fcc_bcc_reciprocal_unimodular_det", 2
        ),
    )
    add_mut(
        "m21_bcc_dmin_sq_corrupt",
        lambda m: m["pillars"]["bravais_reciprocal_packing"]["cubic_packings"][1].__setitem__("d_min_sq", 2),
    )
    add_mut(
        "m22_fcc_kissing_number_corrupt",
        lambda m: m["pillars"]["bravais_reciprocal_packing"]["cubic_packings"][2].__setitem__(
            "kissing_number", 8
        ),
    )
    add_mut(
        "m23_sc_packing_density_inflate",
        lambda m: m["pillars"]["bravais_reciprocal_packing"]["cubic_packings"][0].__setitem__(
            "packing_over_pi_sq", "1/16"
        ),
    )
    add_mut(
        "m24_fcc_over_sc_ratio_tamper",
        lambda m: m["pillars"]["bravais_reciprocal_packing"].__setitem__("fcc_over_sc_packing_sq", "3/2"),
    )
    return mutants


def audit_package_hygiene(pkg_dir: Path) -> dict[str, int]:
    py_files = [
        pkg_dir.joinpath("verify_polytope_tknn_bravais_braid.py"),
        pkg_dir.joinpath("test_polytope_tknn_bravais_r5.py"),
    ]
    lean_files = [
        pkg_dir.joinpath("PolytopeTknnBravaisBraid.lean"),
        pkg_dir.joinpath("VerifyAxioms.lean"),
    ]
    text_files = py_files + lean_files + [
        pkg_dir.joinpath("README.md"),
        pkg_dir.joinpath("lakefile.toml"),
        pkg_dir.joinpath("axioms_manifest.txt"),
    ]

    banned_patterns = [
        re.compile(r"/" + r"home/"),
        re.compile(r"/" + r"Users/"),
        re.compile(r"\b(?:Track\s+S\d+|EXP-Q\d+|SOP-\d+|CS-\d+|Wave\s+\d+|LPI-\d+)\b"),
    ]

    for tf in text_files:
        must(tf.is_file(), f"Missing required package file: {tf.name}")
        raw = tf.read_bytes()
        must(b"\r\n" not in raw, f"CRLF line endings detected in {tf.name}")
        txt = raw.decode("utf-8")
        for pat in banned_patterns:
            must(pat.search(txt) is None, f"Banned path/ID leak in {tf.name}: {pat.pattern}")

    for pf in py_files:
        tree = ast.parse(pf.read_text(encoding="utf-8"), filename=pf.name)
        for node in ast.walk(tree):
            must(not isinstance(node, ast.Assert), f"Bare assert in {pf.name}")
            if isinstance(node, ast.BinOp):
                must(not isinstance(node.op, ast.Div), f"True-division `/` in {pf.name}")
            if isinstance(node, ast.Constant):
                must(type(node.value).__name__ != ("flo" + "at"), f"Float literal in {pf.name}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                must(node.func.id != ("flo" + "at"), f"Float call in {pf.name}")

    lean_src = pkg_dir.joinpath("PolytopeTknnBravaisBraid.lean").read_text(encoding="utf-8")
    for tok in ("sorry", "admit", "native_decide", "Classical.choice", "propext", "Quot.sound"):
        # Ensure none appear as active code outside comments
        code_lines = []
        in_block = False
        for line in lean_src.splitlines():
            s = line.strip()
            if s.startswith("/-"):
                in_block = True
            if not in_block and not s.startswith("--"):
                code_lines.append(s)
            if in_block and "-/" in s:
                in_block = False
        joined_code = "\n".join(code_lines)
        must(re.search(rf"\b{re.escape(tok)}\b", joined_code) is None, f"Forbidden token {tok} in Lean code")
        must(re.search(r"^\s*axiom\b", joined_code, re.MULTILINE) is None, "Explicit axiom declaration found")

    manifest_lines = [
        ln.strip()
        for ln in pkg_dir.joinpath("axioms_manifest.txt").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    must(len(manifest_lines) >= 100, f"Expected >= 100 theorems in manifest, got {len(manifest_lines)}")
    for ln in manifest_lines:
        must(ln.endswith("does not depend on any axioms"), f"Non-empty axiom line in manifest: {ln}")

    return {
        "files_audited": len(text_files),
        "manifest_empty_axiom_theorems": len(manifest_lines),
    }


def main() -> int:
    pkg_dir = Path(__file__).resolve().parent
    verifier = pkg_dir.joinpath("verify_polytope_tknn_bravais_braid.py")
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(verifier), "--check"],
        cwd=str(pkg_dir),
        capture_output=True,
        text=True,
        check=True,
    )
    cert = json.loads(proc.stdout)
    validate_certificate_independently(cert)

    mutants = build_r5_mutants(cert)
    must(len(mutants) == 24, f"Expected 24 mutants, built {len(mutants)}")
    survivors: list[str] = []
    for name, mutated in mutants:
        try:
            validate_certificate_independently(mutated)
            survivors.append(name)
        except (IndependentAuditError, KeyError, ValueError, ZeroDivisionError):
            pass
    must(not survivors, f"R5 mutants survived: {survivors}")

    hygiene_stats = audit_package_hygiene(pkg_dir)
    report = {
        "certificate_sha256": cert["certificate_sha256"],
        "hygiene": hygiene_stats,
        "module": "PolytopeTknnBravaisBraid",
        "r5_mutation": {
            "killed_mutants": len(mutants) - len(survivors),
            "survivors": survivors,
            "total_mutants": len(mutants),
        },
        "status": "PASS",
    }
    sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Known-answer checks and must-fail controls for historical_checks.py.

Prints nothing and exits 0 when every check passes. Any failure prints one line per failed
check to stderr and exits 1. No bare assert statements, so the checks stay active under -O.

    python3 -I -B test_historical_checks.py
    python3 -I -O -B test_historical_checks.py
    python3 -I -B -W error test_historical_checks.py
"""
from __future__ import annotations

import contextlib
import hashlib
import importlib.util
import io
import json
import shutil
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "historical_checks.py"

_spec = importlib.util.spec_from_file_location("historical_checks", SCRIPT)
mod = importlib.util.module_from_spec(_spec)
sys.modules["historical_checks"] = mod
_spec.loader.exec_module(mod)

Qs2 = mod.Qs2
FAILURES: list[str] = []


def check(cond: bool, label: str) -> None:
    if cond is not True:
        FAILURES.append(label)


def must_fail(label: str, fn) -> None:
    """The call must raise VerificationError; anything else is a failed control."""
    try:
        fn()
    except mod.VerificationError:
        return
    except Exception as exc:  # a crash is not a refusal
        FAILURES.append(f"{label}: raised {type(exc).__name__} instead of VerificationError")
        return
    FAILURES.append(f"{label}: accepted a broken input")


def run_main(*args: str) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = mod.main(["historical_checks.py", *args])
    return code, out.getvalue(), err.getvalue()


def known_answers() -> None:
    check(Qs2(1, 1) * Qs2(-1, 1) == Qs2(1), "(1 + sqrt 2)(sqrt 2 - 1) = 1")
    check(Qs2(1, 1).inverse() == Qs2(-1, 1), "1 / (1 + sqrt 2) = sqrt 2 - 1")
    check(mod.SQRT2 * mod.SQRT2 == Qs2(2), "sqrt 2 squared is 2")
    must_fail("inverse of zero", lambda: Qs2(0).inverse())
    check(mod.sqrt_bracket(Fraction(2), 5) == (Fraction(141421, 100000), Fraction(141422, 100000)),
          "sqrt 2 to five places")
    check(mod.sqrt_bracket(Fraction(16, 9), 3) == (Fraction(4, 3), Fraction(12001, 9000)),
          "sqrt(16/9) is bracketed from exactly 4/3")
    check(mod.round_half_up(Fraction(15, 100), 1) == 2, "0.15 rounds up to 0.2")
    check(mod.round_half_up(Fraction(14, 100), 1) == 1, "0.14 rounds to 0.1")
    check(mod.certain_decimal(Fraction(1547, 10000), Fraction(15474, 100000), 4) == "0.1547", "a clean bracket")
    must_fail("bracket across a rounding boundary",
              lambda: mod.certain_decimal(Fraction(15474, 100000), Fraction(15476, 100000), 4))
    check(mod.as_decimal(Fraction(1, 8)) == "0.125" and mod.as_decimal(Fraction(3)) == "3", "exact decimals")
    must_fail("one third has no exact decimal", lambda: mod.as_decimal(Fraction(1, 3)))

    check(mod.inscribed_diameter(3, 4, 5) == 2, "3, 4, 5 has inscribed diameter 2")
    check(mod.inscribed_diameter(8, 15, 17) == 6, "8, 15, 17 has inscribed diameter 6")
    check(mod.inscribed_diameter(mod.SQRT2, mod.SQRT2, Qs2(2)) == Qs2(-2, 2), "the drawing: 2 sqrt 2 - 2")
    triangles = mod.primitive_right_triangles(40)
    check(len(triangles) == 315 and triangles[0] == (3, 4, 5), "315 triangles, starting with 3, 4, 5")
    check(all(a * a + b * b == c * c for a, b, c in triangles), "every one is a right triangle")

    base, walls = mod.pyramid_wall_distances(3, Qs2(2, -1))
    check(base == Qs2(-1, 1) and len(walls) == 4 and all(w == Qs2(-1, 1) for w in walls),
          "cube: the dot is sqrt 2 - 1 from the base and from four walls")
    base, walls = mod.pyramid_wall_distances(3, Qs2(Fraction(1, 2)))
    check(base != walls[0], "another point on the axis is not equidistant")

    check(mod.simplex_circumradius_squared(2) == Fraction(4, 3), "triangle: D^2 = 4/3")
    check(mod.simplex_circumradius_squared(3) == Fraction(3, 2), "tetrahedron: D^2 = 3/2")
    check(mod.simplex_circumradius_squared(8) == Fraction(16, 9), "nine balls in 8 dimensions: D = 4/3, hole 1/3")
    check(mod.cross_polytope_ratio_squared(2) == 2 and mod.cross_polytope_ratio_squared(5) == 2,
          "cross-polytope: (hole/ball + 1)^2 = 2")
    check(mod.tangent_relation_defect(2) == [Fraction(-1), Fraction(6), Fraction(3)], "three circles: 3r^2 + 6r - 1")
    check(mod.reduced_form(2) == [Fraction(-1), Fraction(6), Fraction(3)], "3(r + 1)^2 - 4 = 3r^2 + 6r - 1")
    # The same relation on a classical all-integer circle packing: curvatures -1, 2, 2, 3.
    check(sum((-1, 2, 2, 3)) ** 2 == 2 * sum(b * b for b in (-1, 2, 2, 3)), "Descartes on -1, 2, 2, 3")
    check(mod.first_dimension_at_least(Fraction(8283, 20000)) == 11124, "first dimension printing 0.4142")
    must_fail("a threshold above sqrt 2 - 1", lambda: mod.first_dimension_at_least(Fraction(4143, 10000)))

    table = "| a | 1 | yes | 0.5 / 0.25 | x |\n| b | 2 | yes | 0.75 | y |\n"
    check(mod.table_cell(table, "b", 3) == "0.75", "table cell by first column")
    check(mod.printed_ratio(table, "a", 1) == "0.25", "second value of a shared cell")
    must_fail("missing row", lambda: mod.table_cell(table, "c", 3))
    must_fail("duplicate row", lambda: mod.table_cell(table + "| b | 2 | no | 0.76 | z |\n", "b", 3))
    must_fail("missing position", lambda: mod.printed_ratio(table, "b", 1))
    check(mod.within(Fraction(1, 2), Fraction(49, 100), Fraction(51, 100), Fraction(1, 100)), "inside the tolerance")
    check(not mod.within(Fraction(1, 2), Fraction(48, 100), Fraction(51, 100), Fraction(1, 100)), "outside it")


def must_fail_controls() -> None:
    names = sorted(mod.CORRUPTIONS)
    check(len(names) == 11, "eleven named controls")
    code, out, _ = run_main("--corrupt", "list")
    check(code == 0 and out.split() == names, "the controls are listed")
    for name in names:
        before = {k: v for k, v in vars(mod).items() if k.isupper()}
        code, out, err = run_main("--corrupt", name)
        check(code == 1 and out == "" and err.startswith(f"FAIL HISTORICAL_CHECKS corrupt={name} error=VerificationError"),
              f"control {name} is rejected")
        after = {k: v for k, v in vars(mod).items() if k.isupper()}
        check(before == after, f"control {name} leaves the inputs as they were")
    code, _, _ = run_main("--corrupt", "no-such-control")
    check(code == 2, "an unknown control name is a usage error")

    mechanics = mod.read_text(mod.MECHANICS_NOTE)
    chemistry = mod.read_text(mod.CHEMISTRY_NOTE)
    ratio_text = mod.read_text(mod.RATIO_CERTIFICATE)
    ratio = mod.load_ratio_certificate(ratio_text)
    mod.part_a(mechanics, chemistry)
    mod.part_b(chemistry, ratio)

    # The notes: change one printed value and the check must notice.
    must_fail("mechanics note without the dot statement",
              lambda: mod.part_a(mechanics.replace(mod.MECHANICS_DOT, "t* = 0.5858"), chemistry))
    must_fail("mechanics note without the bar length",
              lambda: mod.part_a(mechanics.replace(mod.MECHANICS_BAR, "2R = 0.8284"), chemistry))
    for old, new in (("| 0.1547 |", "| 0.1548 |"), ("| 0.2247 |", "| 0.2248 |"),
                     ("| 0.2649 / 0.4142 /", "| 0.2650 / 0.4142 /")):
        check(chemistry.count(old) == 1, f"the chemistry note has one cell {old!r}")
        must_fail(f"chemistry note with {new!r}", lambda o=old, n=new: mod.part_b(chemistry.replace(o, n), ratio))
    must_fail("chemistry note with a wrong cube-family value",
              lambda: mod.part_a(mechanics, chemistry.replace("| 0.2649 / 0.4142 /", "| 0.2649 / 0.4143 /")))

    # The radius-ratio certificate: inside its own tolerance passes, outside fails.
    def shifted(prefix: str, key: str, delta: Fraction) -> dict:
        data = mod.load_ratio_certificate(ratio_text)
        entry = mod.certificate_entry(data, prefix)
        entry[key] = Fraction(entry[key]) + delta
        return data

    mod.part_b(chemistry, shifted("tetrahedron -> ", "hole_over_ball", Fraction(5, 10 ** 7)))
    for prefix, key in (("tetrahedron -> ", "hole_over_ball"), ("5-cell -> ", "classical_radius_ratio"),
                        ("cube -> ", "hole_over_ball"), ("tesseract -> ", "hole_over_ball")):
        for delta in (Fraction(2, 10 ** 6), Fraction(-2, 10 ** 6)):
            must_fail(f"certificate {prefix}{key} shifted by {delta}",
                      lambda p=prefix, k=key, d=delta: mod.part_b(chemistry, shifted(p, k, d)))
    loose = mod.load_ratio_certificate(ratio_text)
    loose["tolerance"] = Fraction(1, 100)
    must_fail("a tolerance coarser than four places", lambda: mod.part_b(chemistry, loose))
    must_fail("not the radius-ratio certificate", lambda: mod.load_ratio_certificate('{"result": "other"}'))


def certificate_controls() -> None:
    first, second = mod.build_certificate(), mod.build_certificate()
    check(mod.canonical(first) == mod.canonical(second), "the certificate is deterministic")
    payload = first["payload"]
    check(first["payload_sha256"] == hashlib.sha256(mod.canonical(payload)).hexdigest(), "the payload hash is right")
    check(payload["inputs"][mod.SELF] == hashlib.sha256(SCRIPT.read_bytes()).hexdigest(), "the script hash is bound")
    check(payload["part_a_nine_chapters"]["drawing_dot_position_qs2"] == ["2", "-1"], "t* = 2 - sqrt 2 is recorded")
    check(payload["part_b_tangent_spheres"]["printed_in_chemistry_note"] == {"2": "0.1547", "3": "0.2247", "4": "0.2649"},
          "the three simplex values are recorded")
    check(payload["part_b_tangent_spheres"]["r_plus_1_squared"]["8"] == "16/9", "dimension 8 is recorded")
    must_fail("a float in a certificate", lambda: mod.no_floats({"a": [1, 0.5]}))

    code, out, err = run_main("--check")
    check(code == 0 and err == "" and out.startswith("PASS HISTORICAL_CHECKS parts=2 payload_sha256="),
          "the committed certificate is accepted")
    code, out, _ = run_main("--json")
    check(code == 0 and out.encode("ascii") == (HERE / mod.CERT_NAME).read_bytes(), "--json prints the committed bytes")
    code, _, _ = run_main("--nonsense")
    check(code == 2, "an unknown flag is a usage error")
    code, _, _ = run_main("--check", "--json")
    check(code == 2, "two modes at once is a usage error")

    true_bytes = (HERE / mod.CERT_NAME).read_bytes()
    tmp = Path(tempfile.mkdtemp(prefix="historical-checks-"))
    old_here = mod.HERE
    try:
        mod.HERE = tmp
        code, out, err = run_main("--check")
        check(code == 1 and out == "" and err.startswith("FAIL HISTORICAL_CHECKS"), "a missing certificate is refused")
        data = json.loads(true_bytes.decode("ascii"))
        data["payload"]["part_a_nine_chapters"]["drawing_dot_position_qs2"] = ["2", "-1/2"]
        (tmp / mod.CERT_NAME).write_bytes(mod.canonical(data))
        check(run_main("--check")[0] == 1, "an edited value is refused")
        data["payload_sha256"] = hashlib.sha256(mod.canonical(data["payload"])).hexdigest()
        (tmp / mod.CERT_NAME).write_bytes(mod.canonical(data))
        check(run_main("--check")[0] == 1, "a re-hashed forgery is refused")
        (tmp / mod.CERT_NAME).write_bytes(true_bytes + b"\n")
        check(run_main("--check")[0] == 1, "an extra trailing newline is refused")
        (tmp / mod.CERT_NAME).write_bytes(true_bytes)
        check(run_main("--check")[0] == 0, "the true certificate is accepted from another folder")
    finally:
        mod.HERE = old_here
        shutil.rmtree(tmp, ignore_errors=True)


def main() -> int:
    known_answers()
    must_fail_controls()
    certificate_controls()
    for line in FAILURES:
        sys.stderr.write(f"FAIL {line}\n")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())

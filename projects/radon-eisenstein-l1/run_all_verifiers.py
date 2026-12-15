"""Replay all exact checks and emit a deterministic certificate beside this file."""

import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "RADON_EISENSTEIN_L1_CERT.json"
SUITES = ("spectral_gap", "eisenstein_bifurcation", "finite_l1_braid")


def main():
    suites = {}
    for name in SUITES:
        source = ROOT / f"{name}.py"
        # A fresh namespace resets the counter and works in isolated mode.
        suite = runpy.run_path(str(source), run_name="__main__")
        count = suite["CHECKS"]
        if count <= 0:
            raise RuntimeError(f"{name} ran no checks")
        suites[name] = {
            "checks": count,
            "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        }
    total = sum(s["checks"] for s in suites.values())
    if total != 10833:
        raise RuntimeError(f"Expected 10833 checks, got {total}")
    result = {"all_checks_passed": True, "total_checks": total, "suites": suites}
    CERT.write_bytes((json.dumps(result, sort_keys=True, indent=2) + "\n").encode())
    print(f"PASS: {total} checks, {CERT.name}")


if __name__ == "__main__":
    main()

"""Rebuild the exact certificate from local files. No network or dependencies."""

from hashlib import sha256
import json
from math import gcd
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def replay():
    build = run_path(str(ROOT.joinpath("layout.py")))["layout"]
    geometry = run_path(str(ROOT.joinpath("geometry.py")))
    verify = geometry["verify"]
    independent = run_path(str(ROOT.joinpath("independent.py")))["check"]
    mutations = run_path(str(ROOT.joinpath("mutations.py")))["test"]
    arithmetic = run_path(str(ROOT.joinpath("arithmetic.py")))["check"]
    require = geometry["require"]

    table = ROOT.joinpath("census.tsv").read_bytes()
    digest = sha256(table).hexdigest()
    require(digest == "73350442f829b7431e08a9da98b64fdf4576b9a916fb5e8955667c6859ab814b",
            "census digest")
    cases = {}
    for line in table.decode("ascii").splitlines()[1:]:
        n, u, v, g = map(int, line.split())
        require(n not in cases and 400 < n <= 10**6, "census row")
        cases[n] = (u, v, g)
    require(len(cases) == 200, "census size")

    def inspect(u, v, g):
        target, groups = build(u, v, g)
        return verify(u, v, g, target, sum(groups, []))

    for n, params in cases.items():
        require(inspect(*params) == n, "census witness")

    expanded = []
    for u in range(2, 10):
        for v in range(u + 1, 2 * u):
            if gcd(u, v) != 1:
                continue
            first = v + 2 * ((v - 1) // (v - u))
            for extra in (0, 1):
                g = first + extra
                n = inspect(u, v, g)
                require(independent(u, v, extra) == n, "independent expansion")
                expanded.append([u, v, g, n])
    require(len(expanded) == 54, "expansion count")
    killed = mutations(build, verify, geometry["Invalid"])
    strips, seams = arithmetic()
    payload = {
        "census": {"count": len(cases), "min": min(cases), "max": max(cases),
                   "sum": sum(cases), "tsv_sha256": digest},
        "expanded_u_v_g_N": expanded,
        "expanded_tiles": sum(row[-1] for row in expanded),
        "crosschecks": len(expanded),
        "mutations": killed,
        "seam_checks": seams,
        "strip_checks": strips,
        "checks_total": len(cases) + len(expanded) + len(killed) + seams + strips,
    }
    return {"payload": payload, "sha256": sha256(canonical(payload)).hexdigest()}


if __name__ == "__main__":
    print(canonical(replay()).decode("ascii"))

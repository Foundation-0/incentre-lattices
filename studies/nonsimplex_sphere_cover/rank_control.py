"""Shared-index calibration for the dyadic rank inequality. See REPORT.md."""
from fractions import Fraction as Q
import json
import math
from pathlib import Path
import runpy


def rank(rows):
    basis = {}
    for row in rows:
        y = list(map(Q, row))
        for j in range(len(y)):
            val = y[j]
            if not val:
                continue
            if j not in basis:
                basis[j] = [x / val for x in y]
                break
            y = [x - val*z for x, z in zip(y, basis[j])]
    return len(basis)


def compare(tile, m, bits, r=128, q=8):
    # Repeat the m by m tile down the diagonal. Off-block entries are zero.
    unit = 1 << bits
    rows = [[round(float(x)*unit) for x in row] for row in tile]
    e2 = Q(sum((x - unit*(i == j))**2 for i, row in enumerate(rows)
               for j, x in enumerate(row)), m*unit**2)
    observed = rank(rows) * (r // m)
    lower = None
    if e2 < 1:
        penalty = math.log2(1 + math.sqrt(e2 / (1-e2)))
        bound = float(1-e2)*r*(q-penalty)/(q+bits)
        if observed < bound:
            raise ValueError("rank control failed")
        lower = round(bound, 6)
    return [bits, str(e2), observed, lower]


def main():
    # A dependent row must disappear after eliminating its leading entry.
    if rank([[1, 1], [1, 1]]) != 1 or rank([[1, 1], [1, 0]]) != 2:
        raise ValueError("rank regression")
    driver = runpy.run_path(str(Path(__file__).with_name("bench_smollm2_sphere.py")))
    output = {}
    for m in (4, 8):
        books = driver["codebooks"](m)
        for method in ("axis", "cover", "axis2", "cover2", *books):
            x = driver["np"].eye(m, dtype="f")
            tile = driver["quantize"](x, m, method, 3*m, books)
            curve = [compare(tile, m, b) for b in (0, 1, 2, 4, 8, 16)]
            for b, _, observed, _ in curve:
                rounded = driver["np"].rint(tile.astype("d")*(1 << b))
                if observed != (128 // m) * driver["np"].linalg.matrix_rank(rounded):
                    raise ValueError("independent rank check failed")
            output[f"{m}/{method}"] = curve
    print(json.dumps(dict(columns=["b", "epsilon_squared", "rank", "lower_bound"],
                          q=8, r=128, curves=output), sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()

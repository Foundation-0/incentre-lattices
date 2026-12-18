"""Intersect a sufficient condition with two pinned tables from Vico Bonfioli."""

from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import sys

OPEN = "21b19e45eaea6d887093bc353f1a64521914795755e8d7154d3d71f0eecf01a0"
UPDATE = "5ec50e6ff1b2d886874e9eaa95c5021047f296d598bb9b0a674040392390eaa0"
LIMIT = 10**6


def read(path, expected):
    data = Path(path).read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"Unexpected input digest for {path}")
    return data.decode("utf-8").splitlines()[1:]


def intersection(table, update):
    pool = {int(x) for x in read(table, OPEN) if int(x) > 400}
    pool.difference_update(int(x.split("\t")[0]) for x in read(update, UPDATE))
    found = {}
    u = 2
    while (2 * u + 1) * (u + 1)**2 <= LIMIT:
        for v in range(u + 1, 2 * u):
            if gcd(u, v) == 1:
                b = v**2 - u**2
                first = v + 2 * ((v - 1) // (v - u))
                for g in range(first, isqrt(LIMIT // b) + 1):
                    n = b * g**2
                    if n in pool:
                        found.setdefault(n, (u, v, g))
        u += 1
    return "N\tu\tv\tg\n" + "".join(
        f"{n}\t{u}\t{v}\t{g}\n" for n, (u, v, g) in sorted(found.items())
    )


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Usage: census.py undecided_6.0.txt TABLE_v8.1.tsv")
    sys.stdout.write(intersection(*sys.argv[1:]))

"""Replay the arithmetic independently of the Lean rows. Python 3.9+."""
import argparse
import json
from collections import defaultdict
from fractions import Fraction
from math import isqrt, lcm
from pathlib import Path

CERT = Path(__file__).with_name("POLYCUBE_UPPER_COVER_PRIME_GAPS_CERT.json")


class Audit:
    def __init__(self):
        self.checks = 0

    def check(self, condition, context):
        self.checks += 1
        if not condition:
            raise ValueError(context)


def cover(n, audit):
    e = n // 12
    low = 6 * (e + 1)**2 * (n - 8*e - 10) + 3*n + 18
    high = ((n+8)//3) * ((n+9)//3) * ((n+10)//3)
    audit.check(low <= high, ("empty", n))
    # Half-open intervals. Store the true top for the last two gaps.
    events = defaultdict(list)
    events[low] = []
    events[high+1] = []
    for b in range(6, n-3):
        s = n + 2 - b
        a = s // 2
        k = isqrt(s-2) + 1
        if not 3 <= k <= a:
            continue
        left = max(low, b * (k+2) * (s-k+4))
        top = b * (a+3) * (s-a+3)
        if left <= top:
            audit.check(s <= k*k+1 and top <= high, ("band", n, b))
            events[left].append((b, top))
            events[top+1].append((b, None))

    active = {}
    cuts = sorted(events)
    residual = covered = 0
    for left, stop in zip(cuts, cuts[1:]):
        for b, top in events[left]:
            if top is None:
                del active[b]
            else:
                active[b] = top
        audit.check(active, ("no band", n, left))
        # All failing even moduli must divide the same even neighbor.
        period = 1
        for b in active:
            if b % 2 == 0:
                period = lcm(period, b)
                if period > stop + 1:
                    break
        else:
            # Outside these two progressions the widest modulus works.
            base = max(active)
            for offset in (1, 2):
                start = left + (-left-offset) % base
                for t in range(start, stop, base):
                    residual += 1
                    audit.check(any(top-t <= 2 or (-t) % b not in (1, 2)
                                    for b, top in active.items()), ("gap", n, t))
        covered += stop-left
    audit.check(covered == high-low+1, ("partition", n))
    return covered, len(cuts)-1, residual


def sweep(first, last, audit):
    counts = [cover(n, audit) for n in range(first, last+1)]
    pairs, intervals, residual = map(sum, zip(*counts))
    return dict(first=first, last=last, pairs=pairs, intervals=intervals,
                residual_tests=residual, gaps=0)


def rectangle(value, minimum):
    return any(value % d == 0 and value // d >= 3
               for d in range(minimum, isqrt(value)+1))


def parameters(n):
    return ((n+4) % 4 == 0 and (n+4)//4 >= 4
            or (n+6) % 4 == 0 and (n+6)//4 >= 5
            or (n+3) % 2 == 0 and rectangle((n+3)//2, 2)
            or (n+5) % 2 == 0 and rectangle((n+5)//2, 3)
            or (n+4) % 3 == 0 and rectangle((n+4)//3, 3))


def prime_sweep(limit, audit):
    prime = bytearray([1]) * (limit+1)
    prime[:2] = bytes(2)
    for d in range(2, isqrt(limit)+1):
        if prime[d]:
            for multiple in range(d*d, limit+1, d):
                prime[multiple] = 0
    exceptions = []
    for n in range(12, limit+1):
        triple = ((n+3)//2, (n+5)//4, (n+4)//3)
        exceptional = ((n+3) % 2 == (n+5) % 4 == (n+4) % 3 == 0
                       and all(prime[p] for p in triple))
        audit.check(exceptional != parameters(n), ("families", n))
        if exceptional:
            audit.check(n >= 119 and n % 24 == 23, ("residue", n))
            exceptions.append([n, *triple])
    audit.check(len(exceptions) == 49 and exceptions[:2] ==
                [[119, 61, 31, 41], [839, 421, 211, 281]], "exceptions")
    return dict(first=12, last=limit, count=len(exceptions),
                columns=["n", "p", "q", "r"], exceptions=exceptions)


def certificate():
    audit = Audit()
    ranges = [sweep(a, b, audit) for a, b in ((143, 143), (144, 511), (512, 1024))]
    primes = prime_sweep(100000, audit)
    volumes = {}
    for n, numerator in ((119, 365), (143, 437)):
        volume = Fraction(6*n+16, 6)
        audit.check(volume == Fraction(numerator, 3), ("volume", n))
        volumes[str(n)] = str(volume)
    audit.check(143+4 == 3*7*7 and parameters(143), "square witness")
    return dict(upper_cover=ranges, triple_prime=primes, hull_at_16=volumes,
                factors_143=[7, 7], checks=audit.checks, failures=0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the certificate")
    args = parser.parse_args()
    result = certificate()
    data = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
    if args.write:
        CERT.write_bytes(data)
    if CERT.read_bytes() != data:
        raise SystemExit("certificate mismatch")
    print(json.dumps(result, sort_keys=True))

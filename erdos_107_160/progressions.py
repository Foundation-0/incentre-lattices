"""One insertion with substitutions, and power maps on residue classes."""

from itertools import combinations
from math import isqrt

# Scott Schluer, CC BY 4.0. Source and changes are specified in finite.md.
SEED = "0354041163505723766300211544724267655430352670377011462612254243350534415416075103677127246002737"


def intervals(n):
    for d in range(1, (n-1)//3+1):
        for a in range(n-3*d):
            yield (a, a+d, a+2*d, a+3*d)


def repeated(word, edge):
    return sum(word[i] == word[j] for i, j in combinations(edge, 2))


def extensions():
    n = len(SEED)+1
    edges = list(intervals(n))
    by_vertex = [[edge for edge in edges if i in edge] for i in range(n)]
    alphabet = '01234567'
    found = []
    visits = [0]*5

    def visit(left, bad, fixed):
        visits[left] += 1
        if not bad:
            if left:
                raise AssertionError("a shorter repair exists")
            found.append([slot+1, ''.join(word)])
            return
        if not left:
            return
        disjoint = set()
        cost = 0
        branch = None
        for edge in sorted(bad):
            free = [i for i in edge if i not in fixed]
            if len({word[i] for i in edge if i in fixed}) + len(free) < 3:
                return
            if disjoint.isdisjoint(free):
                cost += 3-len({word[i] for i in edge})
                if cost > left:
                    return
                disjoint.update(free)
            if branch is None or len(free) < len(branch):
                branch = free
        for i in branch:
            fixed = fixed | {i}  # previous options must retain their original labels
            keep = {edge for edge in bad if i not in edge}
            if left == 1 and keep:
                continue
            original = word[i]
            for label in alphabet:
                if label != original:
                    word[i] = label
                    new = {e for e in by_vertex[i] if repeated(word, e) > 1}
                    visit(left-1, keep | new, fixed)
            word[i] = original

    for slot in range(n):
        for label in alphabet:
            word = list(SEED[:slot]+label+SEED[slot:])
            visit(4, {e for e in edges if repeated(word, e) > 1}, {slot})
    return sorted(found), visits


def distinct_starts(p, index):
    """Test all six choices of positions for a collision off zero."""
    order = (p-1)//index
    if order == 1:
        return True
    for base in range(2, p):
        generator = pow(base, index, p)
        element = generator
        seen = set()
        for r in range(1, order):
            if element == 1:
                break
            u = pow(element-1, -1, p)
            seen.update((u, (u-1) % p, (u-2) % p, 2*u % p, (2*u-1) % p, 3*u % p))
            if len(seen) != 6*r:
                return False
            element = element*generator % p
        else:
            return True
    raise AssertionError("missing generator")


def palette(p, index):
    m = (p-1)//index
    if not distinct_starts(p, index):
        return None
    # Zero can share any nonzero colour only if each remaining triple is rainbow.
    triples = ((1, 2, 3), (-1, 1, 2))
    counts = [len({pow(x, m, p) for x in t}) for t in triples]
    if min(counts) < 2:
        return None
    return index + int(min(counts) < 3)


def frontier(limit):
    stop = (limit+1)**4
    primes = bytearray([1])*stop
    for f in range(2, isqrt(stop-1)+1):
        if primes[f]:
            primes[f*f::f] = bytes((stop-1-f*f)//f+1)
    tried = survived = valid = 0
    maxima = {}
    for index in range(2, limit+1, 2):
        for p in range(index+1, (index+1)**4, 2*index):
            if p < 5 or not primes[p]:
                continue
            tried += 1
            m = (p-1)//index
            if m*m > p and (m*m-p)**2 > (p-m)**3:
                continue
            survived += 1
            colours = palette(p, index)
            if colours is not None:
                valid += 1
                maxima[colours] = max(maxima.get(colours, (0, 0)), (p, m))
    best = 0
    table = []
    for colours, (p, m) in sorted(maxima.items()):
        if p > best:
            table.append([colours, p, m])
            best = p
    return dict(tried=tried, survived=survived, valid=valid, records=table)


def power_word(p, m, colours):
    if p < 5 or any(p % i == 0 for i in range(2, isqrt(p)+1)) or (p-1) % m:
        raise AssertionError("domain")
    index = (p-1)//m
    if m % 2 == 0 or palette(p, index) != colours:
        raise AssertionError("invalid cosets")
    word = [pow(i, m, p) for i in range(p)]
    if colours == index:
        word[0] = 1
    return word


def interval_words():
    # The three longer inputs here are Schluer's unaltered data.
    return {3: "001210210122", 4: "0201312320133212013001",
            5: "14331042040121332041403213122404100",
            6: "25432015401201033454321154140023253341254110304302520"}

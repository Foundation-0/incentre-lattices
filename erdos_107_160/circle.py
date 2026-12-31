"""Exhaust the small capacities in the circular expansion rule."""

from math import comb


def test_capacity(s, r):
    """Count partial assignments visited in an exclusion of mass > 2^(s-1)."""
    limit = 1 << (s-1)
    tail = [sum(comb(s-1, j) for j in range(h)) for h in range(s+1)]
    subsets = range(1 << r)
    initial = [s-mask.bit_count() for mask in subsets]
    choices = []
    for i in range(r):
        others = (1 << r)-1-(1 << i)
        weights = [(0, 1, h, tail[h]) for h in range(1, s+1)]
        for cut in range(1, r-1):
            side = sum(1 << ((i+j) % r) for j in range(1, cut+1))
            for a in range(2, s-1):
                for b in range(2, s-a+1):
                    weights.append((side, a, b, comb(a+b-2, a-1)))
        options = []
        for side, a, b, value in weights:
            extra = []
            for mask in subsets:
                if mask & (1 << i):
                    bonus = max(a if not (mask & (others ^ side)) else 1,
                                b if not (mask & side) else 1)-1
                    if bonus > initial[mask]:
                        break
                    if bonus:
                        extra.append((mask, bonus))
            else:
                options.append((value, extra))
        choices.append(sorted(options, key=lambda pair: -pair[0]))

    visits = [0]*(r+1)

    def search(i, slack, mass, cap):
        visits[i] += 1
        if i == r:
            raise AssertionError("excess circular mass")
        for value, extra in choices[i]:
            if value > cap:
                continue
            remaining_cap = value if i == 0 else cap
            if mass+value+(r-i-1)*remaining_cap <= limit:
                break
            if any(slack[j] < bonus for j, bonus in extra):
                continue
            after = slack.copy()
            for j, bonus in extra:
                after[j] -= bonus
            search(i+1, after, mass+value, remaining_cap)

    search(0, initial, 0, limit)
    return visits

"""Exact four-site laws on KG(10,4) and KG(16,7). Standard library only.

The data concern one extra name per site from a palette of three.
The second table also gives a positive semidefinite pair law.
See Saving-Laws.md for the argument, including all larger ranks.
"""

from collections import Counter
from itertools import combinations, permutations
from math import comb

PAIRS = tuple(combinations(range(4), 2))
TRIPLES = tuple(combinations(range(4), 3))
OPPOSITES = ((0, 5), (1, 4), (2, 3))

# The diagonal is the denominator. Keys list the three sorted pair overlaps
# followed by the triple overlap. Unlisted triple coincidences are zero.
P4 = (0, 2, 3, 5, 9)
T4 = {1131: 1, 1231: 1, 2231: 1, 2232: 1, 2332: 2, 3332: 3, 3333: 3}

P7 = (0, 25228, 51980, 83472, 119232, 158596, 203224, 262556)
T7 = {
    1141: 4216, 1151: 11568, 1160: 1874, 1161: 17876, 1231: 3176,
    1241: 10528, 1250: 1957, 1251: 16788, 1261: 22314, 1330: 1088,
    1331: 10480, 1340: 1088, 1341: 16788, 1351: 24140, 1441: 24057,
    2221: 2219, 2231: 9440, 2232: 4875, 2240: 786, 2241: 15617,
    2242: 15792, 2250: 2477, 2251: 21226, 2252: 27578, 2261: 26752,
    2262: 39102, 2330: 869, 2331: 15700, 2332: 12485, 2340: 3001,
    2341: 22969, 2342: 25101, 2351: 26359, 2352: 36756, 2362: 48673,
    2441: 26228, 2442: 36756, 2452: 49503, 3330: 4434, 3331: 23052,
    3332: 21794, 3333: 21619, 3340: 14335, 3341: 23882, 3342: 34279,
    3343: 34235, 3351: 33711, 3352: 46196, 3353: 49372, 3362: 56025,
    3363: 66422, 3441: 33580, 3442: 47026, 3443: 47026, 3452: 56724,
    3453: 61988, 3463: 79038, 3553: 79038, 4441: 49158, 4442: 54293,
    4443: 58301, 4444: 58301, 4452: 68296, 4453: 74604, 4454: 74604,
    4463: 90610, 4464: 96835, 4553: 90610, 4554: 90610, 4564: 112924,
    5553: 106616, 5554: 106616, 5555: 106616, 5564: 128930, 5565: 128930,
    5665: 151244, 6665: 173558, 6666: 173558,
}


def splits(cells, size):
    """Split each cell by the next site, preserving its total size."""
    if not cells:
        if size == 0:
            yield ()
        return
    lower = max(0, size - sum(cells[1:]))
    for take in range(lower, min(cells[0], size) + 1):
        for rest in splits(cells[1:], size - take):
            yield (take,) + rest


def types(k):
    # Components of a tuple count points with each membership mask.
    known = {(k+2, k)}
    for r in (1, 2, 3):
        permutations_of_masks = [
            tuple(sum(1 << p[i] for i in range(r+1) if mask >> i & 1)
                  for mask in range(1 << (r+1)))
            for p in permutations(range(r+1))
        ]
        extended = set()
        for cells in known:
            for part in splits(cells, k):
                if any(sum(x for mask, x in enumerate(part) if mask >> i & 1) == k
                       for i in range(r)):
                    continue  # same site twice
                new = tuple(a-b for a, b in zip(cells, part)) + part
                extended.add(min(tuple(new[m] for m in p) for p in permutations_of_masks))
        known = extended
    return known


def check_four(cells, pair, triple):
    def overlap(indices):
        mask = sum(1 << i for i in indices)
        return sum(x for m, x in enumerate(cells) if m & mask == mask)

    sizes = {e: overlap(e) for e in PAIRS}
    p = {e: pair[sizes[e]] for e in PAIRS}
    u = {}
    for t in TRIPLES:
        a, b, c = sorted(sizes[e] for e in combinations(t, 2))
        u[t] = triple.get(1000*a + 100*b + 10*c + overlap(t), 0)
        if a == 0:
            assert u[t] == 0
    v = {e: sum(u[t] for t in TRIPLES if set(e) <= set(t)) for e in PAIRS}
    # x is three times the numerator of the mass on the single block.
    deficit = pair[-1] - sum(p.values()) + 2*sum(u.values())
    x = max(0, deficit, *(3*(v[e]-p[e]) for e in PAIRS))
    assert 0 <= x <= 3*min(u.values())
    capacity = {e: 3*(p[e]-v[e]) + x for e in PAIRS}
    assert min(capacity.values()) >= 0
    # All masses below use the common denominator 3*pair[-1].
    remaining = 3*(x-deficit)
    y = {}
    for i, j in OPPOSITES:
        a, b = PAIRS[i], PAIRS[j]
        y[a] = y[b] = min(remaining, capacity[a], capacity[b])
        remaining -= y[a]
    assert remaining == 0 and min(y.values()) >= 0
    # Rebuild the complete probability mass function. A block of four,
    # a triple plus singleton, two pairs, or a pair plus two singletons.
    exactly_three = {t: 3*u[t]-x for t in TRIPLES}
    exactly_pair = {e: capacity[e]-y[e] for e in PAIRS}
    assert min(exactly_three.values()) >= 0 and min(exactly_pair.values()) >= 0
    assert x + sum(exactly_three.values()) + sum(exactly_pair.values()) + sum(y.values())//2 == 3*pair[-1]
    for e in PAIRS:
        assert x + sum(exactly_three[t] for t in TRIPLES if set(e) <= set(t)) + y[e] + exactly_pair[e] == 3*p[e]
    return x


def spectrum(pair):
    k = len(pair)-1
    coeff = [sum((-1)**(i-j) * comb(i, j) * pair[j] for j in range(i+1))
             for i in range(k+1)]
    return [sum(coeff[i] * comb(k-r, i-r) * comb(2*k+2-i-r, k-i)
                for i in range(r, k+1)) for r in range(k+1)]


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for k, pair, triple, count in ((4, P4, T4, 210), (7, P7, T7, 5257)):
        patterns = types(k)
        assert len(patterns) == count
        all_equal = Counter(check_four(t, pair, triple) for t in patterns)
        print(k, len(patterns), 'types,', len(all_equal), 'different all-equal masses')
        eigen = spectrum(pair)
        print('Eigenvalue numerators', eigen)
        if k == 7:
            assert min(eigen) >= 0 and 3*eigen[0] >= pair[-1]*comb(16, 7)
        else:
            assert eigen[-1] == -1


if __name__ == '__main__':
    main()

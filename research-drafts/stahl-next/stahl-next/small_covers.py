"""Three eight-cover profiles, with and without signed coefficients. See Small-Covers.md."""
from collections import Counter
from itertools import combinations

from mixed_lists import partitions
from witt_period import BASE

# One mask per translation orbit. Only the first orbit is doubled.
REPS = (31, 115, 117, 118, 358, 362, 364, 370, 372, 422, 426, 428, 434, 440,
        454, 458, 460, 468, 472, 817, 820, 849, 856, 866, 872, 1361, 1362,
        1380, 1384, 1633, 1634)


def signed_cover():
    weights = Counter()
    for a in combinations(range(11), 5):
        j = sum(i < 4 for i in a)
        weights[sum(1 << i for i in a)] = (-4, 1, 0, 0, 3)[j]
    weights[15 | (1 << 11)] += 23
    assert sum(weights.values()) == 100
    for b in BASE:
        for i in range(11):
            weights[sum(1 << ((int(x) + i) % 11) for x in b)] -= 1
    return weights


def translate(x, t):
    def image(j):
        if j < 4:
            return j ^ (t & 3)
        return 4 + ((j - 4) ^ t)
    return sum(1 << image(j) for j in range(12) if x >> j & 1)


def cyclic_cover():
    # Rotate the last eight points, keeping the distinguished four fixed.
    reps = (31, 115, 117, 121, 179, 213, 214, 279, 316, 369, 409,
            410, 465, 597, 598, 604, 626, 692, 824, 976, 1362, 1368)
    weights = Counter()
    for x in reps:
        orbit = {sum(1 << (j if j < 4 else 4 + (j-4+t) % 8)
                     for j in range(12) if x >> j & 1) for t in range(8)}
        assert min(orbit) == x and orbit.isdisjoint(weights)
        for z in orbit:
            weights[z] = 2 if x in (692, 1362) else 1
    assert len(weights) == 156 and min(weights.values()) == 1
    return weights


def positive_cover():
    weights = Counter()
    for x in REPS:
        group = {translate(x, t) for t in range(8)}
        assert min(group) == x and group.isdisjoint(weights)
        for z in group:
            weights[z] = 2 if x == 31 else 1
    assert len(weights) == 224 and min(weights.values()) == 1
    return weights


def check(weights, h, total):
    assert all(x < 4096 and x.bit_count() == 5 for x in weights)
    assert sum(weights.values()) == total
    # At most two matched edges can lie inside a site.
    pairs, fours = Counter(), Counter()
    for x, weight in weights.items():
        bits = [1 << i for i in range(12) if x >> i & 1]
        for y in combinations(bits, 2):
            pairs[sum(y)] += weight
        for y in combinations(bits, 4):
            fours[sum(y)] += weight
    counts = Counter()
    for m in partitions(list(range(12))):
        edges = [(1 << i) | (1 << j) for i, j in m]
        n = total - sum(pairs[e] for e in edges)
        n += sum(fours[e | f] for e, f in combinations(edges, 2))
        assert n == h + 8*(sum(e < 16 for e in edges) == 2)
        counts[n] += 1
    assert counts == {h: 10080, h+8: 315}
    print("Total", total, "profile", dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check(signed_cover(), 8, 34)
    check(cyclic_cover(), 40, 166)
    check(positive_cover(), 56, 232)

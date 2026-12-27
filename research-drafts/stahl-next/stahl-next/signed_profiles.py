"""Signed five-set weights and their complete matching profiles. See Signed-Profiles.md."""
from collections import Counter
from itertools import combinations

from mixed_lists import partitions
from small_covers import signed_cover

# Each entry has permutation generators, then one weight for each orbit,
# in increasing order of its smallest five-set mask.
DATA = {
    1: ((
        (2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 10, 11),
    ), (
        2, 2, 1, 0, 1, 1, 3, 3, 2, 3, 1, 4, 1, 1, 1, 1, 4, 0, 1, 1, 1, 2, 1, 2, 1, 1, 0, 1,
        1, 1, 2, 0, 2, 0, 1, 3, 3, 0, 1, 1, 2, 0, 0, 0, -1, 3, 1, 1, 2, 1, 1, 7, -1, 0, -1,
        0, 0, 0, -1, -2, 0, -1, 0, -3, -1, 0, 2, 1, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1,
        -1, -1, -2, -1, -2, -1, -1, -1, -1, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0, 2, -1, 0, -1,
        0, 1, 1, -1, -2, -1, 2, 0, -1, -1, -1, 0, 0, 0, -1, -1, 0, 0, -1, 1, 1, 1, -2, 1, 1,
        1, 2, 1, -1, 0, -1, 0, -1, 0, -3, -1, -2, 0, -3, -1, -1, -3, -2, 0, -2, -4, -4, -3,
        -3, -1, -2, -1, -1, -1, -3, -2, -3,
    )),
    2: ((
        (3, 0, 4, 1, 5, 2, 6, 7, 8, 9, 10, 11),
        (2, 1, 0, 3, 6, 5, 4, 7, 8, 9, 10, 11),
        (4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 10, 11),
        (0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 7),
    ), (
        0, 0, 2, 0, 0, -3, 0, 0, 1, -2, 10,
    )),
    4: ((
        (1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11),
        (0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11),
        (0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11),
        (1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11),
        (0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11),
        (0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11),
    ), (
        -5, 1, 1, 2, -3, -12, 3, 3, -2, -2, 9, -8, -1, 2, -1, 1, 1, 0, -4, -4, 1, 0, 0, 1,
        0, -2, 8, -2, 2, 2, 0, 2, 3, 6, -1, -1, 0, 2, 3, -6, -1, 3, -3, -5, -2, 4, 0, -9, 1,
        4, -1, 1, -6, 6, 2, -3, 1, 1, -7, 2, 3, -2, 0, 0, -2, -3, 1, -2, -1, -1, -4, 0, 0,
        -2, -1, 0, 3, 1, -1, 1, 3, -4, 0, 0,
    )),
}


def realize(h):
    generators, weights = DATA[h]
    left = {sum(1 << i for i in a) for a in combinations(range(12), 5)}
    result = {}
    for p in generators:
        assert sorted(p) == list(range(12))
    for w in weights:
        pending = [min(left)]
        left.remove(pending[0])
        for s in pending:
            result[s] = w
            for p in generators:
                t = sum(1 << p[i] for i in range(12) if s >> i & 1)
                if t in left:
                    left.remove(t)
                    pending.append(t)
    assert not left and len(result) == 792
    return result


def designs():
    pairs = [3 << (2*i) for i in range(6)]
    return {
        1: {x | y for x, y in combinations(pairs, 2)},
        2: {sum(1 << i for i in range(7) if ((i+1) & j).bit_count() % 2)
            for j in range(1, 8)},
        4: {15, 15 << 4, 15 << 8},
        8: {15},
    }


def check():
    families = designs()
    weights = {h: realize(h) for h in DATA}
    weights[8] = signed_cover()
    counts = {h: Counter() for h in weights}
    for h, d in families.items():
        assert len(d) == 16//h - 1 and all(x.bit_count() == 4 for x in d)
        assert sum(weights[h].values()) == 4*h + 2
    # Directly generate all 192 retained sites from each matching.
    for m in partitions(list(range(12))):
        edges = [(1 << i) | (1 << j) for i, j in m]
        events = {e | f for e, f in combinations(edges, 2)}
        rows = [0]
        for i, j in m:
            rows = [x | (1 << p) for x in rows for p in (i, j)]
        sites = {x & ~e for e in edges for x in rows}
        assert len(sites) == 192
        for h, d in families.items():
            r = sum(weights[h].get(s, 0) for s in sites)
            assert r == h*(1 + len(events & d))
            counts[h][r] += 1
    for h, c in counts.items():
        assert sum(c.values()) == 10395 and min(c) == h
        print(h, sum(weights[h].values()), dict(sorted(c.items())))
    for h in (1, 2, 3, 4, 5, 8, 9, 10):
        parts = [w for p, w in weights.items() if h & p]
        total = sum(sum(w.values()) for w in parts)
        deficit = -min(sum(w.get(x, 0) for w in parts) for x in range(4096))
        print(h, total, "sufficient t", 12*deficit)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()

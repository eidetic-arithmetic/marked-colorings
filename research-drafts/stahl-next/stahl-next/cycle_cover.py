"""Direct check of the sixteen parity classes in Cycle-Cover.md."""

from collections import Counter, defaultdict
from itertools import combinations
from math import comb


def matchings(points):
    if not points:
        yield ()
        return
    i = points[0]
    for k in range(1, len(points)):
        j = points[k]
        for rest in matchings(points[1:k] + points[k + 1:]):
            yield ((1 << i) | (1 << j),) + rest


def main():
    pts = range(12)
    edge = [(1 << i) | (1 << j) for i, j in combinations(range(5), 2)] + [0, 0]
    stars = [sum(1 << i for i in pts if edge[i] & (1 << v)) for v in range(5)]
    families = defaultdict(list)
    for block in combinations(pts, 5):
        parity = 0
        for i in block:
            parity ^= edge[i]
        families[parity].append(sum(1 << i for i in block))
    assert len(families) == 16
    assert sum(map(len, families.values())) == comb(12, 5)
    for parity, blocks in families.items():
        assert len(blocks) == 52 - parity.bit_count()

    # A bit per site. For each pair, keep all sites avoiding that pair.
    ordered = [s for blocks in families.values() for s in blocks]
    ranges = {}
    offset = 0
    for parity, blocks in families.items():
        ranges[parity] = ((1 << len(blocks)) - 1) << offset
        offset += len(blocks)
    avoid = {}
    for i, j in combinations(pts, 2):
        pair = (1 << i) | (1 << j)
        avoid[pair] = sum(1 << k for k, s in enumerate(ordered) if s & pair != pair)

    tally = Counter()
    omissions = Counter()
    for m in matchings(list(pts)):
        retained = (1 << len(ordered)) - 1
        for pair in m:
            retained &= avoid[pair]
        internal = [v for v, u in enumerate(stars) if all(p & u in (0, p) for p in m)]
        assert len(internal) <= 1
        for parity, mask in ranges.items():
            actual = (mask & retained).bit_count()
            expected = 12
            for v in internal:
                expected += -4 if parity & (1 << v) else 4
            assert actual == expected
            if parity == 0:
                tally[actual] += 1
                if actual == 12:
                    sites = [s for s in families[0] if all(s & p != p for p in m)]
                    assert len(sites) == 12
                    row = tuple(sorted(sum(not s & p for s in sites) for p in m))
                    omissions[row] += 1

    assert tally == {12: 8820, 16: 1575}
    assert omissions == {(2, 2, 2, 2, 2, 2): 6840, (0, 0, 0, 4, 4, 4): 1980}
    print("All sixteen parity classes checked on", sum(tally.values()), "matchings")
    print("Even-degree family", sorted(tally.items()))
    print("Tight omission counts", sorted(omissions.items()))


if __name__ == "__main__":
    main()

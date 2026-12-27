"""Check the consequences of all oriented reductions. See Thirteen-Structure.md."""
from collections import Counter
from itertools import combinations
import sys

from mixed_lists import CUBE, price
from twelve_prices import normalized, layer_size


def cheap(t):
    """Ordinary switch requirements and central supply on the 87 case."""
    main = [y % 64 for y in t if y // 64 == 5]
    extra = [y for y in t if y // 64 != 5]
    assert len(main) == 9 and len(extra) == 4

    def parity(y, a, b):
        return ((y >> a) ^ (y >> b)) & 1

    central = []
    for j in range(5):
        # Check the actual orientations. Every largest-class switch
        # costs an excess unit if the main minority exceeds the extras.
        ones = sum((y >> j) & 1 for y in main)
        assert min(ones, 9 - ones) >= 3 > sum(y // 64 == j for y in extra)
        signs = [parity(y, j, 5) for y in extra if y // 64 != j]
        central.append(max(signs.count(0), signs.count(1)))
    assert sorted(central) == [1, 1, 2, 2, 2]

    req = []
    for a, b in combinations(range(5), 2):
        signs = [parity(y, a, b) for y in t if y // 64 not in (a, b)]
        r = max(signs.count(0), signs.count(1))
        best = 0
        for s in (0, 1):
            if signs.count(s) != r:
                continue
            left = Counter(y // 64 for y in extra if y // 64 not in (a, b)
                           and parity(y, a, b) != s)
            if max(left.values(), default=0) + r < 9:
                best = max(best, sum(parity(y, a, b) == s for y in main))
        req.append(best)
    assert sorted(req) == [3, 3, 3, 5, 5, 5, 5, 5, 5, 6]


def check(path, total):
    stats = Counter()
    with open(path) as stream:
        for line in stream:
            k, p, w, s, *t = map(int, line.split())
            assert all(divmod(y, 64) in CUBE for y in t)
            assert price([divmod(y, 64) for y in t]) == (p, w, s)
            counts = Counter(y // 64 for y in t)
            ((i, mx),) = counts.most_common(1)
            assert k == mx == 9
            a = normalized(t, i)
            level = layer_size(a)
            if len(t) == 12:
                assert sorted(counts.values()) == [1, 1, 1, 9]
                assert level == 9 and (p, w, s) == (168, 36, 60)
                stats["short"] += 1
                continue
            assert len(t) == 13 and level >= 8
            assert max(c for j, c in counts.items() if j != i) <= 2
            assert p >= 143 or (level == 9 and p in (87, 135))
            if p == 87:
                assert w == 24 and s == 15
                cheap(a)
            stats[(level, min(p, 143))] += 1
    print(path, sum(stats.values()), dict(stats))
    assert sum(stats.values()) == total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    _, slack, equal = sys.argv
    check(slack, 1384)
    check(equal, 1459)

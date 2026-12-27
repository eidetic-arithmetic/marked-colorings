"""Strengthened comparison prices at minimum twelve. See Sixty-One.md."""
from collections import Counter, defaultdict
from itertools import permutations
import sys

from layer_prices import peak
from mixed_lists import CUBE, M
from twelve_prices import (LAYERS, MATCH, OFF, layer_size, move, normalized,
                           site, symmetries, table)
from twelve_sixty import certificates, charge, required


def thirteen(paths):
    stats = Counter()
    for path, size in zip(paths, (1384, 1459, 73529, 9030), strict=True):
        with open(path) as stream:
            for i, line in enumerate(stream, 1):
                k, _, _, _, *t = map(int, line.split())
                assert 10 <= len(t) <= 13 and all(divmod(x, 64) in CUBE for x in t)
                counts = Counter(x // 64 for x in t)
                ((j, mx),) = counts.most_common(1)
                assert k == mx >= 9
                level = layer_size(normalized(t, j))
                assert level >= max(6, 17-k)
                if k == 9:
                    assert max(v for u, v in counts.items() if u != j) + 13-len(t) <= 2
                stats[k] += 1
        assert i == size
    print("Reductions at thirteen", sorted(stats.items()))


def choices(old, k, m, whole=False):
    rows = table(m)
    counts = [sum(old[y] for _, y in common) for common, _ in rows]
    h = sum(counts)
    options = []
    for j, (common, _) in enumerate(rows):
        a = h - counts[j]
        if a > 4:
            continue
        seen = sum(bit for bit, y in common if old[y])
        absent = sum(bit for bit, y in common if not old[y])

        def layer(t, need):
            return any((c & absent).bit_count() <= 10-need
                       and (c & seen).bit_count() >= h+need-t for c in LAYERS)

        for b, size in ((9, 8), (10, 7), (11, 6)):
            if b == 9 and any(v > 2 for u, v in enumerate(counts) if u != j):
                continue
            if a <= 13-b and layer(13, size):
                options.append((13, j, max(0, b-counts[j])))
                break
        if not a:
            options.append((12, j, 12-counts[j]))
        if k <= 11 and a <= 12-k and layer(12, 9):
            b = 11 if whole and not layer(12, 10) else k
            if a <= 12-b:
                options.append((12, j, max(0, b-counts[j])))
    return h, options


def full_layer(old, k, m):
    assert k == 10
    return choices(old, k, m, whole=True)


LAST = (320, 323, 325, 326, 329, 330, 332, 335, 337, 338, 340, 343)
PRICES = """
1 23358759
6 25492364 5=5098473 x214=10196946
15 147739946 5=49246649
26 1425964
87 33452190
105 68064566 5=22688189
106 7129820 5=1425964
356 30162954 3=4308993 4=4308993
976 100678896 x563=11558507 x2102=77561881 x2131=11558507 x2211=11558507
1033 22308371 3=4461674 x211=8923349 x796=8923349
1034 28031077 x227=28031077 x803=28031077
5197 69447176 x31=44422593 x220=25024583 x976=44422593
5407 6983736 x620=6983736 x419=6983736
""".strip().splitlines()


def exact_charge(old, forms, row, paid):
    index, base, *entries = row.split()
    m, p = int(index), int(base)
    assert 0 < m < len(MATCH) and p > 0
    rows = table(m)
    bonus, cost = Counter(), Counter()
    for item in entries:
        key, val = item.split("=")
        value = int(val)
        assert value > 0
        if key.startswith("x"):
            x = int(key[1:])
            assert any(x in off for _, off in rows)
            bonus[x] += value
        else:
            assert 0 <= int(key) < 6
            cost[int(key)] += value
    h, options = choices(old, 12, m)
    low = (14-h)*p
    for t, j, d in options:
        if t == 13:
            low = min(low, (13-h)*p + d*cost[j])
    for j, (common, outside) in enumerate(rows):
        for y in outside:
            paid[y] += p + cost[j] + bonus[y]
        if sum(old[y] for _, y in common) < h:
            continue
        for form in forms:
            mask = {site(j, (x & ((1 << j)-1)) + ((x >> j) << (j+1)), MATCH[m])
                    for x in form}
            if mask - OFF != set(old).intersection(y for c, _ in rows for _, y in c):
                continue
            assert len(mask & OFF) == 12-h
            low = min(low, (12-h)*(p+cost[j]) + sum(bonus[y] for y in mask & OFF))
    return low


def last(need):
    assert LAST in need and len(set(LAST)) == 12
    group = list(symmetries(LAST, need))
    assert not need
    forms = {tuple(y % 64 for y in move(LAST, perm + (5,), flip))
             for perm in permutations(range(5)) for flip in range(32)}
    old = Counter(site(*divmod(x, 64), M) for x in LAST)
    paid = Counter()
    lower = sum(exact_charge(old, forms, row, paid) for row in PRICES)
    upper = peak(paid, group)
    print("Pure", len(forms), "images", len(PRICES), "rows", lower, upper,
          12 + lower/upper)
    assert upper > 0 and lower > 48*upper


def check():
    need = required(sys.argv[1:4])
    thirteen(sys.argv[4:])
    results = defaultdict(list)
    for index, (t, rows) in enumerate(certificates("twelve_one.txt")):
        assert t in need
        k = sum(x // 64 == 5 for x in t)
        rule = choices
        if index >= 248:
            assert k == 10
            assert all(layer_size(x) == 10 for x in need
                       if sum(y // 64 == 5 for y in x) == 10)
            rule = full_layer
        group = list(symmetries(t, need))
        old = Counter(site(*divmod(x, 64), M) for x in t)
        paid = Counter()
        lower = sum(charge(old, k, *r, paid, rule) for r in rows)
        upper = peak(paid, group)
        assert upper > 0 and lower > 48*upper, (index, t, lower, upper)
        results[k, index >= 248].append((12 + lower/upper, len(rows)))
    for key, data in sorted(results.items()):
        print(key, "cases", len(data), "rows", sum(s for _, s in data),
              "least bound", min(data)[0])
    last(need)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()

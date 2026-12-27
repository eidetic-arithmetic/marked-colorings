"""Integer comparison prices with a layer constraint on mixed lists of twelve."""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import sys

from mixed_lists import CUBE, LAYER, M
from twelve_prices import OFF, MATCH, LAYERS, site, table, normalized, layer_size


def check_layers(paths):
    for path, size in zip(paths, (27813, 12378, 1483), strict=True):
        counts = Counter()
        with open(path) as file:
            for row in file:
                k, _, _, _, *t = map(int, row.split())
                assert 10 <= len(t) <= 12
                assert all(divmod(x, 64) in CUBE for x in t)
                ((i, mx),) = Counter(x // 64 for x in t).most_common(1)
                assert k == mx >= 9
                if k == 12:
                    counts["pure"] += 1
                    continue
                level = layer_size(normalized(t, i))
                if len(t) < 12:
                    assert level == 10
                    counts["short"] += 1
                else:
                    assert level >= 9
                    counts["mixed"] += 1
        print(path, dict(counts))
        assert sum(counts.values()) == size


def move(s, g):
    return sum(1 << g[i] for i in range(12) if s >> i & 1)


GROUP = [tuple(2*p[i//2] + i % 2 for i in range(10)) + q
         for p in permutations(range(5)) for q in ((10, 11), (11, 10))]


def peak(paid, group):
    left = set(OFF)
    value = Fraction()
    while left:
        orbit = {move(next(iter(left)), g) for g in group}
        assert orbit <= left
        left -= orbit
        value = max(value, Fraction(sum(paid[y] for y in orbit), len(orbit)))
    return value


def comparison(old, row, paid, top=12):
    m, p, *entries = row.split()
    m, p = int(m), int(p)
    assert 0 < m < len(MATCH) and p > 0
    rows = table(m)
    cost, bonus = Counter(), Counter()
    for item in entries:
        key, val = item.split("=")
        val = int(val)
        assert val > 0
        if key.startswith("x"):
            y = int(key[1:])
            assert any(y in off for _, off in rows)
            bonus[y] += val
        else:
            assert 0 <= int(key) < 6
            cost[int(key)] += val
    fix = [sum(old[y] for _, y in common) for common, _ in rows]
    h = sum(fix)
    low = (top + 1 - h)*p
    for j, (common, outside) in enumerate(rows):
        for y in outside:
            paid[y] += p + cost[j] + bonus[y]
        other = h - fix[j]
        if top == 13 and other <= 4:
            low = min(low, (13-h)*p + max(0, 9-fix[j])*cost[j])
        if other > 3:
            continue
        seen = sum(bit for bit, y in common if old[y])
        forbidden = sum(bit for bit, y in common if not old[y])
        # Twelve can be pure, or have at least nine members of one layer.
        if not other or any((c & forbidden).bit_count() <= 1
                            and (c & seen).bit_count() >= h-3 for c in LAYERS):
            low = min(low, (12-h)*p + max(0, 9-fix[j])*cost[j])
        if other > 1:
            continue
        # At ten or eleven a full layer is forced.
        for c in LAYERS:
            common_count = (seen & c).bit_count()
            if c & forbidden or h - common_count > 1:
                continue
            extra = max(sum(old.values())-10, h-common_count)
            price = (10 + extra - h)*p
            for x in range(32):
                if c >> x & 1:
                    word = (x & ((1 << j)-1)) + ((x >> j) << (j+1))
                    y = site(j, word, MATCH[m])
                    if y in OFF:
                        price += cost[j] + bonus[y]
            low = min(low, price)
    return low


ROWS = [
    "1 3",
    "6 78 5=16 x214=141",
    "31 32",
    "976 47 4=7 x563=81 x572=88 x2140=6",
]


def four_comparisons():
    old = Counter(site(*s, M) for s in LAYER)
    paid = Counter()
    charges = [comparison(old, row, paid) for row in ROWS]
    assert charges == [9, 702, 288, 517]
    upper = peak(paid, GROUP)
    assert upper == Fraction(297, 10)
    assert sum(charges) > 51*upper
    print("Charges", charges, "total", sum(charges), "maximum orbit mean", upper)


def eleven(top):
    # After the ten-site layer, the extra is classified by whether
    # it omits the spare pair, and by its number of other odd ends.
    wanted = {parity + (1 << n) - 1
              for parity, length in ((320, 6), (256, 5))
              for n in range(length)}
    limits = []
    name = "layer_prices.txt" if top == 12 else "layer_thirteen.txt"
    rows = Path(__file__).with_name(name).read_text().splitlines()
    start = [i for i, s in enumerate(rows) if s.startswith("F ")] + [len(rows)]
    assert start[0] == 0
    for i, j in zip(start, start[1:]):
        x = int(rows[i][2:])
        wanted.remove(x)
        y = site(*divmod(x, 64), M)
        old = Counter(site(*s, M) for s in LAYER)
        old[y] += 1
        group = [g for g in GROUP if move(y, g) == y]
        paid = Counter()
        lower = sum(comparison(old, row, paid, top) for row in rows[i+1:j])
        upper = peak(paid, group)
        assert upper > 0 and lower > (48 if top == 12 else 50)*upper
        limits.append(11 + lower/upper)
        print(x, j-i-1, lower, upper)
    assert not wanted
    print("Total comparisons", len(rows)-11, "least lower bound", min(limits))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_layers(sys.argv[1:])
    four_comparisons()
    eleven(12)
    eleven(13)

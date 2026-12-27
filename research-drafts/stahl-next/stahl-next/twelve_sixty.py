"""Exact weighted comparisons at minimum twelve. See Sixty-Deficits.md."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import lcm
from pathlib import Path
import sys

from layer_prices import peak
from mixed_lists import CUBE, LAYER, M
from twelve_prices import (LAYERS, MATCH, layer_size, normalized, site,
                           symmetries, table)

SCALE = lcm(*range(1, 13))


def required(paths):
    need = set()
    for path, size in zip(paths, (27813, 12378, 1483), strict=True):
        with open(path) as f:
            for i, line in enumerate(f, 1):
                k, _, _, _, *t = map(int, line.split())
                assert 10 <= len(t) <= 12 and all(divmod(x, 64) in CUBE for x in t)
                ((j, mx),) = Counter(x // 64 for x in t).most_common(1)
                assert k == mx >= 9
                u = normalized(t, j)
                if len(t) < 12:
                    assert layer_size(u) == 10
                else:
                    assert k == 12 or layer_size(u) >= 9
                    need.add(u)
        assert i == size
    for x, y in combinations_with_replacement(CUBE, 2):
        need.add(tuple(sorted(64*j + z for j, z in LAYER + [x, y])))
    return need


def requirements(old, k, m):
    """For each possible (total, main edge), how many new omissions there?"""
    rows = table(m)
    counts = [sum(old[y] for _, y in common) for common, _ in rows]
    h = sum(counts)
    options = []
    for j, (common, _) in enumerate(rows):
        a = h - counts[j]
        if a <= 4:
            options.append((13, j, max(0, 9 - counts[j])))
        if not a:
            options.append((12, j, 12 - counts[j]))
        if k == 12 or a > 12 - k:
            continue
        seen = sum(bit for bit, y in common if old[y])
        absent = sum(bit for bit, y in common if not old[y])
        if any((c & absent).bit_count() <= 1 and (c & seen).bit_count() >= h-3
               for c in LAYERS):
            options.append((12, j, max(0, k - counts[j])))
    return h, options


def charge(old, k, m, target, weight, paid, rule=requirements):
    assert 0 < m < len(MATCH) and 12 <= target <= 14 and weight > 0
    h, options = rule(old, k, m)
    base = SCALE*weight
    extra = [0]*6
    for t, j, d in options:
        if t < target:
            assert d > 0 and base % d == 0
            extra[j] = max(extra[j], (target-t)*(base//d))
    for j, (_, outside) in enumerate(table(m)):
        for x in outside:
            paid[x] += base + extra[j]
    return (target-h)*base


def certificates(name="twelve_sixty.txt"):
    with Path(__file__).with_name(name).open() as f:
        t = None
        for line in f:
            if line.startswith("F "):
                if t is not None:
                    yield t, rows
                t = tuple(map(int, line.split()[1:]))
                rows = []
            else:
                rows.append(tuple(map(int, line.split())))
        yield t, rows


def check():
    need = required(sys.argv[1:])
    print("Before symmetry", len(need))
    results = defaultdict(list)
    for t, rows in certificates():
        assert t in need
        k = sum(x // 64 == 5 for x in t)
        group = list(symmetries(t, need))
        old = Counter(site(*divmod(x, 64), M) for x in t)
        paid = Counter()
        lower = sum(charge(old, k, *r, paid) for r in rows)
        upper = peak(paid, group)
        assert upper > 0 and lower > 47*upper, (t, lower, upper)
        results[k].append((12 + lower/upper, len(rows)))
    assert not need
    for k, data in sorted(results.items()):
        print(k, "cases", len(data), "rows", sum(s for _, s in data),
              "least bound", min(data)[0])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()

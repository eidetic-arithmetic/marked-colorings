"""Exact integer verification at minimum twelve. See Twelve-At-57.md."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import sys

from mixed_lists import CUBE, LAYER, M, partitions, price
from oriented_lists import CENTERS


def move(sites, p, flip):
    # Send old axis i to p[i], then flip the specified new signs.
    def code(y):
        i, x = divmod(y, 64)
        z = sum(((x >> j) & 1) << p[j] for j in range(6))
        return p[i]*64 + ((z ^ flip) & ~(1 << p[i]))
    return tuple(sorted(map(code, sites)))


def normalized(sites, main):
    p = list(range(6))
    p[main], p[5] = 5, main
    return move(sites, p, 0)


def layer_size(sites):
    words = {s % 64 for s in sites if s // 64 == 5}
    return max(len(words & c) for c in CENTERS)


def required(paths):
    # Rows of length below twelve are lower bounds. Generate their
    # completions separately using *every* possible pair of additions.
    need = set()
    for path, n in zip(paths, (27813, 12378, 1483), strict=True):
        stats = Counter()
        with open(path) as rows:
            for row in rows:
                k, p, w, s, *t = map(int, row.split())
                sites = [divmod(y, 64) for y in t]
                assert all(0 <= i < 6 and not x >> i & 1 for i, x in sites)
                assert price(sites) == (p, w, s)
                (i, b), = Counter(y // 64 for y in t).most_common(1)
                assert b == k and 10 <= len(t) <= 12
                a = normalized(t, i)
                l = layer_size(a)
                if len(t) < 12:
                    assert l == 10
                    stats["short"] += 1
                elif k <= 9:
                    assert k == l == 9 and p == 168
                    assert sorted(Counter(y // 64 for y in t).values()) == [1, 1, 1, 9]
                    stats["nine"] += 1
                elif k < 12:
                    assert p > 180 or l >= 9
                    if p <= 102 and l < 10:
                        assert k == 11
                        need.add(a)
                    stats["mixed"] += 1
                else:
                    if p <= 180 and l < 10:
                        need.add(a)
                    stats["pure"] += 1
        print(path, dict(stats))
        assert sum(stats.values()) == n
    for x, y in combinations_with_replacement(CUBE, 2):
        t = LAYER + [x, y]
        pure = x[0] == y[0] == 5
        if price(t)[0] <= (90 if pure else 102):
            need.add(tuple(sorted(64*i+z for i, z in t)))
    return need


def symmetries(t, need):
    # Mark every covered input and retain the full stabilizer for averaging.
    for p in permutations(range(5)):
        p += (5,)
        a = move(t, p, 0)
        for f in range(64):
            image = tuple(sorted(y ^ (f & ~(1 << (y // 64))) for y in a))
            need.discard(image)
            if image == t:
                yield tuple(2*p[i//2]+((i & 1) ^ (f >> p[i//2] & 1))
                            for i in range(12))


def site(e, x, matching):
    return sum(1 << m[x >> j & 1] for j, m in enumerate(matching) if j != e)


ON = {site(e, x, M) for e, x in CUBE}
OFF = {sum(1 << i for i in a) for a in combinations(range(12), 5)} - ON
MATCH = list(partitions(list(range(12))))
LAYERS = [sum(1 << x for x in c) for c in CENTERS]
assert len(OFF) == 600 and len(MATCH) == 10395 and MATCH[0] == M


@lru_cache(None)
def table(m):
    # Compressed word order on the five non-omitted axes.
    matching = MATCH[m]
    rows = []
    for e in range(6):
        words = [site(e, (x & ((1 << e)-1)) + ((x >> e) << (e+1)), matching)
                 for x in range(32)]
        old = [(1 << x, y) for x, y in enumerate(words) if y in ON]
        rows.append((old, [y for y in words if y in OFF]))
    return rows


def charge(old, pure, m, weight, paid):
    bonus, index = divmod(m, len(MATCH))
    assert bonus in (0, 1) and weight > 0
    rows = table(index)
    counts = [sum(old[y] for _, y in common) for common, _ in rows]
    h = sum(counts)
    # A necessary condition for a tight matching with main omission e.
    # Each entry gives a lower bound on *new* occurrences omitting e.
    possible = {}
    for e, (common, _) in enumerate(rows):
        other = h - counts[e]
        if other == 0:
            possible[e] = 12 - counts[e]
        if pure or other > 2:
            continue
        seen = sum(bit for bit, y in common if old[y])
        absent = sum(bit for bit, y in common if not old[y])
        for layer in LAYERS:
            missing = (absent & layer).bit_count()
            shared = (seen & layer).bit_count()
            if missing == 0 and shared >= h-2:
                possible[e] = max(0, 10-counts[e])
                break
            if other <= 1 and missing <= 1 and shared >= h-3:
                possible[e] = max(0, 11-counts[e])
    if bonus:
        d = min(possible.values())
        assert d > 0
        lower = d*(13-h)
    else:
        d = 1
        lower = 13-h-bool(possible)
    for e, (_, outside) in enumerate(rows):
        amount = weight*(d + (bonus and e in possible))
        for y in outside:
            paid[y] += amount
    return weight*lower


def check(t, rows, need):
    assert len(t) == 12 and list(t) == sorted(t)
    assert all(divmod(x, 64) in CUBE for x in t)
    k = sum(x // 64 == 5 for x in t)
    assert 10 <= k <= 12
    old = Counter(site(*divmod(x, 64), M) for x in t)
    paid = Counter()
    lower = sum(charge(old, k == 12, i, w, paid) for i, w in rows)
    group = list(symmetries(t, need))
    assert group
    left = set(OFF)
    peak = Fraction(0)
    while left:
        rep = next(iter(left))
        points = [i for i in range(12) if rep >> i & 1]
        orbit = {sum(1 << g[i] for i in points) for g in group}
        assert orbit <= left
        left -= orbit
        cost = sum(paid[x] for x in orbit)
        assert lower*len(orbit) > 45*cost
        peak = max(peak, Fraction(cost, len(orbit)))
    return k == 12, lower/peak


def certificates(path):
    t = None
    with open(path) as f:
        for line in f:
            if line.startswith("F "):
                if t:
                    yield t, rows
                t = tuple(map(int, line.split()[1:]))
                rows = []
            else:
                i, w = map(int, line.split())
                rows.append((i, w))
        yield t, rows


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    need = required(sys.argv[1:])
    print("Distinct inputs before symmetries", len(need))
    result = {False: [], True: []}
    for t, rows in certificates(Path(__file__).with_name("twelve_prices.txt")):
        pure, bound = check(t, rows, need)
        result[pure].append((bound, len(rows)))
    assert not need
    for pure, data in result.items():
        print("Pure" if pure else "Mixed", len(data), "certificates,",
              sum(n for _, n in data), "rows, minimum bound", min(data)[0])


if __name__ == "__main__":
    main()

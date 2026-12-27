"""Exact orbit averages for the ten- and eleven-loss comparisons."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path

from layer_return import layers
from matching48 import M, orbit, survives

SITES = set(map(frozenset, combinations(range(12), 5)))
ON = {s for s in SITES if survives(s, M)}
OFF = SITES - ON
LAYER = frozenset(frozenset(i if i in a else i + 5 for i in range(5))
                  for a in combinations(range(5), 2))
GROUP = [p + tuple(j + 5 for j in p) + q for p in permutations(range(5))
         for q in ((10, 11), (11, 10))]


def decode(s):
    return tuple(int(c, 16) for c in s)


def image(s, g):
    return frozenset(g[j] for j in s)


def group_orbits(sites, group):
    pending = set(sites)
    while pending:
        s = next(iter(pending))
        part = {image(s, g) for g in group}
        assert part <= pending and len(group) % len(part) == 0
        yield part
        pending -= part


def check_match(word, entries, H, threshold, high, cost):
    xs = decode(word)
    assert sorted(xs) == list(range(12))
    X = tuple(zip(xs[::2], xs[1::2]))
    price = int(entries[0])
    assert price > 0
    site, direction = Counter(), Counter()
    for item in entries[1:]:
        key, amt = item.split('=')
        a = int(amt)
        assert a > 0
        if key[0] == 'S':
            s = frozenset(decode(key[1:]))
            assert s in OFF and survives(s, X)
            site[s] += a
        else:
            i = int(key[1:])
            assert key[0] == 'D' and 0 <= i < 6
            direction[i] += a

    def omission(s):
        i, = [j for j, e in enumerate(X) if s.isdisjoint(e)]
        return i

    def bonus(s):
        return site[s] + direction[omission(s)]

    here = [s for s in H if survives(s, X)]
    r = len(here)
    for s in OFF:
        if survives(s, X):
            cost[s] += price + bonus(s)
    floor = price * (threshold + 1 - r)
    if threshold == 12:
        fixed = Counter(omission(s) for s in here)
        for i in range(6):
            if r - fixed[i] <= 12 - high:
                need = max(0, high - fixed[i])
                floor = min(floor, price * (12 - r) + need * direction[i])

    for layer, _, _ in layers(X):
        common = layer & ON
        if not common.issubset(here) or r - len(common) > 1:
            continue
        extra = max(len(H) - 10, r - len(common))
        floor = min(floor, price * (10 + extra - r)
                    + sum(bonus(s) for s in layer - ON))
    return floor


def check_case(header, lines):
    tag, code, threshold, high = header.split()
    e = frozenset() if code == '-' else frozenset(decode(code))
    assert tag == 'F' and (not e or e in ON)
    assert (int(threshold), int(high)) == ((12, 9) if e else (11, 0))
    H = list(LAYER) + ([e] if e else [])
    group = [g for g in GROUP if image(e, g) == e]
    cost = Counter()
    lower = 0
    for line in lines:
        word, *entries = line.split()
        lower += check_match(word, entries, H, int(threshold), int(high), cost)
    lower *= len(group)
    upper = max(sum(cost[s] for s in part) * (len(group) // len(part))
                for part in group_orbits(OFF, group))
    excess = lower - (57 - len(H)) * upper
    assert upper > 0 and excess > 0
    key = orbit(e)[1:] if e else 'none'
    print(code, key, len(lines), lower, upper, excess)
    return key


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert len(OFF) == 600 and len(LAYER) == 10 and LAYER <= ON
    types = {orbit(s)[1:] for s in ON}
    assert len(list(group_orbits(ON, GROUP))) == len(types)
    entries = Path(__file__).with_name('low_prices.txt').read_text().splitlines()
    start = [i for i, row in enumerate(entries) if row.startswith('F ')] + [len(entries)]
    got = [check_case(entries[i], entries[i+1:j]) for i, j in zip(start, start[1:])]
    assert len(got) == 12 and set(got) == types | {'none'}
    print('Every low matching forces at least 58 losses.')

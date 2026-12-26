"""Check the size gaps and generate the marked Hilton–Milner configurations.

Usage: python3 -B three_loss.py output_file. See three-loss.md.
"""
from itertools import permutations
from math import comb
import sys

from large_eleven import Links, bits, subsets


def regular_cap(m):
    return 3 * comb(m - 3, 2) + m - 3


def slack(m, j):
    a = comb(m - 1, 3)
    h = a - comb(m - 5, 3) + 1
    return j*h + (m - 4 - j)*regular_cap(m) - comb(m, 4) - 3*a + max(29, 41 - m)


def gap_check(m, gap):
    """All maximal families strictly between K-gap and K+1 have three pairs."""
    k = regular_cap(m)
    low = k - gap + 1
    assert low > 13*m - 69 and comb(m - 6, 2) >= gap
    outer = Links(m - 2)
    a, b = 1 << (m - 2), 1 << (m - 1)
    both = [a | b | x for x in subsets(m - 2, 2)]
    pairs = subsets(m, 2)
    count = 0
    for p, q in outer.closed((low - len(both) + 1)//2, True):
        if not low <= len(both) + p.bit_count() + q.bit_count() <= k:
            continue
        family = both + [a | t for t in outer.values(p)] + [b | t for t in outer.values(q)]
        assert sum(all(x & e for x in family) for e in pairs) == 3
        count += 1
    assert count
    print(m, "points, gap", gap, "checked", count, "closed links")


def patterns(m, weights, centers):
    """All ordered exceptions modulo point permutations and class order."""
    z, j = len(weights), len(centers)
    ordinary = range(z, m)
    symmetries = [(p, q) for p in permutations(range(z)) for q in permutations(range(j))
                  if all(weights[i] == weights[p[i]] for i in range(z))
                  and all(p[centers[i]] == centers[q[i]] for i in range(j))]
    seen = set()

    def code(exceptions, p, q):
        # Read marks in order p. Unmarked columns are an unordered multiset.
        def column(u):
            return sum(((exceptions[i] >> u) & 1) << r for r, i in enumerate(q))
        return tuple(map(column, p)) + tuple(sorted(map(column, ordinary)))

    def legal(exceptions):
        def palette(s):
            return {i for i, (a, e) in enumerate(zip(centers, exceptions))
                    if s == e or (s >> a & 1 and s & e)}
        for a, e in zip(centers, exceptions):
            here = palette(e)
            if len(here) > 1 + sum(w for i, w in enumerate(weights) if e >> i & 1):
                return False
            if any(palette(e ^ (1 << v) ^ (1 << a)) - here for v in bits(e)):
                return False
        return True

    choices = subsets(m, 4)

    def extend(exceptions):
        if len(exceptions) == j:
            key = min(code(exceptions, p, q) for p, q in symmetries)
            if key not in seen:
                seen.add(key)
                yield exceptions
            return
        # Within each ordinary cell only an initial segment is needed.
        last, previous = {}, {}
        for u in ordinary:
            label = tuple(e >> u & 1 for e in exceptions)
            if label in last:
                previous[u] = last[label]
            last[label] = u
        for e in choices:
            if e >> centers[len(exceptions)] & 1:
                continue
            if any(e >> u & 1 and not (e >> v & 1) for u, v in previous.items()):
                continue
            if legal(exceptions + (e,)):
                yield from extend(exceptions + (e,))

    yield from extend(())


def generate(path):
    with open(path, 'w') as out:
        for m in range(9, 16):
            row = [slack(m, j) for j in range(4)]
            print(m, "slack", row)
            assert row[1] < 0 and (row[2] >= 0) == (m in (11, 12))
            assert (row[3] >= 0) == (10 <= m <= 14)
            if row[3] < 0:
                continue
            gap = [3, 6, 10, 15, 21][m - 10]
            assert row[3] < 2*gap
            gap_check(m, gap)
            for j in (2, 3):
                if row[j] < 0:
                    continue
                count = 0
                for w in [(3,), (2, 1), (1, 1, 1)]:
                    # Under weight w we use all three units or leave out one.
                    units = tuple(i for i, x in enumerate(w) for _ in range(x))
                    roles = [units] if j == 3 else [units[1:]]
                    if j == 2 and w == (2, 1):
                        roles.append((0, 0))
                    for c in roles:
                        for es in patterns(m, w, c):
                            print(m, j, row[j], gap, *w, *([0]*(3-len(w))), *c, *es, file=out)
                            count += 1
                print(m, "points,", j, "marked classes,", count, "configurations")


if __name__ == '__main__':
    generate(sys.argv[1])

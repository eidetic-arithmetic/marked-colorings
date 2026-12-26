"""Integer replay for Distinct-Extensions.md. Run with Python 3.10 or later."""
from itertools import product
from math import prod
from pathlib import Path

DEN = 10**11
G = range(4)
COLORS = (1, 2, 3)
PROFILES = ((3, 2, 2), (2, 3, 2), (2, 2, 3))


def read():
    table = {}
    for line in Path(__file__).with_name("distinct_extensions.txt").read_text().splitlines():
        *parts, numerator = line.split()
        s, r, v, t = (tuple(map(int, w)) for w in parts)
        assert s in PROFILES and r < v and (s, r, v, t) not in table
        table[s, r, v, t] = int(numerator)
        table[s, v, r, t] = -int(numerator)
    return table


def matrices():
    triples = [tuple(row for row in product(range(n+1), repeat=3) if sum(row) == n)
               for n in range(5)]
    for s in PROFILES:
        sizes = (4,) + s
        for r in product(*(range(n+1) for n in sizes)):
            if sum(r) != 4:
                continue
            for p in product(*(triples[n-k] for n, k in zip(sizes, r))):
                if tuple(map(sum, zip(*p))) not in PROFILES:
                    continue
                if r[0] == 4 and any(p[i][i-1] != s[i-1] for i in COLORS):
                    continue
                yield tuple((r[i],) + p[i] for i in G)


def slack(m, table):
    n = tuple(map(sum, m))
    r = tuple(row[0] for row in m)
    same = int(r[0] == 4)
    adjacent = int(r[0] == 3 and r[1] == 1)
    a = n[1]
    b = sum(row[1] for row in m)
    score = 4*(a*b - 90*(same*a + adjacent)) - 1 + 90*same
    value = DEN * score
    choices = [tuple(j for j in G if m[j][i]) for i in COLORS]
    for t in product(*choices):
        v = tuple(n[j] - r[j] - t.count(j) for j in G)
        copies = prod(m[j][i] for i, j in zip(COLORS, t))
        value -= copies * table.get((n[1:], r, v, t), 0)
    return value


def check():
    table = read()
    swap = (0, 1, 3, 2)
    count = 0
    minimum = 0
    for m in matrices():
        value = 0
        for a in (m, tuple(zip(*m))):
            value += slack(a, table)
            value += slack(tuple(tuple(a[i][j] for j in swap) for i in swap), table)
        minimum = min(minimum, value)
        count += 1
    assert count == 3 * 2191
    assert 330**2 * minimum > -4 * DEN
    print("matrices", count, "coefficients", len(table)//2, "minimum numerator", minimum)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()

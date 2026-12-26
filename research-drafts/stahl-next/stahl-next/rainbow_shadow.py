"""Integer check of the three-color shadow theorem in Rainbow-Shadow.md."""
from collections import Counter
from itertools import permutations, product
from math import prod
from pathlib import Path

from signed_pairs import C, G, digits, eligible, orient

profiles = set(permutations((3, 2, 2)))


def load():
    denom, *lines = Path(__file__).with_suffix('.txt').read_text().splitlines()
    assert int(denom) == 60
    flow = Counter()
    for line in lines:
        a, b, c, d, w = line.split()
        s, r, v, t = map(digits, (a, b, c, d))
        flow[s, r, v, t] += int(w)
        flow[s, v, r, t] -= int(w)
    return flow


def charge(m, flow):
    s, r, p = orient(m)
    b = tuple(a-x for a, x in zip((4,)+s, r))
    value = 0
    for t in product(*(tuple(j for j in G if p[j][i]) for i in C)):
        v = tuple(b[j]-t.count(j) for j in G)
        value += prod(p[t[i]][i] for i in C) * flow[s, r, v, t]
    return value


def check(m, flow):
    s, r, p = orient(m)
    q = tuple(zip(*m))
    size = s[2]*sum(q[3])
    common = (r[0] == 4)*s[2] + (r[0] == 3)*r[3]
    orders = [(0, 1, 2, 3), (0, 2, 1, 3)]
    total = sum(charge(tuple(tuple(a[i][j] for j in g) for i in g), flow)
                for g in orders for a in (m, q))
    slack = 4*60*(size-90*common)-total
    assert slack >= 0
    if not slack:
        assert r[1:] == p[0]
        assert not any(p[1+i][j] for i in C for j in C if i != j)
    return not slack


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    flow = load()
    parts = [tuple(x for x in product(range(n+1), repeat=3) if sum(x) == n)
             for n in range(5)]
    count = tight = 0
    for s in sorted(profiles):
        n = (4,)+s
        for r in product(*(range(a+1) for a in n)):
            if sum(r) != 4:
                continue
            for p in product(*(parts[a-b] for a, b in zip(n, r))):
                if tuple(map(sum, zip(*p))) not in profiles or not eligible(s, r, p):
                    continue
                m = tuple((x,)+row for x, row in zip(r, p))
                tight += check(m, flow)
                count += 1
    print(count, 'ordered matrices,', tight, 'tight')


if __name__ == '__main__':
    main()

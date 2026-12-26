"""Check the integer charges in Signed-Pairs.md. Use Python 3.10 or later."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path

C = range(3)
G = range(4)
ORDERS = tuple(permutations(C))
PROFILES = sorted((a, b, 7-a-b) for a in range(1, 6) for b in range(1, 7-a))
UNIT = factorial(11)
D = 10**10


def digits(w):
    return tuple(map(int, w))


def code(r):
    return sum(z * 8**j for j, z in enumerate(r))


def capacity(n, r, v):
    return prod(comb(b, i) * comb(b-i, j) for b, i, j in zip(n, r, v))


def interlacing(word, mask, moves, weight):
    assert len(word) == 11 and all(i in G for i in word) and word.count(0) == 4
    n = tuple(word.count(i) for i in G)
    s = n[1:]
    assert s in PROFILES and 0 < mask < 2048
    price[s] -= weight
    groups = sorted(word)
    order = sorted(range(11), key=word.__getitem__)
    points = [1 << order.index(j) for j in range(11)]
    edges = set()
    for kept in combinations(range(11), 8):
        sides = [0, 0]
        for h, j in enumerate(kept):
            sides[(h ^ (mask >> j)) & 1] |= points[j]
        if sides[0].bit_count() == 4:
            edges.add(tuple(sorted(sides)))
    for pair in moves:
        a, b = map(int, pair.split('/'))
        assert 0 <= a < 2048 and 0 <= b < 2048 and not a & b
        assert a.bit_count() == 3 and b.bit_count() == 4
        for i in range(11):
            if not ((a | b) >> i) & 1:
                edge = tuple(sorted((a | (1 << i), b)))
                edges.symmetric_difference_update({edge})
    for pair in edges:
        parts = [Counter(groups[j] for j in range(11) if u >> j & 1) for u in pair]
        r, v = sorted((tuple(u[i] for i in G) for u in parts), key=code)
        nchoices = capacity(n, r, v)
        assert weight % nchoices == 0
        tests[s, r, v] += weight // nchoices


price, tests, flow, common = (Counter() for _ in range(4))
profile_cost = Counter()
root = 0


def load(filename):
    global root
    for line in Path(filename).read_text().splitlines():
        key, *data, value = line.split()
        w = int(value) * UNIT
        if key not in ('T', 'H'):
            assert w >= 0
        if key == 'D':
            assert w == D * UNIT
        elif key == 'R':
            root += w
        elif key == 'I':
            interlacing(digits(data[0]), int(data[1]), data[2:], w)
        elif key == 'T':
            s, r, v, t = map(digits, data)
            flow[s, r, v, t] += w
            flow[s, v, r, t] -= w
        elif key == 'H':
            s, subset = map(digits, data)
            assert len(subset) == 3 and max(subset) == 1
            common[s, subset] += w
        elif key == 'C':
            s = digits(data[0])
            profile_cost[s] -= w
            price[s] += 90 * w
        else:
            raise ValueError(key)


def eligible(s, r, p):
    """r is the column for X, p contains the other three columns."""
    sizes = tuple(map(sum, zip(*p)))
    if not min(sizes):
        return False
    if r[0] == 4:
        return all(p[1+i][i] == s[i] for i in C)
    if r[0] == 0:
        for i in C:
            a, b = s[i]-r[1+i], sizes[i]-p[0][i]
            if a and b and (a != 1 or b != 1 or not p[1+i][i]):
                return False
    if r[0] == 3:
        i = r[1:].index(1)
        if not p[0][i] or any(p[1+j][k] for j in C for k in C if len({i,j,k}) == 3):
            return False
    if r[0] == 2:
        if max(r[1:]) == 1 and any(p[0][i] and not r[1+i] for i in C):
            return False
        if max(p[0]) == 1 and any(r[1+i] and not p[0][i] for i in C):
            return False
    return True


def charge(s, r, p):
    value = profile_cost[s]
    if r[0] == 4:
        value += root + price[s] + D * UNIT * (s != (3, 2, 2))
    b = tuple(i-j for i, j in zip((4,) + s, r))
    for t in product(*(tuple(j for j in G if p[j][i]) for i in C)):
        v = tuple(b[j] - t.count(j) for j in G)
        value += prod(p[t[i]][i] for i in C) * (flow[s,r,v,t] + tests[s,r,v])
    if r[0] == 0 and r[1:] == tuple(x-1 for x in s):
        for I in product(range(2), repeat=3):
            value -= common[s,I] * prod(p[0][j] for j in C if I[j])
    if r[0] in (1,2,3) and r[1:] == p[0] and max(p[0]) == 1:
        value += common[s,p[0]] * prod(p[1+j][j] for j in C if not p[0][j])
    return value


def orient(mat):
    s = tuple(sum(row) for row in mat[1:])
    return s, tuple(row[0] for row in mat), tuple(row[1:] for row in mat)


def coupled(mat):
    total = 0
    for order in ORDERS:
        g = (0,) + tuple(i+1 for i in order)
        m = tuple(tuple(mat[i][j] for j in g) for i in g)
        s, r, p = orient(m)
        if s[0] >= s[1] >= s[2]:
            total += charge(s,r,p) * (3 if len(set(s)) == 2 else 6)
    return total


def check():
    parts = [tuple(x for x in product(range(n+1), repeat=3) if sum(x)==n) for n in range(8)]
    count = 0
    maximum = 0
    for s in PROFILES:
        if not (s[0] >= s[1] >= s[2]):
            continue
        n = (4,) + s
        for r in product(*(range(a+1) for a in n)):
            if sum(r) != 4:
                continue
            for p in product(*(parts[a-b] for a, b in zip(n, r))):
                if not eligible(s,r,p):
                    continue
                m = tuple((a,) + row for a, row in zip(r,p))
                rev = tuple(zip(*m))
                value = coupled(m)+coupled(rev)
                maximum = max(maximum, value)
                count += 1
    assert root == 90 * D * UNIT
    assert 10**6 * maximum <= (10**6 + 1) * 12 * D * UNIT
    print('matrices', count, 'maximum', maximum / (12 * D * UNIT))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    load(Path(__file__).with_name("signed_pairs.txt"))
    check()

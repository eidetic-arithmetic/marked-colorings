"""Integer check for the nine-point lemma of Separated-Four.md."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path

C = range(3)
G = range(4)
ORDERS = tuple(permutations(C))
PROFILES = [(2, 2, 2), (3, 2, 1), (4, 1, 1)]
UNIT = factorial(9)
D = 10**9


def digits(w):
    return tuple(map(int, w))


def code(r):
    return sum(z * 8**j for j, z in enumerate(r))


def interlacing(word, mask, weight):
    n = tuple(word.count(i) for i in G)
    s = n[1:]
    assert sum(n) == len(word) == 9 and n[0] == 3
    assert s in PROFILES and 0 <= mask < 512
    price[s] -= weight
    for kept in combinations(range(9), 6):
        sides = [Counter(), Counter()]
        for h, j in enumerate(kept):
            sides[(h ^ (mask >> j)) & 1][word[j]] += 1
        if sum(sides[0].values()) != 3:
            continue
        r, v = sorted((tuple(u[i] for i in G) for u in sides), key=code)
        count = prod(comb(b, i) * comb(b-i, j) for b, i, j in zip(n, r, v))
        assert weight % count == 0
        tests[s, r, v] += weight // count


price, tests, flow, common, cost = (Counter() for _ in range(5))


def load(filename):
    for line in Path(__file__).with_name(filename).read_text().splitlines():
        key, *data, value = line.split()
        w = int(value) * UNIT
        if key not in ('T', 'H'):
            assert w >= 0
        if key == 'I':
            word, mask = data
            interlacing(digits(word), int(mask), w)
        elif key == 'T':
            s, r, v, t = map(digits, data)
            flow[s, r, v, t] += w
            flow[s, v, r, t] -= w
        elif key == 'H':
            s, subset = map(digits, data)
            assert len(subset) == 3 and max(subset) == 1
            common[s, subset] += w
        elif key == 'C':
            s, = map(digits, data)
            cost[s] -= w
            price[s] += 29 * w
        else:
            raise ValueError(key)


def eligible(s, r, p):
    sizes = tuple(map(sum, zip(*p)))
    if not min(sizes):
        return False
    if r[0] == 3:
        return all(p[1+i][i] == s[i] for i in C)
    if r[0] == 0:
        for i in C:
            a, b = s[i]-r[1+i], sizes[i]-p[0][i]
            if a and b and (a != 1 or b != 1 or not p[1+i][i]):
                return False
    if r[0] == 2:
        i = r[1:].index(1)
        if not p[0][i] or any(p[1+j][k] for j in C for k in C if len({i,j,k}) == 3):
            return False
    if r[0] == 1:
        if max(r[1:]) == 1 and any(p[0][i] and not r[1+i] for i in C):
            return False
        if max(p[0]) == 1 and any(r[1+i] and not p[0][i] for i in C):
            return False
    return True


def charge(s, r, p):
    value = cost[s]
    if r[0] == 3:
        value += price[s] + D * UNIT * (s != (2, 2, 2))
    b = tuple(i-j for i, j in zip((3,) + s, r))
    for t in product(*(tuple(j for j in G if p[j][i]) for i in C)):
        v = tuple(b[j] - t.count(j) for j in G)
        value += prod(p[t[i]][i] for i in C) * (flow[s,r,v,t] + tests[s,r,v])
    if r[0] == 0 and r[1:] == tuple(x-1 for x in s):
        for I in product(range(2), repeat=3):
            value -= common[s,I] * prod(p[0][j] for j in C if I[j])
    if r[0] < 3 and r[1:] == p[0] and max(p[0]) == 1:
        value += common[s,p[0]] * prod(p[1+j][j] for j in C if not p[0][j])
    return value


def coupled(mat):
    prices = []
    for order in ORDERS:
        g = (0,) + tuple(i+1 for i in order)
        m = tuple(tuple(mat[i][j] for j in g) for i in g)
        s = tuple(sum(row) for row in m[1:])
        if s in PROFILES:
            prices.append(charge(s, tuple(row[0] for row in m), tuple(row[1:] for row in m)))
    assert len(prices) in (1, 2, 6)
    return sum(prices) * (6 // len(prices))


def check():
    parts = [tuple(x for x in product(range(n+1), repeat=3) if sum(x)==n) for n in range(5)]
    count = 0
    maximum = 0
    for s in PROFILES:
        n = (3,) + s
        for r in product(*(range(a+1) for a in n)):
            if sum(r) != 3:
                continue
            for p in product(*(parts[a-b] for a, b in zip(n, r))):
                if not eligible(s,r,p):
                    continue
                m = tuple((a,) + row for a, row in zip(r,p))
                value = coupled(m) + coupled(tuple(zip(*m)))
                maximum = max(maximum, value)
                count += 1
    print('matrices', count, 'maximum', maximum / (12 * D * UNIT))
    assert 10**6 * maximum <= 12 * D * UNIT


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    load("separated_four.txt")
    check()

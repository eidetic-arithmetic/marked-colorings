"""Paired grids on six points. See Adjacent-Ordinary.md."""
from itertools import product


TOP = 63
TRIPLES = [x for x in range(64) if x.bit_count() == 3]


def bits(x):
    return [1 << i for i in range(6) if x >> i & 1]


def distance(x, y):
    return (x ^ y).bit_count() // 2


def grids(x, y):
    """Each record is a reading and a one-bit surplus location, or zero."""
    departures = bits(x & ~y)
    arrivals = bits(y & ~x)
    for active, mask in [(0, 0), *product([1, 2], [1, 2, 3])]:
        g = {x: (1, 0), y: (2, 0)}
        for i, j in product(range(2), repeat=2):
            w = x ^ departures[i] ^ arrivals[j]
            if active == 1 and mask >> j & 1:
                g[w] = (1, arrivals[1-j])
            elif active == 2 and mask >> i & 1:
                g[w] = (2, departures[1-i])
            else:
                g[w] = (3, 0)
        yield g


def compatible(x, u, y, v, cross):
    h, a = u
    k, b = v
    d = distance(x, y)
    if cross and not a and not b and h == k and d > 1:
        return False
    excess = (h ^ k).bit_count()
    if a != b:
        for mark in (a, b):
            if mark:
                excess += -1 if mark & (x ^ y) else 1
    if cross:
        return excess >= int(d == 3)
    return d == 3 or excess <= d


def sides(x, y):
    for g in grids(x, y):
        for z in TRIPLES:
            if z in g and g[z] != (3, 0):
                continue
            if x | y | z == TOP and x & y & z == 0:
                continue
            side = dict(g)
            side[z] = (3, 0)
            if all(compatible(u, a, v, b, False)
                   for u, a in side.items() for v, b in side.items()):
                yield side


def can_add(x, h, left, right):
    if x in left and left[x] != (h, 0):
        return False
    return (all(compatible(x, (h, 0), y, v, False) for y, v in left.items())
            and all(compatible(x, (h, 0), y, v, True) for y, v in right.items()))


def extends(left, right):
    for x, (h, a) in left.items():
        if a:
            for y, (k, b) in right.items():
                if k == 3 and not b and distance(x, y) == 2 and a & y:
                    if not (can_add(TOP ^ y, h, left, right)
                            or can_add(TOP ^ x, h ^ 3, right, left)):
                        return False
    return True


def check():
    x, y = 7, 25
    before = after = 0
    for i, j in product(TRIPLES, repeat=2):
        if distance(i, j) != 2 or distance(x, i) > 1 or distance(y, j) > 1:
            continue
        for left, right in product(sides(x, y), sides(i, j)):
            if all(compatible(u, a, v, b, True)
                   for u, a in left.items() for v, b in right.items()):
                before += 1
                if extends(left, right) and extends(right, left):
                    after += 1
    print(before, after)
    assert not after


if __name__ == '__main__':
    check()

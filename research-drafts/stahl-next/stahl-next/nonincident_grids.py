"""Test the two orientations of nonincident grids. See Adjacent-Three.md."""
from itertools import product


def bits(mask):
    return [1 << i for i in range(7) if mask >> i & 1]


def distance(x, y):
    return (x ^ y).bit_count() // 2


def grid(x, y, a, b, c, mode, exceptional):
    """Actual free positions, with signed errors (positive for surplus)."""
    result = {x: (a, 0), y: (b | c, 0)}
    for i, j in product(bits(x & ~y), bits(y & ~x)):
        u, v = x ^ i ^ j, y ^ i ^ j
        result[u] = (a | b, 0)
        result[v] = (b, 0)
        if mode == 1:
            if j == exceptional:
                result[v] = (0, exceptional)
            else:
                result[u] = (a, exceptional)
        if mode == 2:
            if j == exceptional:
                result[u] = (a | b | c, -exceptional)
            else:
                result[v] = (b | c, -exceptional)
    return result


def modes(y):
    yield 0, 0
    for mode, e in product([1, 2], bits(y)):
        yield mode, e


def offset(h, a):
    return h.bit_count() - 1 + (a > 0) - (a < 0)


def tests(top, left, right):
    """Right positions have been reindexed by the antipode."""
    for x, (h, a) in left.items():
        for y, (k, b) in right.items():
            if distance(x, y) <= 1 and not a and not b and h == k:
                return 0
    for x, (h, a) in left.items():
        for y, (k, b) in right.items():
            if a and abs(a) == abs(b):
                continue
            excess = (h ^ k).bit_count()
            for mark in (a, b):
                if mark:
                    excess += -1 if abs(mark) & (top ^ x ^ y) else 1
            if excess < int(x == y):
                return 1
    for x, (h, a) in left.items():
        for y, (k, b) in right.items():
            if distance(x, y) != 1 or x not in right or y not in left:
                continue
            if a and abs(a) == abs(b):
                continue
            excess = (h ^ k).bit_count()
            for mark in (a, b):
                if mark:
                    excess += -1 if abs(mark) & (top ^ x ^ y) else 1
            if excess:
                continue
            u, v = left[y][0], right[x][0]
            z = offset(h, a)
            if z != offset(k, b) or z not in (0, 1):
                return 2
            if z == 0 and (h & ~u) != (k & ~v):
                return 2
            if z == 1 and (u & ~h) != (v & ~k):
                return 2
    return 3


def check(top, opposite):
    triples = [w for w in range(top + 1) if w.bit_count() == 3]
    counts = [0] * 4
    for mode, e in [(0, 0), (1, 8), (2, 8)]:
        left = grid(7, 56, 1, 2, 4, mode, e)
        for x, y in product(triples, repeat=2):
            if x & y:
                continue
            fixed = top ^ x ^ y
            for m, f in modes(y):
                a, c = (4, 1) if opposite else (1, 4)
                g = grid(x | fixed, y | fixed, a, 2, c, m, f)
                right = {top ^ w: t for w, t in g.items()}
                counts[tests(top, left, right)] += 1
    print(top, opposite, counts)
    assert not counts[3]


if __name__ == '__main__':
    for n in (63, 127):
        for reverse in (False, True):
            check(n, reverse)

"""Small-rank checks of sphere-stars.md and sphere-defects.md."""
from itertools import combinations


def pairs(n, r):
    for support in combinations(range(n), 2*r):
        for rest in combinations(support[1:], r-1):
            x = (support[0],)+rest
            yield x, tuple(i for i in support if i not in x)


def alternating(x, y):
    return sorted(x+y)[::2] in (list(x), list(y))


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            i = v.bit_length()
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)


def check(n, r):
    low = {p: i for i, p in enumerate(pairs(n, r-1))}
    high = {p: i for i, p in enumerate(pairs(n, r))}
    cycles, boundaries, stars = {}, [], {}
    parity = 0
    for (x, y), i in low.items():
        if alternating(x, y):
            parity |= 1 << i
        for a, b in ((x, y), (y, x)):
            for t in combinations(b, r-2):
                cycles[a, t] = cycles.get((a, t), 0) | (1 << i)
    for (x, y), i in high.items():
        boundary = 0
        for a in combinations(x, r-1):
            for b in combinations(y, r-1):
                boundary |= 1 << low[tuple(sorted((a, b)))]
        boundaries.append(boundary)
        for v in set(range(n)).difference(x, y):
            for a, b in ((x, y), (y, x)):
                key = a, tuple(sorted(b+(v,)))
                stars[key] = stars.get(key, 0) | (1 << i)
    image = rank(boundaries)
    assert len(high)-image == rank(stars.values())+1
    assert image == len(low)-rank([*cycles.values(), parity])
    print(n, r, 'image', image, 'kernel', len(high)-image)


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    for r in (3, 4):
        for n in range(2*r, 2*r+4):
            check(n, r)
    for x in combinations(range(8), 4):
        y = tuple(i for i in range(8) if i not in x)
        count = sum(alternating(a, b) and a[0] < b[0]
                    for a in combinations(x, 3) for b in combinations(y, 3))
        assert count % 2 == alternating(x, y)


if __name__ == '__main__':
    verify()

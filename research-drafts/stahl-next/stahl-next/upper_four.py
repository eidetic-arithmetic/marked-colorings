"""Cross-intersecting four-sets, at least four on each side. See Upper-Triples.md."""

from functools import cache
from math import comb as C

from cross_four import positive
from cross_mixed import bound, extensions, seeds


def allowance(n):
    return C(n, 4)-C(n-3, 4)-C(n-4, 4)+C(n-7, 4)+n-2


@cache
def pair_unions():
    # Three distinct triples and a pair, no common point.
    result = set()
    for rows in seeds(3, 3):
        for previous in extensions(max(rows).bit_length(), 2):
            if rows[0] & rows[1] & rows[2] & previous:
                continue
            masks = [0]
            for v in rows+(previous,):
                masks += [w | v for w in masks]
            result.add(tuple(v.bit_count() for v in masks))
    return sorted(result)


def margins(m):
    n = m+2
    upper = allowance(n)
    yield upper - (10*C(n-5, 2)+10*(n-5)+10)
    left = upper-C(m, 2)
    b = C(m, 3)-C(m-3, 3)+1
    d = C(m-4, 2)-1
    yield left-C(m, 2)-2*b
    one = C(m-1, 3)-C(m-4, 3)
    yield left-(C(m, 2)-C(m-4, 2))-one-2*b-d
    h = bound(m, 3, 4)
    # Bounds on the sum of |P| and |Z|. P empty, singleton, or has at least two pairs.
    k = h-4
    two = one+C(m-3, 2)+16
    yield two-16-(C(m, 4)-2*C(m-2, 4)+C(m-4, 4))
    for unions in pair_unions():
        value = 1+sum((-1)**i.bit_count()*C(m-x, 4) for i, x in enumerate(unions))
        yield k-value
        yield left-value-2*b+d
    yield k-two
    yield left-k-(b+d)
    yield left-k-C(m-1, 2)-b
    yield b-d-C(m-1, 2)-1
    yield left-h-16-b
    yield left-two-2*b
    yield left-k-2*(b-d)
    yield left-h-(b-1)-(C(m, 3)-C(m-2, 3)+1)


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for row in zip(*(margins(m) for m in range(14, 19))):
        positive(row)
    print('Cross-intersecting four-lists', len(pair_unions()), 'union patterns at one pair')


if __name__ == '__main__':
    verify()

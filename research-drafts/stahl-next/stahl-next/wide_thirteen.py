"""A common pair on thirteen points down to size 378. See wide-thirteen.md."""
from math import comb as C

from thirteen import K, force_points, small


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    for g in range(122, 496):
        assert K(g, 7, 4)-g > 117 or 495-K(g, 7, 4) <= 202
    for f in range(378, 496):
        lower = 13*330*(66*f*f-10*1287*f)
        upper = 25*1287*(13*202-5*f)*(5*f-13*(f-288))
        assert lower > upper

    ranges = [g for g in range(17, 122) if K(g, 7, 4)-g <= 117]
    assert ranges == list(range(17, 38))+list(range(92, 122))
    for g in ranges:
        force_points(g, 117, int(g >= 92), 2)
        if g <= 37 and K(g, 7, 4)-g <= 105:
            force_points(g, 105, 0, 3)

    # Missing members of the triangle, by the pair they contain.
    assert C(10, 3)-K(3, 6, 3) < 92-2
    assert 405-2*C(6, 3)+4 < 378
    assert 405-K(2, 6, 3)+2 < 378

    # limit, first and last diversity inclusive, trace size, allowed misses
    tests = [(117, 4, 10, 2, 2), (117, 11, 16, 2, 0),
             (96, 4, 4, 3, 1), (99, 5, 5, 3, 1), (105, 6, 16, 3, 1),
             (111, 4, 10, 3, 2)]
    for limit, first, last, k, miss in tests:
        nodes = sum(small(g, limit, k, miss) for g in range(first, last+1))
        print(13, 'charge', limit, 'diversity', first, last,
              'trace', k, 'misses', miss, 'prefixes', nodes)


if __name__ == '__main__':
    verify()

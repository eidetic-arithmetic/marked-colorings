"""The next sizes of intersecting families at fourteen. See wide-fourteen.md."""
from math import comb as C

from thirteen import K, force_points, small, two_point_shadow


SLOPES = ((0, 0), (1, 5), (4, 5), (1, 7), (1, 1), (2, 5),
          (3, 1), (0, 5), (0, 1000), (1, 100), (0, 20), (10, 50))


def cover_triples(g):
    """Rule out just two points of degree g-1 or more for 33 through 36."""
    D = 212+g
    for d in range(11, g-1):
        assert max(K(d, 8, 4), K(g-d, 7, 4))+K(g-d, 7, 3) > D
    for d in range(11):
        for b in range(d+1):
            for r in range(3, b+1):
                assert two_point_shadow(g, d, b, r, 8) > D
    # One of the two degrees equals g. The triples would have maximum
    # degree 10 and codegree 2, and at least two four-set covers.
    assert 3*(g-1) >= 4*10+7*8
    assert C(11, 4)-D >= 2


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    for g in range(167, 716):
        assert K(g, 8, 4)-g > 212 or 715-K(g, 8, 4) <= 266
    for f in range(503, 716):
        # Variance on 14 points, multiplied by 14*2002.
        lower = 14*9*(141*f*f-15*2002*f)
        upper = 2002*(14*266-5*f)*(5*f-14*(f-387))
        assert lower > upper
    assert [g for g in range(1, 167) if K(g, 8, 4) <= g+212] == (
        list(range(1, 47))+list(range(117, 167)))
    for g in range(117, 167):
        force_points(g, 212, 1, 2, 13, SLOPES)
    assert C(11, 3)-K(3, 7, 3) < 117-2
    assert 550-2*C(7, 3)+4 < 503 and 550-K(2, 7, 3)+2 < 503
    assert 550-C(7, 3)+1 < 517

    for g in range(19, 47):
        if K(g, 8, 4) <= g+198:
            force_points(g, 198, 0, 3, 13, SLOPES)
        if 33 <= g <= 36:
            force_points(g, 212, 0, 1, 13, SLOPES)
            force_points(g, 212, 1, 2, 13, SLOPES)
            cover_triples(g)
        else:
            force_points(g, 212, 0, 2, 13, SLOPES)
            force_points(g, 212, 1, 3, 13, SLOPES)

    tests = [(170, 4, 11, 3, 0), (184, 5, 11, 3, 1), (194, 6, 11, 3, 1),
             (198, 4, 11, 3, 2), (198, 12, 18, 3, 0),
             (212, 4, 11, 2, 2), (212, 12, 18, 2, 0)]
    for limit, first, last, k, miss in tests:
        nodes = sum(small(g, limit, k, miss, 13) for g in range(first, last+1))
        print(14, 'charge', limit, 'diversity', first, last,
              'trace', k, 'misses', miss, 'prefixes', nodes)


if __name__ == '__main__':
    verify()

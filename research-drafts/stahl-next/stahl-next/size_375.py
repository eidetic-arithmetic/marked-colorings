"""Size 375 on thirteen points. See size-375.md."""
from math import comb as C

from thirteen import K, force_points, small
from wide_fourteen import SLOPES


def two_fours(family):
    """Cover all sites by extensions of two four-sets."""
    for v in range(12):
        if family[0] >> v & 1:
            a = family[0] ^ (1 << v)
            common = 4095
            for f in family:
                if f & a != a:
                    common &= f
            if common.bit_count() >= 4:
                return True
    return False


def degrees(g):
    """Exception degree, lower bound on the whole degree at size at least 375."""
    for d in range(g+1):
        avoid = max(K(d, 7, 4), K(g-d, 6, 4))
        if avoid+K(g-d, 6, 3) > g+120 or d+avoid > 330:
            continue
        yield d, d+375-g-330+avoid


def variance(f, upper, lower, exact=False):
    """Variance bounds, both multiplied by 13*25*1287."""
    a = 13*330*(66*f*f-10*1287*f)
    b = (13*upper-5*f)*(5*f-13*lower)
    if exact:
        r = (5*f-13*lower) % (upper-lower)
        b -= 13*r*(upper-lower-r)
    assert a > 25*1287*b


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    assert 495-K(170, 7, 4) == 204
    for f in range(375, 496):
        variance(f, 204, f-288)
    for f in range(375, 378):
        variance(f, 229, 101, True)

    high = []
    for g in range(120, 170):
        if K(g, 7, 4)-g > 120:
            continue
        high.append(g)
        options = list(degrees(g))
        if g >= 146:
            assert 495-K(g, 7, 4) <= 229 and K(g, 7, 4)-g >= 118
            assert all(lower >= 101 for d, lower in options)
        else:
            assert g <= 127 and all(d <= 120 for d, lower in options)
            assert 120+11*max(d for d, lower in options if d < 118) < 5*g
    assert high == [120, 121, 122, 125, 126, 127, 146, 147, 148, 167, 168, 169]
    assert 2*118-127 > 120-C(6, 3)
    assert 405-20-K(2, 6, 3)+18 < 375
    for g in range(23, 120):
        if K(g, 7, 4)-g <= 120:
            force_points(g, 120, 1, 2, 12, SLOPES)
    nodes = [small(g, 120, 2, 2, also=two_fours) for g in range(14, 23)]
    print('Size 375, diversity 14 through 22, prefixes', nodes)


if __name__ == '__main__':
    verify()

"""Two largest exception degrees on thirteen points. See size-369.md."""
from collections import Counter

from size_375 import two_fours, variance
from thirteen import K, small, two_point_shadow
from wide_fourteen import SLOPES


# Upper bounds on a linear combination of one degree and one codegree.
RATIOS = ((1, 0), (0, 1), (1, 1), (1, 2), (2, 3), (3, 4), (5, 6),
          (6, 5), (7, 6), (4, 3), (3, 2), (2, 1), (3, 1))


def avoiding(g, d):
    return max(K(d, 7, 4), K(g-d, 6, 4))


def degrees(g, D):
    """Map a possible degree to the lower bound on forbidden sets through it."""
    return {d: K(g-d, 6, 3) for d in range(min(120, g)+1)
            if avoiding(g, d)+K(g-d, 6, 3) <= D and d+avoiding(g, d) <= 330}


def joint(g, D, d, b, r):
    """The four regions through the center, with two points distinguished."""
    a, c, u = d-r, b-r, g-d-b+r
    neither = 210-max(K(r, 7, 4), K(a, 6, 4), K(c, 6, 4), K(u, 5, 4))
    first = 120-max(K(c, 6, 3), K(u, 5, 3))
    second = 120-max(K(a, 6, 3), K(u, 5, 3))
    both = 45-K(u, 5, 2)
    return (neither+first+second+both >= 495-D
            and neither+second >= d and neither+first >= b)


def price(g, D, costs, d, b, r):
    """The ten other points, with codegrees measured against the second."""
    n = min(d, b)
    total, overlap = 5*g-d-b, 4*b-r
    pool = [(v, u) for v in costs if total-9*n <= v <= n
            for u in range(max(0, b+v-g), v+1)
            if two_point_shadow(g, b, v, u) <= D]
    if not pool:
        return False
    if any(10*max(x*v-y*u for v, u in pool) < x*total-y*overlap for x, y in RATIOS):
        return False
    room = 4*D-costs[b]-costs[d]
    return all(10*min(costs[v]-x*v-y*u for v, u in pool) <= room-x*total-y*overlap
               for x, y in SLOPES)


def tests(g, limit):
    D = g+limit
    if K(g, 7, 4) > D:
        return
    costs = degrees(g, D)
    for b in costs:
        if 11*b+max(costs) < 5*g:
            continue
        for d in costs:
            if d < b or d+11*b < 5*g or d+b+10*min(costs) > 5*g:
                continue
            for r in range(max(0, d+b-g), b+1):
                if (joint(g, D, d, b, r) and price(g, D, costs, d, b, r)
                        and price(g, D, costs, b, d, r)):
                    yield d, b, r


def high():
    assert 121+K(121, 7, 4) > 330
    assert 495-K(161, 7, 4) == 208
    for g in range(161, 8*495//13+1):
        for f in range(369, min(496, 496+g-K(g, 7, 4))):
            if 13*(f-g) < 5*f:
                continue
            low = f-288
            if g < 168:
                low = 90
                assert f-g >= low
                assert all(d+f-g-330+avoiding(g, d) >= low
                           for d in degrees(g, 495-f+g))
            variance(f, f-g, low, True)


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    high()
    counts = Counter()
    for g in range(23, 161):
        for d, b, r in tests(g, 126):
            assert g <= 43 or 56 <= g <= 64 or 77 <= g <= 120
            assert r >= g-1 and (r == g or g <= 37)
            counts[g-r] += 1
    print('Size 369, largest two degrees, comparisons by outliers', sorted(counts.items()),
          flush=True)
    nodes = [small(g, 126, 2, int(g <= 16), also=two_fours) for g in range(14, 23)]
    print('Size 369, diversity 14 through 22, prefixes', nodes)


if __name__ == '__main__':
    verify()

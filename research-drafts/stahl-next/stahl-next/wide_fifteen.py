"""Exception triples on fifteen points. See wide-fifteen.md."""
from math import comb as C

from thirteen import K, force_points, small
from wide_fourteen import SLOPES


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    for g in range(221, 1002):
        assert K(g, 9, 4)-g > 329 or 1001-K(g, 9, 4) <= 341
    for f in range(672, 1002):
        lower = 9*715*(273*f*f-21*3003*f)
        upper = 105*3003*15*(3*341-f)*(3*507-2*f)
        assert lower > upper
    assert [g for g in range(1, 221) if K(g, 9, 4) <= 329+g] == (
        list(range(1, 56))+list(range(166, 221)))
    for g in range(166, 221):
        force_points(g, 329, 0, 2, 14, SLOPES)
    assert C(12, 3)-C(8, 3) < 166
    for g in range(21, 56):
        force_points(g, 329, 0, 3, 14, SLOPES)
    for g in range(15, 21):
        force_points(g, 304, 0, 3, 14, SLOPES)

    for limit, lo, hi, miss in [(281, 4, 14, 0), (304, 3, 14, 1), (329, 4, 20, 2)]:
        nodes = sum(small(g, limit, 3, miss, 14) for g in range(lo, hi+1))
        print('fifteen, charge', limit, 'diversity', lo, hi,
              'triple misses', miss, 'prefixes', nodes)


if __name__ == '__main__':
    verify()

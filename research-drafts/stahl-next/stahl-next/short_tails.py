"""A common triple or a shorter list through a four-set. See short-tails.md."""
from functools import cache

from thirteen import small


@cache
def fours(site):
    return tuple(site ^ (1 << i) for i in range(site.bit_length()) if site >> i & 1)


def covered(family, misses):
    for site in family[:misses+1]:
        for q in fours(site):
            if sum(q & v != q for v in family) <= misses:
                return True
    return False


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    tables = {
        15: (20, (289, 309, 329)),
        14: (11, (170, 184, 198)),
    }
    for n, (top, prices) in tables.items():
        for outliers, limit in enumerate(prices):
            def alternative(family):
                return covered(family, outliers)

            start = 4+outliers
            nodes = sum(small(g, limit, 3, 0, n-1,
                              also=alternative if outliers else None)
                        for g in range(start, top+1))
            print(n, 'charge', limit, 'from', start, 'outliers', outliers,
                  'prefixes', nodes)


if __name__ == '__main__':
    verify()

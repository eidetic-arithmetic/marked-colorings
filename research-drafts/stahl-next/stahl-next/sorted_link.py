"""An original link over the points of least surplus. See sorted-link.md."""
from collections import Counter
from math import comb as C

from laminar import at_five
from link import (combine, fits, frontier, profiles, residual_tests, triangle,
                  types)


def exceptions(rows, m, p, r, u, limit, need):
    """Allowance on m points when at most limit of r have four leaves."""
    short = frontier((min(g, m-3), v) for (g, t, _), v in rows.items() if t < 4)
    four = frontier((min(g, m-4), v) for (g, t, _), v in rows.items() if t == 4)
    return max((u+count for i in range(min(r, limit)+1)
                for count, size in combine(short, four, p+r-i, i)
                if size >= need), default=None)


def exclude(n, q, j, p, r, u, E, L, T, rows):
    """q is the mass off a point x of weight five."""
    if q == 5 and u >= n-11:
        return 'six marks'

    limit = r
    if q == 4:
        assert u <= n-13
        if n-12-u <= 3:
            limit = n-13-u
    need = C(n, 5)+(5+q)*C(n-1, 4)-j*triangle(n)-u*T[5]
    m = min(12, max(10, j+9))
    e = exceptions(rows, m, p, r, u, limit, need)
    if e is None:
        return 'capacity'
    if j <= 3 and e < {10: 126, 11: 70, 12: 42}[m]:
        return 'small ground'

    m = j+p+3
    if 10 <= m < n and not fits(n, m, j, L, C(m, 5)-E, C(m-1, 4)):
        return 'sorted link'
    raise AssertionError((n, q, j, p, r, u, E, L, e))


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    counts = Counter()
    for n in range(16, 23):
        T = caps(n)
        rows = types(n, T)
        impossible = residual_tests(n, caps)
        for q in (4, 5, 6):
            for record, L in profiles(n, q, False, T, rows, impossible, 5, at_five):
                _, _, _, j, p, r, u, E = record
                counts[q, exclude(n, q, j, p, r, u, E, L, T, rows)] += 1
    print('weight five, sorted link', sorted(counts.items()))


if __name__ == '__main__':
    from five import caps
    verify(caps)

"""At least one unfilled mark at fifteen points. See paid-fifteen.md."""
from collections import Counter
from functools import cache

from link import types
from low_fifteen import remaining
from paired_cycles import options
from retained_fourteen import allowances
from surplus_fifteen import total
from triple_fifteen import build


def large_table(caps):
    rows = types(15, caps(15))
    # The long three-leaf cases have a stronger split at length five.
    a, b = [allowances((1001-size, g, t) for (g, t, _), size in rows.items()
                       if (t == 3 and g >= 5) == long) for long in (False, True)]
    return sorted(a+b)


@cache
def cycle(m, u, groups, forest):
    splits = options(groups)
    if any(forest(h+u, q, t, p) or (p+t == 0 and h+u+q <= 9)
           for h, q, t, p in splits):
        return 'forest'
    if m == 14:
        if any(t+p == 0 and h+u+3*q <= 20 for h, q, t, p in splits):
            return 'matching'
    else:
        assert m == 15
        if not u and groups == ((3, 2),)*5:
            return 'pairs'


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    assert forest(9, 0, 0, 1)
    rows = (row for h in (1, 2) for row in remaining(h, Counter()))
    table = large_table(caps)
    strict = [v for v in table if v[2] < 4]
    counts = Counter()
    for Y, j, s, slack in rows:
        if s >= 2 or Y[1].weight > 1 or j+s != 6:
            continue
        h = Y[0].weight
        counts[h, s, 'rows'] += 1
        x = total(Y)
        for rest, A in build(table, x.other, 180, slack):
            for _, B in build(strict, x.strict, 215, rest):
                groups = tuple(sorted(A+B))
                method = cycle(15-s, x.hm, groups, forest)
                assert method, (Y, groups)
                counts[h, s, method] += 1
    assert [counts[h, s, 'rows'] for h in (1, 2) for s in (0, 1)] == [30, 165, 12, 77]
    for key, n in sorted(counts.items()):
        print('fifteen, no shortfall', key, n)


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

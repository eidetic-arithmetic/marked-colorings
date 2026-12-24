"""At fourteen points a first failure has only unit marks. See unit-fourteen.md."""
from collections import Counter
from itertools import product

from few_units import profiles, total
from no_surplus import bill, lists, tables
from paired_cycles import options


def blocks(u):
    # Exceptional sites are five-subsets of the same six marks.
    yield u, 0
    if u >= 2:
        yield max(0, u-4), 1
    if u >= 5:
        yield 0, 2


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    choices = tables(caps)
    counts = Counter()
    schedules = Counter()
    for d, i, v, rest, j, slack in profiles(lambda d, i: d == 1 and i <= 6):
        if v or j <= 5:
            continue
        assert j in (6, 7)
        P = total(rest)
        assert not P.hm or i == 5 or (i == 6 and P.hm >= 3)
        marked = [y for y in rest if y.colors() < y.weight]
        required = sorted(y.weight for y in marked for _ in range(y.weight-y.colors()))
        medium = j-slack//34
        if j == 6:
            assert len(required) == 1 and medium >= 3
            if required == [1]:
                assert medium >= 4
        elif required == [2, 2]:
            assert medium >= 5
        else:
            assert required == [1, 2] and slack <= 19
            assert P.strict == 1
        key = (i, j, tuple(required))
        counts[key] += 1
        for Z in choices(P):
            if bill(Z) > P.cost()+slack:
                continue
            if required == [1, 2]:
                # One strict class at the double. Every four-leaf class is regular.
                assert Z[-1][1] <= 3
            G = tuple((g, t) for g, t in lists(Z) if g > 1)
            for a in range(j-4):  # a triangles, j-5-a classes with triple and two sites
                b = j-5-a
                assert any(forest(h+r+2*b, q, t+b, p+s+a)
                           for (h, q, t, p), (r, s) in product(options(G), blocks(P.hm)))
                schedules[key] += 1
    assert sum(counts.values()) == 16
    print('fourteen, eliminating a double, rows and schedules',
          [(key, counts[key], schedules[key]) for key in sorted(counts)])


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

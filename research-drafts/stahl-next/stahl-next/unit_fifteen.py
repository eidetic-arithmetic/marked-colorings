"""Eliminating a double at fifteen. See unit-fifteen.md."""
from collections import Counter
from itertools import combinations

from six_double import cases, distributions, room
from surplus_fifteen import total
from two_surpluses import HIDE, portions


def center_limit(Y):
    z = sum(v.weight > 0 for v in Y)
    m = sum(v.weight == 1 and v.hm > 0 for v in Y)
    if z == 6:
        return m <= 1
    if z in (7, 8):
        return m <= z-4
    return True


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    stages = Counter()
    stats = Counter()
    for Y, j, slack in distributions(2):
        if j <= 6:
            continue
        stages[j, 'initial'] += 1
        if not center_limit(Y):
            continue
        stages[j, 'centers'] += 1
        z = sum(v.weight > 0 for v in Y)
        found = False
        for rest, V, L, Q, b in cases(Y, j, slack):
            assert j == 7 and z in (5, 6)
            assert b[15] <= 3 if z == 5 else b[14] <= 31
            found = True
            stats[z, 'comparisons'] += 1
            D = tuple(v for v in rest if v.count() < v.weight)
            assert 1 <= len(D) <= 2
            space = [room(j, y, V, L, Q) for y in D]
            assert min(space) >= 0
            for fee, limit in ((245, 6), (365, 4)):
                n = sum(s//fee for s in space)
                assert n <= limit
                stats[z, fee] = max(stats[z, fee], n)

            full = tuple(v for v in rest if v.count() == v.weight)
            assert sum(v.weight == 0 for v in full) >= 2
            for x in {total(I) for I in combinations(full, 2)}:
                for g in portions(x, V, Q):
                    a, q = L[3]+g[3], L[4]+g[4]
                    assert a+6*q <= 16
                    assert q < len(HIDE[0, 2]) and a+4 <= HIDE[0, 2][q]
                    assert q < len(HIDE[1, 1]) and a+2 <= HIDE[1, 1][q]
                    stats[z, 'price'] = max(stats[z, 'price'], a+6*q)
        if found:
            stats[z, 'rows'] += 1
    assert [stats[z, 'rows'] for z in (5, 6)] == [4, 5]
    print('fifteen, double with at least seven small', sorted(stages.items()))
    for z in (5, 6):
        print('fifteen, double with support', z, 'rows, comparisons, counts, price',
              [stats[z, k] for k in ('rows', 'comparisons', 245, 365, 'price')])


if __name__ == '__main__':
    verify()

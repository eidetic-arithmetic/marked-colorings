"""Necessary marked centers at masses nine and ten. See marked-supply.md."""
from collections import Counter
from math import comb

from link import combine, triangle, types
from mass_ten import expensive, hm_room, hm_test
from paid_centers import allowances, charges, long_gap, profiles
from triple_units import mix, nonpair, possible


def deletion(row, c, charge, slack, h):
    n, W, j, d, a, u, k, f = row
    U = u-k
    total = a+2*d
    for i in range(U+1):
        companions = max(0, i-U+h)
        room = hm_room(row, c, charge, slack, i, companions)
        if room < 0:
            return 'charge'
        total = min(total, room//long_gap(n-i))
    if not possible(j-c, u+2*(a+d+c), a, d, total, min(total, 2*d)):
        return 'sorted'
    for m, need in ((10, 126), (11, 85), (12, 42)):
        t = n-m-U
        if t > a-f:
            continue
        b = t+f
        q = min(b, total)
        s = u+2*(b-q)
        if s+(m-4)*q < need or m == 12 and mix(s, q):
            return str(m)
    assert row == (24, 10, 4, 6, 0, 15, 4, 0) and h == 4 and c == 0
    assert n-U == 13 and room == 2 and total == 0
    assert comb(12, 4)-nonpair(13)-room > triangle(13)
    assert u+2*d+3*(j-1) < 126
    return 'projection'


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    counts = Counter()
    for n in range(16, 29):
        rows = types(n, caps(n))
        table = [allowances(rows, m) for m in range(9, 13)]
        charge, slack = charges(n, caps)
        for W, K, target in ((9, 4, 8), (10, 6, 13)):
            for j, d, a, u in profiles(n, W, caps, table, K):
                for k in range(max(0, u-n+13), min(u, K)+1):
                    U = u-k
                    cut = 14 if (W, k) == (10, 2) else target
                    for f in range(min(a+1, W-k+1, cut-2*k)):
                        if not expensive(n, u, a, k, f):
                            continue
                        row = n, W, j, d, a, u, k, f
                        for c in range(1 if n < 18 else j+1):
                            if not hm_test(row, c, charge, slack):
                                continue
                            if k and U >= 2 and 2*k+f+1 < cut:
                                assert any(hm_room(row, c, charge, slack, i,
                                                   min(i-1, k), repeated=True) < 0
                                           for i in range(2, U+1)), (row, c)
                            for h in range(min(k+1, U+1, cut-2*k-f)):
                                if cut > target and h == 2 and f == 7:
                                    continue
                                counts[W, deletion(row, c, charge, slack, h)] += 1
        combine.cache_clear()
    print('marked supply', sorted(counts.items()))


if __name__ == '__main__':
    from five import caps
    verify(caps)

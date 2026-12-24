"""Removing the last triple mark at fifteen. See triple-fifteen.md."""
from collections import Counter
from itertools import combinations, product
from math import comb

from link import types
from middle_fifteen import allowances
from mixed_matchings import LIMITS
from paired_cycles import options
from surplus_fifteen import lists, rows, total


def build(table, n, base, slack, start=0):
    """Multisets in nondecreasing table order."""
    if not n:
        yield slack, ()
        return
    for i in range(start, len(table)):
        cost, g, t = table[i]
        if cost-base > slack:
            break
        for left, group in build(table, n-1, base, slack+base-cost, i):
            yield left, ((g, t),)+group


def cycles(Y, j, s, slack, table, forest):
    x = total(Y)
    # At unit centers, first pay the HM exceptions individually.
    # A single pair in the common block can pay any four of them.
    hm = [(x.hm, 0)]
    u = sum(v.hm for v in Y if v.weight)
    if u:
        z = sum(v.weight > 0 for v in Y)
        m = sum(v.weight > 0 and v.hm > 0 for v in Y)
        assert all(v.weight <= 1 or not v.hm for v in Y)
        assert z == 6 or (z == 7 and m >= 3)
        hm.append((x.hm-min(u, 4), 1))
    extra = [(0, 0, 0)]  # sites, triples, pairs
    if j+s == 7:
        extra = [(0, 0, 1), (1 if slack <= 29 else 2, 1, 0)]
    strict = [v for v in table if v[2] < 4]
    count = 0
    for rest, A in build(table, x.other, 180, slack):
        for _, B in build(strict, x.strict, 215, rest):
            for a, b, c in extra:
                assert any(forest(h+r+a, q, t+b, p+l+c)
                           for (r, l), (h, q, t, p) in product(hm, options(tuple(sorted(A+B)))))
                count += 1
    return count


def at_most_one_surplus(Y, j, s, slack):
    # No medium class can be assigned at the only deficit point.
    deficit = [v for v in Y if v.count() < v.weight]
    assert len(deficit) == 1 and deficit[0].weight == 3 and deficit[0].count() == 2
    k = 3-s
    assert j-slack//55 >= k
    miss = 1 if slack <= 29 else 2
    pos = tuple(v for v in Y if v.extra())
    full = tuple(v for v in Y if v.count() == v.weight)
    assert len(pos) == s and sum(v.weight == 0 for v in full) >= k
    # Fewer distinct new centers are padded with ordinary points.
    bound = 0
    for I in set(combinations(full, k)):
        for a, q in lists(total(pos+I), slack):
            bound = max(bound, a+8*q+k*miss)
    if k == 2:
        assert 4*bound < 7*10
    else:
        assert k == 3 and bound < 10
    return bound


def two_surpluses(Y, j, slack):
    pos = [v for v in Y if v.extra()]
    D = [v for v in Y if v.count() < v.weight]
    assert len(pos) == 2 and 1 <= len(D) <= 2
    # A triangle always permits a light choice off D.
    assert sum(v.weight == 3 or v in D for v in Y) < 3
    for y in set(Y)-set(D):
        points = pos if y.extra() else pos+[y]
        for a, q in lists(total(points), slack):
            # Triple with two extra sites. Hit up to three four-sets too.
            assert (7*(a+2)+54*q <= 236 or
                    6*(a+2) <= LIMITS[0, 1, 3]*(10-4*max(0, q-3)))
            if y.weight <= 1:
                # Opposite pair of a triangle.
                assert 2*a+14*q <= 52 or a+4*max(0, q-3) <= 9
    n = 13-len(D)
    best = 0
    x = total(Y)
    for cost, _, a, q in allowances(x, slack):
        hard = min(j, (slack+x.fee()-cost)//55)
        v = (j-hard)*55+hard*{11: 210, 12: 293}[n]+a+(n-4)*q
        best = max(v, best)
    assert best < comb(n, 5)
    return best


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    table = sorted({(1001-size, g, t) for (g, t, _), size in types(15, caps(15)).items()})
    cases, schedules, peak = Counter(), Counter(), Counter()
    for Y, j, s, slack in rows(3, Counter()):
        if j == 4:  # middle-fifteen.md
            continue
        key = (s, j)
        cases[key] += 1
        if s < 2:
            assert j+s in (6, 7)
            schedules[key] += cycles(Y, j, s, slack, table, forest)
            if j+s == 7:
                peak[key] = max(peak[key], at_most_one_surplus(Y, j, s, slack))
        else:
            assert s == 2
            n = 13-sum(v.count() < v.weight for v in Y)
            peak[key, n] = max(peak[key, n], two_surpluses(Y, j, slack))
    assert sum(cases.values()) == 27
    for key, count in sorted(cases.items()):
        print('fifteen, triple mark, surplus and small', key,
              'rows', count, 'schedules', schedules[key],
              'maximum', peak[key] if key[0] < 2 else [peak[key, n] for n in (11, 12)])


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

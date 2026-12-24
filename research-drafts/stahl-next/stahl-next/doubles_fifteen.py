"""At most one double mark at fifteen. See doubles-fifteen.md."""
from collections import Counter
from itertools import product
from math import comb

from link import types
from low_fifteen import remaining
from middle_fifteen import allowances
from mixed_matchings import LIMITS
from paired_cycles import options
from surplus_fifteen import lists, total
from triple_fifteen import build


def one_surplus(Y, slack, table, forest):
    x = total(Y)
    hm = [(x.hm, 0)]
    u = sum(v.hm for v in Y if v.weight)
    if u:
        assert sum(v.weight > 0 for v in Y) == 6 and u <= 4
        hm.append((x.hm-u, 1))
    strict = [v for v in table if v[2] < 4]
    counts = Counter()
    for rest, A in build(table, x.other, 180, slack):
        for _, B in build(strict, x.strict, 215, rest):
            opts = options(tuple(sorted(A+B)))
            if any(forest(h+a, q, t, p+b)
                   for (a, b), (h, q, t, p) in product(hm, opts)):
                counts['forest'] += 1
            else:
                assert not x.hm and (0, 9, 0, 0) in opts
                counts['nine'] += 1
    return counts


def hit(a, q, triangle):
    # Up to three four-sets, plus the pair or triple.
    p, t = int(triangle), int(not triangle)
    return any(6*a <= LIMITS[p, t, k]*(10-4*(q-k)) or a+4*(q-k) < 10
               for k in range(min(q, 3)+1))


def two_surpluses(Y, j, slack):
    pos = [v for v in Y if v.extra()]
    D = [v for v in Y if v.count() < v.weight]
    assert len(pos) == 2 and 1 <= len(D) <= 2
    for y in set(Y)-set(D):
        points = pos if y.extra() else pos+[y]
        for a, q in lists(total(points), slack):
            assert 2*a+14*q <= 52 or hit(a, q, True)
            assert 7*(a+2)+54*q <= 236 or hit(a+2, q, False)
    n = 13-len(D)
    x = total(Y)
    best = 0
    for cost, _, a, q in allowances(x, slack):
        t = min(j, (x.fee()+slack-cost)//55)
        best = max(best, (j-t)*55+t*{11: 210, 12: 293}[n]+a+(n-4)*q)
    assert best < comb(n, 5)
    return n, best


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    assert forest(0, 7, 0, 1)
    table = sorted({(1001-size, g, t) for (g, t, _), size in types(15, caps(15)).items()})
    counts, cycles, peak = Counter(), Counter(), Counter()
    for Y, j, s, slack in remaining(2, Counter()):
        if Y[1].weight < 2:
            continue
        counts[s, j] += 1
        if s == 1:
            assert j == 5
            cycles.update(one_surplus(Y, slack, table, forest))
        elif j == 4:
            assert s == 2 and slack < 4*55
            for a, q in lists(total(Y), slack):
                assert 16*a+56*q < 630 and 7*(a+2)+27*q < 237
                peak['triple'] = max(peak['triple'], 7*(a+2)+27*q)
        else:
            assert s == 2 and j in (5, 6)
            n, bound = two_surpluses(Y, j, slack)
            peak[str(n)] = max(peak[str(n)], bound)
    assert sum(counts.values()) == 33
    print('fifteen, several doubles, rows', sorted(counts.items()))
    print('fifteen, cycle tests', sorted(cycles.items()), 'maxima', sorted(peak.items()))


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

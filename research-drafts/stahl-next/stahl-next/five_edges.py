"""Prescribed centers beside large lists. See five-edges.md."""
from collections import Counter

from paid_fifteen import large_table
from paired_cycles import options
from triple_fifteen import build


def method(h, q, t, p, forest):
    if forest(h, q, t, p):
        return 'forest'
    if h+q+t+p <= 10 and q+t+p <= 5 and forest(0, q, t, p):
        return 'five edges'
    if not q and p <= 1 and p+t == 6 and h <= 2:
        return 'five triples'
    if not t and p == 1 and 16*h+48*q < 264:
        return 'pair'
    if not p and t == 1 and 40*h+128*q < 792:
        return 'triple'


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    table = large_table(caps)
    stats = Counter()
    order = ['forest', 'five edges', 'five triples', 'pair', 'triple']
    for u in range(1353//125+1):
        for n in range((1353-125*u)//180+1):
            slack = 1353-125*u-180*n
            for budget, L in build(table, n, 180, slack):
                splits = options(tuple(sorted(L)))
                for pair, triple, extra, price in ((1, 0, 0, 0), (0, 1, 1, 0), (0, 1, 2, 30)):
                    if price > budget:
                        continue
                    found = {method(h+u+extra, q, t+triple, p+pair, forest)
                             for h, q, t, p in splits}
                    assert found-{None}, (u, L, pair, extra)
                    stats[next(key for key in order if key in found)] += 1
    assert sum(stats.values()) == 19928
    print('Fourteen, one extra trace beside large classes', sorted(stats.items()))


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

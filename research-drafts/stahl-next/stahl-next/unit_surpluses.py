"""Two surplus points force exactly five unit marks. See unit-surpluses.md."""
from collections import Counter
from itertools import combinations_with_replacement as multisets

from two_surpluses import portions, survivors


# Minimum cost above 85, upper size after deleting the one unpaid point.
PRICES = ((0, 3), (5, 36), (21, 37), (33, 120), (36, 293))


def test(j, rest, U, V, L, Q, budgets):
    assert U.weight == 2 and U.other == 4 and L[-2:] == (0, 4)
    D = [y for y in rest if y.weight > y.count()]
    assert len(D) == 1
    x = D[0]
    assert x.weight-x.count() == j-4
    for y in rest:
        if y == x:
            continue
        assert y.count() == y.weight <= 1
        assert all(g[-2:] in ((0, 0), (2, 0), (0, 1)) for g in portions(y, V, Q))

    lost = max(a+8*q for _, _, _, a, q in portions(x, V, Q))
    need = 792-32-lost+V.fee(12)-x.fee(12)
    assert need >= 797
    p = budgets[13]
    floor = 0
    if x.weight == 1:
        assert (p, Q[-2:]) in ((127, (2, 2)), (145, (6, 0)))
        floor = 5 if p == 127 else 21
    else:
        assert x.weight == 2 and (p, j) in ((117, 5), (113, 6))
        assert all((q == 0 and a <= 4) or (q == 1 and a == 1)
                   for _, _, _, a, q in portions(x, V, Q))

    best = 0
    for group in multisets(PRICES, j):
        if group[0][0] < floor or sum(c for c, size in group) > p:
            continue
        w = group.count(PRICES[-1])
        if w <= 2:
            best = max(best, sum(size for c, size in group))
            continue
        assert w == 3
        low = [c for c, size in group if c != 36]
        if p == 117:
            assert low[0] == 0 and low[1] <= 5
        elif p == 113:
            assert low[:2] == [0, 0] and low[2] <= 5
        else:
            assert p == 127 and low == [5, 5]
    assert best < need
    return p, best, need


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    results, left = Counter(), {}
    for h in (1, 2):
        for Y, j, comparisons in survivors(h, Counter()):
            if h == 2 and Y[0].count() == 3:
                continue  # strict-lists.md
            if h == 1 and sum(y.weight for y in Y) == 5:
                assert j not in left
                left[j] = len(comparisons)
                continue
            for info in comparisons:
                results[test(j, *info)] += 1
    assert sum(results.values()) == 6 and left == {5: 558, 6: 174, 7: 10}
    print('Slack, capacity with at most two unrestricted, need', sorted(results.items()))
    print('Two surpluses, five units, small count', sorted(left.items()))


if __name__ == '__main__':
    verify()

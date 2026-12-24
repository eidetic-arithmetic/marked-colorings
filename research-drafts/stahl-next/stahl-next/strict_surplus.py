"""A double mark cannot be one of two surplus points. See strict-lists.md."""
from collections import Counter

from two_surpluses import OTHER, STRICT, survivors


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    for table, intercept in [(STRICT, 199), (OTHER, 152)]:
        assert all(c >= intercept+8*(a+6*q) for c, _, _, a, q in table)
    assert all(c >= 274+8*b for b, c in enumerate((275, 282, 305)))
    assert (3003-3*199-4*152-4*274-330)//8 == 46
    assert 4*21-6+46 < 126
    assert 6*23+7*7 < 252

    cases = Counter()
    for Y, j, comparisons in survivors(2, Counter()):
        if Y[0].count() != 3:
            continue
        assert j in (5, 6) and sum(y.weight > 0 for y in Y) == 5
        assert not any(y.hm or (y.count() and not y.weight) for y in Y)
        for rest, U, V, L, Q, budgets in comparisons:
            assert U.strict == 3 and U.other == 2
            assert V.strict == 0 and V.other == 7-j
            assert budgets[15] <= (103 if j == 5 else 8)
            assert L[-2:] in ((10, 3), (3, 5), (4, 5))
            cases[j, L[-2:]] += 1
    assert cases == {(5, (10, 3)): 5, (5, (3, 5)): 12,
                     (5, (4, 5)): 4, (6, (3, 5)): 1}
    print('Double surplus, small count, (sites, quadruples)', sorted(cases.items()))


if __name__ == '__main__':
    verify()

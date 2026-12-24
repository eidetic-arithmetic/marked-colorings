"""Filter the 742 comparisons using the four-leaf exclusion. See last-triples.md."""
from collections import Counter
from itertools import combinations_with_replacement

from two_surpluses import STRICT, add, survivors


def totals(n):
    return {add(*group) for group in combinations_with_replacement(STRICT, n)}


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    old, new = Counter(), []
    for Y, j, cases in survivors(1, Counter()):
        if sum(y.weight for y in Y) != 5:
            continue
        old[j] += len(cases)
        at_surplus, elsewhere = totals(4), totals(7-j)
        for rest, U, V, L, Q, budgets in cases:
            assert U.other == 4 and V.other == 7-j
            if L in at_surplus and Q in elsewhere:
                assert Q == ((215, 123, 63, 2, 0) if j == 6 else (0,)*5)
                new.append((j, L, budgets[15]))
    assert old == {5: 558, 6: 174, 7: 10}
    assert sorted(new) == [
        (6, (1000, 590, 315, 6, 3), 138),
        (6, (1020, 604, 324, 4, 4), 118),
        (7, (1020, 604, 324, 4, 4), 58),
    ]
    print('Two surpluses before four-leaf exclusion', sorted(old.items()))
    print('Small count, four large classes at surplus, remaining charge', sorted(new))


if __name__ == '__main__':
    verify()

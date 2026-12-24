"""At most two surplus points at order fifteen. See low-fifteen.md."""
from collections import Counter
from itertools import combinations

from surplus_fifteen import lists, rows, total


def reduce_row(Y, j, s, slack):
    pos = [v for v in Y if v.extra()]
    assert len(pos) == s
    if s <= 2:
        return
    if s >= 4:
        assert any(all(a+7*q < 85 for a, q in lists(total(I), slack))
                   for I in combinations(pos, 4))
        return 'eleven'
    assert total(pos).count() == 7
    if total(pos).hm:
        return 'short'
    other = total([v for v in Y if not v.extra()])
    room = 3003-275*j-255*7-other.fee()
    if room < 0:
        return 'short'
    assert j == 3 and room == 33
    assert all(a+4*q+5*7 < 42 for a, q in lists(other, room))
    return 'ordinary'


def remaining(h, counts):
    for Y, j, s, slack in rows(h, counts):
        reason = reduce_row(Y, j, s, slack)
        if reason:
            counts[reason] += 1
            continue
        yield Y, j, s, slack


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    for h in (1, 2):
        counts, left = Counter(), Counter()
        for Y, j, s, slack in remaining(h, counts):
            d, z = sum(v.weight == 2 for v in Y), sum(v.weight > 0 for v in Y)
            assert d <= 3 and 5 <= z <= (12, 10, 6, 6)[d]
            assert s <= 2 and 6-s <= j <= 10
            left[d, s] += 1
        assert sum(left.values()) == (1350 if h == 1 else 733)
        print('fifteen, largest weight', h, 'tests', sorted(counts.items()))
        print('fifteen, remaining by doubles and surpluses', sorted(left.items()))


if __name__ == '__main__':
    verify()

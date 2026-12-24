"""At least five small classes at order fifteen. See four-small.md."""
from collections import Counter
from math import comb as C

from low_fifteen import remaining
from middle_fifteen import budget, choices
from thirteen import K, force_points
from wide_fourteen import SLOPES


def ten_points():
    """At charge 340 force either a near triangle or a center with 24 off it on ten."""
    for g in range(222, 1002):
        assert K(g, 9, 4)-g > 340 or 1001-K(g, 9, 4) <= 342
    for f in range(661, 1002):
        assert 9*715*(273*f*f-21*3003*f) > 105*3003*15*(3*342-f)*(3*508-2*f)
    assert [g for g in range(1, 222) if K(g, 9, 4)-g <= 340] == (
        list(range(1, 57))+list(range(154, 222)))
    for g in range(21, 57):
        force_points(g, 340, 1, 3, 14, SLOPES)
    for g in range(154, 222):
        force_points(g, 340, 1, 2, 14, SLOPES)
    assert C(12, 3)-K(2, 8, 3) < 154-2


def triple(a, q):
    return 7*a+27*q <= 236 or (a, q) == (3, 8)


def rule(Y, pos, L, Q):
    x, z = sum(v.weight for v in pos), Y[0].weight
    bill, restricted, a, q = map(sum, zip(*L, Q))
    if a+3*q <= 24+bool(q):
        return 'cycle'
    w = 3003-bill
    b = 4*163+budget(Y, 4, pos, L, restricted)
    if b < 4*163:
        return 'charge'
    # Even a triangle with three outliers, including a lost vertex.
    assert 16*(a+3)+56*q < 630 and a+3+4*q <= 41
    if w < 2*275+2*330 and 3*23+a+6*q < 126:
        return 'three on fifteen'
    if triple(a+2, q):
        if w < 4*330:
            return 'one on fifteen'
        if b < 4*199:
            return 'one on fourteen'
    if x+z <= 3:
        if w < 4*330:
            return 'five lists'
        if w < 2*330+2*341 and 3*24+a+6*q < 126:
            return 'charge 340'

    # Any smaller charge would already allow removal of that one class.
    lo15, lo14 = 275, 163
    if triple(a, q) and a+4*q+3 <= 41:
        lo15, lo14 = 282, 171
    if triple(a+1, q):
        lo15 = 305
        if a+4*q+5 <= 41:
            lo14 = 195
    if 3*23+a+6*q < 126:
        if w < 2*lo15+2*330 or b < 2*lo14+2*213:
            return 'three after lower charges'
        # At least two classes above 212. Both others cost at most 198.
        if triple(a, q) and b < lo14+199+2*213 and 2*11+a+7*q < 85:
            return 'two on fourteen'

    assert z == 2 and x == 2 and w < lo15+3*330
    assert 2*55+2*293+a+8*q < C(12, 5)
    return 'only double'


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    ten_points()
    for h in (1, 2):
        tests = Counter()
        n = 0
        for Y, j, s, slack in remaining(h, Counter()):
            if j != 4 or Y[1].weight == 2:
                continue
            pos = [v for v in Y if v.extra()]
            assert len(pos) == s == 2 and all(v.count() >= v.weight for v in Y)
            n += 1
            for L, Q in choices(Y, slack):
                tests[rule(Y, pos, L, Q)] += 1
        assert n == (459 if h == 1 else 227)
        print('fifteen, four small, maximum weight', h, 'rows', n, sorted(tests.items()))


if __name__ == '__main__':
    verify()

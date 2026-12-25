"""No three or four doubles on a support of five. See heavier-five.md."""
from collections import Counter

from link import combine, triangle, types
from mass_ten import expensive
from paid_centers import allowances, charges, long_gap, profiles
from triple_units import nonpair, possible


def exclusion(n, W, j, d, a, u, c, caps, charge, slack):
    r = j-c
    paid = 3 if W == 8 else 8
    if not expensive(n, u, a, 0, min(a, paid)):
        return 'paid'
    total, strict = a+2*d, 2*d
    for i in range(u+1):
        m = n-i
        room = slack(m, j, d, a, u-i)-r*(nonpair(m)-charge(m)[0])+i
        if m == n and c:
            room -= c*(triangle(n)-caps(n)[1+(n >= 22)])
        if room < 0:
            return 'HM'
        total = min(total, room//long_gap(m))
        strict = min(strict, total)

    ordinary = a-3 if W == 8 else a-4-total
    for h in range(1, min(ordinary, n-u-12)+1):
        m = n-u-h
        long = min(h, total) if W == 8 else 0
        cost = u+2*(h-long)+(m-4)*long
        room = slack(m, j, d, a-h, 0)-r*(nonpair(m)-charge(m)[0])+cost
        if room < 0:
            return 'ordinary'
        total = min(total, long+room//long_gap(m))
        strict = min(strict, room//long_gap(m))

    assert not possible(r, u+2*(a+d+c), a, d, total, strict)
    return 'sorted'


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    counts = Counter()
    for n in range(16, 27):
        classes = types(n, caps(n))
        initial = [allowances(classes, m) for m in range(9, 13)]
        charge, slack = charges(n, caps)
        for W in (8, 9):
            for j, d, a, u in profiles(n, W, caps, initial, 0):
                for c in range(1 if n < 18 else j+1):
                    reason = exclusion(n, W, j, d, a, u, c, caps, charge, slack)
                    counts[W, reason] += 1
        combine.cache_clear()
    print('three or four doubles among five marks', sorted(counts.items()))


if __name__ == '__main__':
    from five import caps
    verify(caps)

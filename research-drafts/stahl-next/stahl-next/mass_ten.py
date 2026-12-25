"""The total weight is at most ten. See mass-ten.md."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb as C

from link import combine, triangle, types
from paid_centers import allowances, charges, long_gap, profiles
from triple_units import mix, nonpair, possible


def paid(W, z):
    """Upper limits on k and k+f for W = 11,12."""
    doubles = W-z
    if doubles == 6:
        assert W == 12 and z == 6
        return 7, 12
    units = z-doubles
    return min(units, z-(5 if z <= 9 else 4)), W if doubles >= 3 else units


def expensive(n, u, a, k, f):
    """Erase the assignments and take the cheapest n-m other classes."""
    U, V = u-k, a-f
    assert 0 <= U < n-12 and V >= 0
    for m, cost in ((10, 126), (11, 85), (12, 42)):
        if U+V >= n-m:
            q = n-m-U+f
            if u+(m-4)*q < cost or m == 12 and mix(u, q):
                return False
    return True


def hm_room(row, c, charge, slack, i, h, lost=0, repeated=False):
    """Remove i unassigned HM and h companions. At least lost HM shrink."""
    n, W, j, d, a, u, k, f = row
    m = n-i+int(repeated)
    room = slack(m, j, d, a, u-i-h)+i+h
    if repeated:
        room -= C(m-1, 4)
    room -= (j-c)*(nonpair(m)-charge(m)[0])
    return room-lost*(C(m-6, 3)+1)


def hm_test(row, c, charge, slack, penalties=None):
    """First allow any companions. Then take the ones in a given order."""
    n, W, j, d, a, u, k, f = row
    U = u-k
    total = a+2*d
    if penalties is None:
        steps = ((i, min(i, k), 0) for i in range(U+1))
    else:
        t = len(penalties)-1
        if t > U:
            return False
        steps = ((U-t+h, h, lost) for h, lost in enumerate(penalties))
    for i, h, lost in steps:
        m = n-i
        room = hm_room(row, c, charge, slack, i, h, lost)
        if room < 0:
            return False
        total = min(total, room//long_gap(m))
    return possible(j-c, u+2*(a+d+c), a, d, total, min(2*d, total))


@cache
def groups(k, lo=1):
    if not k:
        return [()]
    return [(s,)+p for s in range(lo, min(k, 6)+1) for p in groups(k-s, s)]


def arrangements(z, k):
    """Tag, group sizes, repeated groups, lower bounds on shrinking HM."""
    for sizes in groups(k):
        if min(sizes) < k-(z-6) or sizes.count(1) > C(z-k, 5):
            continue
        for t in range(len(sizes)+1):
            for dup in sorted(set(combinations(sizes, t))):
                if 6 in dup:
                    continue
                lost = tuple(sum(s-1 for s in dup[t-h:]) for h in range(t+1))
                yield 'ordinary', sizes, dup, lost
    if z == 11:
        for s in range(1, min(k, 6)):
            r = k-s
            if r > 6:
                continue
            for left in range(2):
                for right in range(1+(r < 6)):
                    dup = tuple(sorted((s,)*left+(r,)*right))
                    t = len(dup)
                    lost = tuple(sum(v-1 for v in dup[t-h:]) for h in range(t+1))
                    yield 'arrow', (s, r), (left, right), lost
        for t in range(1, min(k, 3)+1):
            yield 'mixed', (), (), (0,)+tuple(k-h for h in range(1, t+1))


def final_test(row, z, c, charge, slack, counts):
    n, W, j, d, a, u, k, f = row
    assert W == 11 and z in (10, 11) and k >= 4
    if u-k >= 2:
        assert hm_room(row, c, charge, slack, 2, 1, repeated=True) < 0
    for tag, sizes, dup, lost in arrangements(z, k):
        if not hm_test(row, c, charge, slack, lost):
            continue
        assert z == 11
        counts[tag, sizes] += 1
        if tag == 'ordinary' and k == 4:
            assert sizes == dup == (1, 1, 1, 1)
            assert (n, j, d, a, u, c) in ((22, 4, 0, 7, 13, 0), (23, 4, 0, 7, 14, 0))
            assert n-u+k == 13 and hm_room(row, c, charge, slack, u-k, 4) <= 8
            assert C(12, 4)-nonpair(13)-triangle(13) == 8
            assert u+6*a+3*j < 126
        elif tag == 'ordinary' and k in (5, 6):
            assert f >= 4 and n >= 18
            assert sizes in ((1, 1, 1, 1, 1), (1, 1, 1, 2), (1, 2, 3), (2, 2, 2))
        elif tag == 'ordinary':
            assert sizes in ((2, 2, 3), (2, 5))
        else:
            assert tag == 'arrow' and sizes in ((1, 6), (2, 5), (5, 2))
            assert n >= 21 and f >= 3
            assert sizes != (1, 6) or dup == (1, 0)


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    prelim, counts = Counter(), Counter()
    for n in range(16, 31):
        T = caps(n)
        table = types(n, T)
        initial = [allowances(table, m) for m in range(9, 13)]
        charge, slack = charges(n, caps)
        for W in range(11, 17):
            for j, d, a, u in profiles(n, W, caps, initial, W):
                assert W <= 13 and W-max(0, u-n+13) <= 10
                if W == 13:
                    for c in range(j+1):
                        assert not possible(j-c, u+2*(a+d+c), a, d, a+2*d, 2*d)
                    continue
                for z in range((W+1)//2, W+1):
                    K, F = paid(W, z)
                    for k in range(max(0, u-n+13), min(K, u)+1):
                        for f in range(min(F-k, a)+1):
                            if not expensive(n, u, a, k, f):
                                continue
                            row = n, W, j, d, a, u, k, f
                            for c in range(1 if n < 18 else j+1):
                                prelim[W, z, 'input'] += 1
                                if z == 6:
                                    assert not possible(j-c, u+2*(a+d+c), a, d, a+2*d, 2*d)
                                elif hm_test(row, c, charge, slack):
                                    prelim[W, z, 'left'] += 1
                                    final_test(row, z, c, charge, slack, counts)
        combine.cache_clear()
    for W, z in sorted({(W, z) for W, z, _ in prelim}):
        print('mass test', W, z, prelim[W, z, 'input'], prelim[W, z, 'left'])
    for tag, sizes in sorted(counts):
        print('mass test', tag, sizes, counts[tag, sizes])


if __name__ == '__main__':
    from five import caps
    verify(caps)

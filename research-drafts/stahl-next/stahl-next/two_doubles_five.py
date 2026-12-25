"""At most one double among five marks of total weight at most seven."""
from collections import Counter
from math import comb as C

from link import combine, triangle, types
from no_triple import test
from paid_centers import allowances, charges, long_gap, profiles
from triple_units import mix, nonpair, splits


def reduced(row, c, long, three, many, charge, slack, stats):
    n, W, j, d, a, u, k, f = row
    r = j-c
    args = n, r, u, a, d+c, k, f, long, three, many
    assert test(*args)
    if test(*args, limit=5):
        return
    pairs = a-long+d+c-three-many
    eligible = three if n >= 20 else 0
    if u+pairs+eligible+long >= n-12+5:
        q = max(0, n-12+5-u-pairs-eligible)
        if mix(u+2*(n-12+5-u-q)+eligible, q):
            return
    stats['five assignments'] += 1
    assert d+c-many-(three if n < 20 else 0) >= 5
    for h in range(min(a, n-u-12)+1):
        m = n-u-h
        removed_long = max(0, h-(a-long))
        cost = u+2*(h-removed_long)+(m-4)*removed_long
        extra = r*(nonpair(m)-charge(m)[0])
        extra += (long-removed_long+three+2*many)*long_gap(m)
        room = slack(m, j, d, a-h, 0)+cost-extra
        if room < 0:
            return
    stats['restriction'] += 1
    if three:
        stats['projection'] += 1
        assert m == 14 and (n == 19 and r == 3 or 21 <= n <= 26 and r == 2)
        assert room < C(13, 4)-triangle(14)-nonpair(14) == 8
        # Move one of the small classes with three original exceptions.
        s = 9+r-1
        losses = u+2*(a+d+c)+three+3+(s-6)*long+(s-5)*many
        assert losses < (126 if s == 10 else 85)
    else:
        assert n >= 21, args
        stats['three losses'] += 1


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    stats = Counter()
    for n in range(16, 27):
        classes = types(n, caps(n))
        initial = [allowances(classes, m) for m in range(9, 13)]
        charge, slack = charges(n, caps)
        for j, d, a, u in profiles(n, 7, caps, initial, 0):
            row = n, 7, j, d, a, u, 0, 0
            for c, total, strict in splits(*row, caps, charge, slack):
                assert n >= 18
                stats['rows'] += 1
                for long in range(min(a, total)+1):
                    limit = min(2*d, strict, total-long)
                    for many in range(limit//2+1):
                        for three in range(min(d-many, limit-2*many)+1):
                            reduced(row, c, long, three, many, charge, slack, stats)
        combine.cache_clear()
    print('two doubles among five marks', sorted(stats.items()))


if __name__ == '__main__':
    from five import caps
    verify(caps)

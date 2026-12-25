"""No two doubles at mass nine. See three-doubles.md."""
from collections import Counter

from link import combine, triangle, types
from mass_ten import expensive
from paid_centers import allowances, charges, long_gap, profiles
from triple_units import mix, nonpair, possible


def exclusion(n, z, j, d, a, u, k, f, c, caps, charge, slack):
    r = j-c
    base = u+2*(a+d+c)
    total, strict = a+2*d, 2*d
    if not possible(r, base, a, d, total, strict):
        return 'initial'
    U, V = u-k, a-f
    for i in range(U+1):
        if k == 2:
            h = int(i == U and i > 0 and f < 2)
        else:
            h = int(k and i > 0 and f < 4)
        m = n-i
        room = slack(m, j, d, a, u-i-h)+i+h-r*(nonpair(m)-charge(m)[0])
        if c and m == n:
            room -= c*(triangle(n)-caps(n)[1+(n >= 22)])
        if room < 0:
            return 'HM'
        total = min(total, room//long_gap(m))
        strict = min(strict, total)
    if not possible(r, base, a, d, total, strict):
        return 'sorted'

    t = n-12-U
    assert 0 < t <= V
    # Among the V unassigned lists choose t avoiding one full
    # marked center when there are fewer than eight such lists.
    skip = z == 6 and n >= 17 and not k and f == 7 and t < V < 8
    deleted = t+(5 if skip else f)
    q = min(deleted, total)
    assert mix(u+2*(deleted-q), q)
    return 'skip' if skip else 'loss'


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    counts = Counter()
    for n in range(16, 30):
        rows = types(n, caps(n))
        table = [allowances(rows, m) for m in range(9, 13)]
        charge, slack = charges(n, caps)
        for j, d, a, u in profiles(n, 9, caps, table, 2):
            for z, limits in ((6, (7 if n >= 17 else 9, 4)), (7, (5, 3, 2))):
                for k, limit in enumerate(limits):
                    if not 0 <= u-k < n-12:
                        continue
                    for f in range(min(a, limit)+1):
                        if not expensive(n, u, a, k, f):
                            continue
                        for c in range(1 if n < 18 else j+1):
                            reason = exclusion(n, z, j, d, a, u, k, f, c,
                                               caps, charge, slack)
                            counts[z, reason] += 1
        combine.cache_clear()
    print('multiple doubles at nine', sorted(counts.items()))


if __name__ == '__main__':
    from five import caps
    verify(caps)

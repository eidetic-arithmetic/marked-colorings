"""Intersecting exceptions and repeated singleton groups. See thirtyfive.md."""
from functools import cache
from math import comb as C
from pathlib import Path

from laminar import L, choose, dot, saturated, unit_profiles
from thirtysix import S, cliques, labelled, rebate

# Number of distinct pure exceptions, second copies at two centers,
# designated pairs at a common center, one-marked-leaf four-stars.
# Use zero for a bound whose discount is not used in the case.
LIMITS = {
    0: (0, 0, 0, 0),
    1: (1, 1, 0, 0),
    2: (0, 0, 0, 0),
    3: (4, 1, 4, 0),
    4: (2, 2, 0, 0),
    5: (4, 2, 2, 2),
    6: (4, 4, 0, 0),
}
ODD = (1, 3, 5)


@cache
def aligned(m, c, h):
    """h prescribed disjoint pairs of singleton groups with equal neighbors."""
    r = sum(j*v for j, v in enumerate(c, 1))
    assert r <= m and 2*h <= c[0]
    free = m-r+h
    total = sum(v*L(m+1, j) for j, v in enumerate(c, 1) if v)
    once = sum((v-(2*h if j == 1 else 0))*(C(free+j, 4)-C(free, 4))
               for j, v in enumerate(c, 1))
    return total-2*C(m, 4)+2*C(free, 4)+once


def unit_cost(m, p, y, lo, levy, price, pay, limit, reserve=()):
    best = rebate(m, p, y, lo, levy, price, reserve)
    if pay:
        for c, excess in unit_profiles(m):
            r = sum(i*a for i, a in enumerate(c, 1))
            if r > m:
                best = max(best, dot(p, c)+limit*pay-y*excess)
                continue
            credit = reserve[r] if r < len(reserve) else 0
            w = saturated(m, c)
            skip = min(lo, 4*c[0]+c[1])
            refund = max(0, y*w-levy)*skip
            for h in range(1, min(limit, c[0]//2)+1):
                lost = aligned(m, c, h)
                assert lost >= excess
                best = max(best, dot(p, c)+h*pay+refund-y*(lost+w*lo)-credit)
    return best


def majority(z, k, j):
    """j-subsets of the marks in which a fixed k-subset is a majority."""
    return sum(choose(k, a)*choose(z-k, j-a) for a in range(j//2+1, j+1))


def bills(n, T, z, d, case, row):
    m = n-z
    y = row[:6]
    edge, _, levy, hm, lower, upper = row[6:12]
    p, q = row[12:17], row[17:20]
    first, second, split, pay, single = row[20:]
    limit = 3 if z == 5 and d <= 2 else 4 if z == 5 or case >= 3 else 5
    for item in labelled(n, z, T, limit, case == 2):
        kind, t, k, f, rest, marked, is_hm, pure, e, g, size = item
        one = False
        if kind == 'marked' and t == 4:
            if case in (4, 5, 6) and k in (2, 3):
                continue
            if case == 6 and k:
                continue
            one = k == 1 and case == 5

        base = dot(y, f)+rest*(max(y[1:]) if marked else S)-hm*is_hm
        if g > d:
            base -= (g-d)*p[size-1]
        value = base+e*(edge+lower-upper+levy*g)-single*one
        if case == 0 or kind != 'ordinary' or not is_hm:
            yield value
            continue

        # One primary copy per distinct exception.
        yield value-first*pure-sum(a*majority(z, k, j) for j, a in zip(ODD, q))
        if not pure:
            # Its ordinary edges were entered by the primary copy.
            yield base
            continue

        # The second copy. In cases 1 and 6 allow either geometry at one price.
        yield value-second-split
        if case in (3, 5):
            yield value-second-(5-d)*pay

        # Any later copy has no useful payments on selected unit layers.
        assert not e and g == 5
        yield dot(y[2:], f[2:])+d*C(m-1, 3)*y[1]+rest*S-hm


def margin(n, T, z, d, case, lo, hi, row):
    m, b, units = n-z, n-9+z+d, z-d
    y = row[:6]
    edge, price, levy, hm, lower, upper = row[6:12]
    p, q = row[12:17], row[17:20]
    first, second, split, pay, single = row[20:]
    count, separate, together, one = LIMITS[case]
    assert min(row) >= 0 and max(y) <= S
    assert not any(row[17:]) or case
    assert not any(row[20:]) or count
    assert not pay or together
    assert not single or one
    demand = tuple(((1+i)*C(z, i)+d*choose(z-1, i-1))*C(m, 5-i)
                   for i in range(6))
    required = dot(y, demand)+lower*lo-upper*hi
    required += min((S-y[0])*i+edge*e-units*price*h
                    for e, i, h in cliques(m))
    required -= units*unit_cost(m, p, y[1], lo, levy, price, pay, together)
    required -= hm*(n-12 if z == 5 else b-3)
    required -= 4*sum(a*C(z, j) for j, a in zip(ODD, q))
    required -= (first+second)*count+split*separate+single*one
    return required-b*max(bills(n, T, z, d, case, row))


def cases(z, d):
    if z == 5 and d <= 1:
        return (1,)
    if z == 6 and d <= 1:
        return (2, 3, 4, 5, 6)
    return (0,)


def verify(caps):
    n = 35
    T = caps(n)
    start = {(z, d, c): 0 for d, stop in enumerate((9, 8, 7, 5))
             for z in range(5, stop+1) for c in cases(z, d)}
    margins = []
    for line in Path(__file__).with_suffix('.txt').read_text().splitlines():
        z, d, case, lo, hi, *row = map(int, line.split())
        assert start[z, d, case] == lo <= hi
        start[z, d, case] = hi+1
        gap = margin(n, T, z, d, case, lo, hi, row)
        assert gap > 0, (z, d, case, lo, hi, gap)
        margins.append(gap)
    assert all(end > 5*(n-9+z+d) for (z, d, _), end in start.items())
    proved = {(n, z+d, z) for z, d, _ in start}
    print(n, 'profiles', len(proved), 'rows', len(margins), 'minimum margin', min(margins))
    return proved


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import caps
    verify(caps)

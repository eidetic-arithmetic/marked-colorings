"""Independent four-sets needing additional payments. See thirtythree.md."""
from functools import cache
from math import comb as C
from pathlib import Path

from laminar import choose, dot
from thirtyfour import bills
from thirtyfive import LIMITS, ODD, cases, unit_cost
from thirtysix import S
from triangle_prices import lower, plain8


@cache
def isolated(s, c, rate, single_edge=False):
    """Zero and single neighbors of a mark, with a price on high degrees."""
    best = 0
    for p in range(1+min(2*rate//c, s) if c else 1):
        # 2u + cp = 2 rate. Both quantities below are scaled by eight.
        zero = 2*plain8(s, 4, 4*rate-2*c*p)
        if single_edge and s >= 4:
            # Every edge in an unhit four-set pays for at most one demand.
            slope = 8*(2*rate-c*p)*C(s, 2)//3
            zero = max(zero, min(16*C(s, 4), slope))
        one = min(plain8(s-k, 3, 4*p)+8*rate*k for k in range(s+1))
        best = max(best, (zero+c*one)//8-4*s*rate)
    return best


@cache
def reserve(m, r, rate, single_edge=False):
    if r >= m:
        return 0
    return min(isolated(m-r+q, r-2*q, rate, single_edge) for q in range(1+r//2))


def pure_limit(z, d):
    assert d <= 4
    if z == 5:
        return 2
    return 8 if z <= 9 else 2*(4*z//5)


def margin(n, T, z, d, case, lo, hi, row):
    m, b, units = n-z, n-9+z+d, z-d
    y = row[:6]
    edge, price, levy, hm, left, right = row[6:12]
    p, q = row[12:17], row[17:20]
    first, second, split, pay, single, triangle, close, pure, k = row[20:29]
    weights = tuple(zip(row[29:29+2*k:2], row[30:29+2*k:2]))
    rest = row[29+2*k:]
    mix = tuple(zip(rest[::3], rest[1::3], rest[2::3]))
    count, separate, together, one = LIMITS[case]
    assert len(weights) == k and len(rest) == 3*len(mix) and units >= 0
    assert min(row) >= 0 and max(y) <= S and not y[0] and close <= triangle
    assert not any(row[20:25]) or count
    assert not pay or together
    assert not single or one
    assert not pure or case == 0
    extra = sum(w for rate, w in weights)
    assert y[1]+extra <= S
    credit = [sum(w*reserve(m, r, rate) for rate, w in weights) for r in range(m)]
    high = units*sum(w*rate for rate, w in weights)

    demand = tuple(((1+i)*C(z, i)+d*choose(z-1, i-1))*C(m, 5-i)
                   for i in range(6))
    required = dot(y, demand)+left*lo-right*hi
    # sum (deg-4)_+ = 2E - 4m + sum (4-deg)_+
    required += lower(m, S, edge-2*high, units*price+high, triangle, mix)+4*m*high
    required -= units*unit_cost(m, p, y[1], lo, levy, price, pay, together, credit)
    required -= hm*(n-12 if z == 5 else b-3)
    required -= 4*sum(a*C(z, j) for j, a in zip(ODD, q))
    required -= (first+second)*count+split*separate+single*one+pure*pure_limit(z, d)
    return required-b*max(bills(n, T, z, d, case, row, extra, pure))


def verify(caps):
    n = 33
    T = caps(n)
    start = {(z, d, c): 0 for d, stop in enumerate((10, 9, 8, 6, 5))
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

"""Triangle prices in the ordinary graph of a first failure. See thirtyfour.md."""
from math import comb as C
from pathlib import Path

from laminar import choose, dot
from thirtyfive import LIMITS, ODD, cases, majority, unit_cost
from thirtysix import S, labelled
from triangle_prices import charge, lower


def bills(n, T, z, d, case, row, extra=0, pure_price=0):
    m = n-z
    y = row[:6]
    edge, _, levy, hm, left, right = row[6:12]
    p, q = row[12:17], row[17:20]
    first, second, split, pay, single, triangle, close = row[20:27]
    max_marked = max(y[1]+extra, *y[2:])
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

        value = dot(y, f)+rest*(max_marked if marked else S)-hm*is_hm
        value -= pure_price*pure
        value += e*(edge+left-right+levy*g)-single*one
        value += charge(kind, t, k, e, triangle, close)
        if g > d:
            value -= (g-d)*p[size-1]
        if kind != 'ordinary' or not is_hm:
            yield value
            continue

        # Only pure exceptions can repeat. In case 0 all copies pay the same
        # pure price and only primary copies earn the majority discounts.
        yield value-first*pure-sum(a*majority(z, k, j) for j, a in zip(ODD, q))
        if not pure:
            continue
        if case == 0:
            yield value
            continue

        yield value-second-split
        if case in (3, 5):
            yield value-second-(5-d)*pay
        assert not e and g == 5
        yield dot(y[2:], f[2:])+d*C(m-1, 3)*y[1]+rest*S-hm


def margin(n, T, z, d, case, lo, hi, row):
    m, b, units = n-z, n-9+z+d, z-d
    y = row[:6]
    edge, price, levy, hm, left, right = row[6:12]
    p, q = row[12:17], row[17:20]
    first, second, split, pay, single, triangle, close = row[20:27]
    mix = tuple(zip(row[27::3], row[28::3], row[29::3]))
    count, separate, together, one = LIMITS[case]
    assert len(row) == 27+3*len(mix) and units >= 0
    assert min(row) >= 0 and max(y) <= S and not y[0] and close <= triangle
    assert not any(row[20:25]) or count
    assert not pay or together
    assert not single or one
    demand = tuple(((1+i)*C(z, i)+d*choose(z-1, i-1))*C(m, 5-i)
                   for i in range(6))
    required = dot(y, demand)+left*lo-right*hi
    required += lower(m, S, edge, units*price, triangle, mix)
    required -= units*unit_cost(m, p, y[1], lo, levy, price, pay, together)
    required -= hm*(n-12 if z == 5 else b-3)
    required -= 4*sum(a*C(z, j) for j, a in zip(ODD, q))
    required -= (first+second)*count+split*separate+single*one
    return required-b*max(bills(n, T, z, d, case, row))


def verify(caps):
    n = 34
    T = caps(n)
    start = {(z, d, c): 0 for d, stop in enumerate((10, 9, 7, 6))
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

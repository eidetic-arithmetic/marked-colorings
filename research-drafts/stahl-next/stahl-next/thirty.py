"""Integer certificates for rank five at order 30. See thirty.md."""
from math import comb as C
from pathlib import Path

import overlap_prices
from laminar import L, choose, dot
from retained_five import verify as verify_restriction
from thirtyfive import LIMITS, ODD, cases, majority
from thirtyone import graph, triangle_charge
from thirtysix import S, labelled
from thirtythree import pure_limit
from thirtytwo import (MINIMA, OFFSET, allowed, cost2, forest_check, ordinary_rest,
                       removal2, traces)


CENTERS = {6: 3, 7: 3, 8: 6, 9: 7}
BOUNDS = {**LIMITS, 7: (4, 0, 4, 0), 8: (4, 1, 4, 0)}


def exception_cases(z, d):
    return range(2, 9) if (z, d) == (6, 0) else cases(z, d)


def terms(data):
    """Read a count and groups of four integers twice, then graph triples."""
    result = []
    for _ in range(2):
        count = data[0]
        pos = 1+4*count
        assert pos <= len(data)
        result.append(tuple(tuple(data[i:i+4]) for i in range(1, pos, 4)))
        data = data[pos:]
    assert data and len(data) % 3 == 0
    return result[0], result[1], tuple(tuple(data[i:i+3]) for i in range(0, len(data), 3))


def double_discount(m, kind, g, groups, size, e, price, p, available):
    """Price forced sites through the double, allowing either location of a group."""
    if not price:
        return 0
    if kind == 'ordinary':
        count = C(m-1, 3)-C(m-1-e, 3)
    else:
        count = e*C(m-2, 2)-2*(m-3)*(e == 3)
    if g == groups:
        return price*count
    assert g == groups+1
    return min(price*L(m+1, size), price*count+p[size-1]+available)


def bills(n, caps, z, d, case, cl, row, maximum, removals, color, available):
    m = n-z
    y, p, q = row[:6], row[12:17], row[17:20]
    edge, _, levy, hm, left, right = row[6:12]
    first, second, split, pay, single, triangle, _ = row[20:27]
    pure_price, mate, t0, s0, inactive, short, quad = row[27:34]
    path, centers = row[34:36]
    divisor = 4 if z == 6 else 4*z//3
    for item in labelled(n, z, caps(n), 4 if case >= 3 else 5, case == 2):
        kind, t, k, f, rest, _, is_hm, pure, e, g, size = item
        if not allowed(kind, t, k, 3 if case == 7 else case, d):
            continue
        if case >= 3 and (kind, t, k) == ('marked', 4, 4):
            continue
        a, b, c, h = traces(kind, t, k)
        value = dot(y, f)-hm*is_hm+e*(edge+left-right+levy*g)
        value += triangle_charge(d, kind, t, k, e, triangle, row[36:39])
        value += overlap_prices.class_price(z, d, case, kind, t, k, row)
        if kind == 'marked' and is_hm:
            value -= centers
        if (kind, t, k) == ('ordinary', 5, 3):
            value -= path//divisor
        if case == 5 and (kind, t, k) == ('marked', 4, 1):
            value -= single
        groups = g if kind == 'marked' and t >= 4 and d == 1 else max(0, g-d)
        if groups:
            value -= groups*p[size-1]
        allowance = color+e*available if e else 0
        value += (z-d-groups)*allowance
        value -= double_discount(m, kind, g, groups, size, e, row[44], p, allowance)
        if h:
            yield value+rest*maximum-inactive-quad-path
            if cl == 2:
                continue
            rest = n-5
        ordinary = min(rest, ordinary_rest(m, caps, kind, t, k))
        value += ordinary*S+(rest-ordinary)*maximum
        value -= inactive*(a or (cl <= 1 and (c or h)) or (cl == 0 and b))
        value -= short*c+quad*(a or h)+pure_price*pure+path*a
        value += (sum(w*cost2(kind, t, k, a2, r, cap) for a2, r, cap, w in removals)+1)//2
        if kind != 'ordinary' or not is_hm:
            yield value
            continue
        yield value+(mate+t0-first)*pure-sum(v*majority(z, k, j) for j, v in zip(ODD, q))
        if pure:
            if case != 7:
                yield value-mate-second-split+s0
            if case in (3, 5, 7, 8):
                yield value-mate-second-(5-d)*pay


def margin(n, caps, z, d, case, cl, xmin, xmax, lo, hi, row):
    m, b, units = n-z, n-9+z+d, z-d
    y, q = row[:6], row[17:20]
    edge, price, _, hm, left, right = row[6:12]
    first, second, split, pay, single, triangle, unused = row[20:27]
    pure, _, t0, s0, inactive, short, quad = row[27:34]
    path, centers = row[34:36]
    alpha, beta = row[45:47]
    weights, removals, mix = terms(row[58:])
    count, separate, together, one = BOUNDS[case]
    assert m >= 19 and 0 <= d <= min(4, z) and cl in range(6)
    assert min(row) >= 0 and max(y) <= S and not y[0] and not unused
    assert not row[44] or (d == 1 and row[44] <= y[1])
    assert max(row[36:39]) <= triangle
    assert not d or not any(row[39:44]+row[47:58])
    assert not any(row[47:50]) or (not d and case in (3, 7, 8))
    assert not centers or (z in CENTERS and d <= 1)
    assert not any(row[20:25]) or count
    assert not pay or together
    assert not single or one
    assert not pure or case == 0
    assert not inactive or cl < 5
    assert not short or cl == 2
    assert not quad or cl == 3
    high = units*sum(w*h for h, _, _, w in weights)
    color = sum(w*c for _, c, _, w in weights)
    available = sum(w*a for _, _, a, w in weights)
    maximum = max(y[1]+sum(w for _, _, _, w in weights), y[2]+row[42], *y[3:])
    assert maximum <= S
    demand = tuple(((1+i)*C(z, i)+d*choose(z-1, i-1))*C(m, 5-i)
                   for i in range(6))
    required = dot(y, demand)+left*lo-right*hi+alpha*xmin-beta*xmax
    required -= 3*C(m, 4)*row[44]
    required += graph(m, edge, units*price, high, triangle, mix, alpha, beta)
    required -= overlap_prices.unit_total(m, z, d, case, lo, row, weights, together)
    required += overlap_prices.paired(m, z, d, case, lo, hi, xmax, row)
    required -= hm*(b-3)+CENTERS.get(z, 0)*centers
    required -= 4*sum(a*C(z, j) for j, a in zip(ODD, q))
    required -= (first+second)*count+split*separate+single*one+pure*pure_limit(z, d)
    minimum = (1, 1) if case == 3 and not d else MINIMA.get(case, (0, 0))
    required += dot((t0, s0), minimum)
    slack = b-(m-8)
    required -= inactive*(slack-OFFSET[cl])+3*short+quad*(slack-4)+path*slack
    required += sum(w*removal2(m, a2, r, cap) for a2, r, cap, w in removals)//2
    return required-b*max(bills(n, caps, z, d, case, cl, row, maximum, removals, color, available))


def verify(caps, forest):
    verify_restriction(caps)
    forest_check(forest)
    n = 30
    needed = {(z, d, c) for d, stop in enumerate((11, 10, 9, 8, 7))
              for z in range(6, stop+1) for c in exception_cases(z, d)}
    start, margins = {}, []
    for line in Path(__file__).with_suffix('.txt').read_text().splitlines():
        z, d, case, cl, xmin, xmax, lo, hi, *row = map(int, line.split())
        key = z, d, case, cl, xmin, xmax
        assert key[:3] in needed and start.get(key, 0) == lo <= hi
        start[key] = hi+1
        gap = margin(n, caps, *key, lo, hi, row)
        assert gap > 0, (key, lo, hi, gap)
        margins.append((gap, key, lo, hi))
    for key in needed:
        assert {k[3] for k in start if k[:3] == key} in ({5}, set(range(5)))
    for key in {k[:4] for k in start}:
        end = 0
        bound = 5*(n-9+key[0]+key[1])
        for k in sorted(k for k in start if k[:4] == key):
            assert start[k] > bound and end == k[4] <= k[5]
            end = k[5]+1
        assert end > 2*bound
    proved = {(n, z+d, z) for z, d, _ in needed}
    print(n, 'profiles', len(proved), 'rows', len(margins), 'minimum margin', *min(margins))
    return proved


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import caps, forest
    verify(caps, forest)

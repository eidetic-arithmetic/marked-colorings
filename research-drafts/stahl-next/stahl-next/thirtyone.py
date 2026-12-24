"""Price pairs of marks and paths on an ordinary cycle. See thirtyone.md."""
from math import comb as C
from pathlib import Path

import paired_marks
from laminar import L, choose, dot, saturated, unit_profiles
from retained_five import verify as verify_restriction
from thirtyfive import LIMITS, ODD, aligned, cases, majority
from thirtysix import S, incident, labelled
from thirtythree import pure_limit, reserve
from thirtytwo import (MINIMA, OFFSET, allowed, cost2, forest_check, ordinary_rest,
                       read_weights, removal2, traces)
from triangle_prices import fifth10


def triangle_charge(d, kind, t, k, e, price, closes):
    if not e:
        return 0
    if t == 5:
        if not 1 <= k <= 3:
            return 0
        wedges = 3 if k == 1 and not d else C(e, 2)
        return wedges*(price-closes[k-1])
    tri = kind == 'triangle'
    wedges = int(e == 3) if tri else C(e, 2)
    possible = (p for h, p in enumerate(closes, 1)
                if k <= h and t-k-int(tri) <= 4-h)
    return wedges*price+max(possible, default=0)*e*(1 if t == 4 else 4)


def graph(m, edge, short, high, triangle, mix, alpha, beta):
    assert sum(w for u, v, w in mix) == S
    assert sum((3*u+(m-3)*v)*w for u, v, w in mix) <= 5*triangle
    return m*min(
        sum(w*fifth10(m, d, u, v) for u, v, w in mix)
        + 5*edge*d-10*short*max(0, 4-d)-10*high*max(0, d-4)
        + 10*(beta-alpha)*max(0, d-6)
        for d in range(m))//10


def unit_total(m, units, case, lo, row, weights):
    """Sum of the maximum rebates over the selected unit marks."""
    y, price, levy = row[1], row[7], row[8]
    p, pay = row[12:17], row[23]
    high, low = row[43:45]
    limit = LIMITS[case][2]
    assert all(v+j*(units-1)*high <= y*L(m+1, j) for j, v in enumerate(p, 1))
    credit = [sum(w*reserve(m, r, rate, True) for rate, w in weights) for r in range(m)]
    any_group = small = 0
    for c, excess in unit_profiles(m):
        r = sum(j*a for j, a in enumerate(c, 1))
        raw = dot(p, c)+(units-1)*high*max(0, r-10)
        raw += ((units-1)*low*max(0, 8-r)+1)//2
        if r < m:
            raw -= credit[r]
        bound = 4*c[0]+c[1]
        w = saturated(m, c) if lo else 0
        bonus, repeat = incident(m, c)
        top = 0
        for s in {0, bound, min(lo, bound), min(bound, 2*r)}:
            ends = max(0, 4*r-2*s)
            extra = min(y*repeat, min(price, y*bonus)*ends)
            top = max(top, raw-s*levy-y*(excess+w*max(0, lo-s))-extra)
        if pay:
            if r > m:
                top = max(top, raw+limit*pay-y*excess)
            else:
                refund = max(0, y*w-levy)*min(lo, bound)
                for copies in range(1, min(limit, c[0]//2)+1):
                    loss = aligned(m, c, copies)
                    top = max(top, raw+copies*pay+refund-y*(loss+w*lo))
        any_group = max(any_group, top)
        if not c[3]:
            small = max(small, top)
    return any_group+(units-1)*small if case == 2 else units*any_group


def bills(n, caps, z, d, case, cl, row, maximum, removals):
    m = n-z
    y, p, q = row[:6], row[12:17], row[17:20]
    edge, _, levy, hm, left, right = row[6:12]
    first, second, split, pay, single, triangle, _ = row[20:27]
    pure_price, mate, t0, s0, inactive, short, quad = row[27:34]
    path, centers = row[34:36]
    divisor = 4 if z == 6 else 4*z//3
    for item in labelled(n, z, caps(n), 4 if case >= 3 else 5, case == 2):
        kind, t, k, f, rest, _, is_hm, pure, e, g, size = item
        if not allowed(kind, t, k, case, d):
            continue
        if case >= 3 and (kind, t, k) == ('marked', 4, 4):
            continue
        a, b, c, h = traces(kind, t, k)
        value = dot(y, f)-hm*is_hm+e*(edge+left-right+levy*g)
        value += triangle_charge(d, kind, t, k, e, triangle, row[36:39])
        value += paired_marks.charge(z, kind, t, k, row[39:45])
        if kind == 'marked' and is_hm:
            value -= centers
        if (kind, t, k) == ('ordinary', 5, 3):
            value -= path//divisor
        if case == 5 and (kind, t, k) == ('marked', 4, 1):
            value -= single
        # Four-leaf centers cannot be the only nonunit.
        groups = g if kind == 'marked' and t >= 4 and d == 1 else max(0, g-d)
        if groups:
            value -= groups*p[size-1]
        if h:
            # A four-leaf class absent on all ordinary sites still exists in case 2 of traces.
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
            yield value-mate-second-split+s0
            if case in (3, 5):
                yield value-mate-second-(5-d)*pay


def margin(n, caps, z, d, case, cl, xmin, xmax, lo, hi, row):
    m, b, units = n-z, n-9+z+d, z-d
    y, q = row[:6], row[17:20]
    edge, price, _, hm, left, right = row[6:12]
    first, second, split, pay, single, triangle, unused = row[20:27]
    pure, _, t0, s0, inactive, short, quad = row[27:34]
    path, centers = row[34:36]
    alpha, beta = row[45:47]
    weights, removals, mix = read_weights(row[:34]+row[47:])
    count, separate, together, one = LIMITS[case]
    assert m >= 20 and 0 <= d <= min(4, z) and cl in range(6)
    assert min(row) >= 0 and max(y) <= S and not y[0] and not unused
    assert max(row[36:39]) <= triangle and (not d or not any(row[39:45]))
    assert not centers or (z <= 7 and d <= 1)
    assert not any(row[20:25]) or count
    assert not pay or together
    assert not single or one
    assert not pure or case == 0
    assert not inactive or cl < 5
    assert not short or cl == 2
    assert not quad or cl == 3
    high = units*sum(w*rate for rate, w in weights)
    maximum = max(y[1]+sum(w for _, w in weights), y[2]+row[42], *y[3:])
    assert maximum <= S
    demand = tuple(((1+i)*C(z, i)+d*choose(z-1, i-1))*C(m, 5-i)
                   for i in range(6))
    required = dot(y, demand)+left*lo-right*hi+alpha*xmin-beta*xmax
    required += graph(m, edge, units*price, high, triangle, mix, alpha, beta)
    required -= unit_total(m, units, case, lo, row, weights)
    required += C(z, 2)*paired_marks.minimum(m, lo, hi, xmax, y[2], row[39:45])
    required -= hm*(b-3)+3*centers
    required -= 4*sum(a*C(z, j) for j, a in zip(ODD, q))
    required -= (first+second)*count+split*separate+single*one+pure*pure_limit(z, d)
    required += dot((t0, s0), MINIMA.get(case, (0, 0)))
    slack = b-(m-8)
    required -= inactive*(slack-OFFSET[cl])+3*short+quad*(slack-4)+path*slack
    required += sum(w*removal2(m, a2, r, cap) for a2, r, cap, w in removals)//2
    return required-b*max(bills(n, caps, z, d, case, cl, row, maximum, removals))


def verify(caps, forest):
    verify_restriction(caps)
    forest_check(forest)
    n = 31
    needed = {(z, d, c) for d, stop in enumerate((11, 10, 9, 8, 6))
              for z in range(6, stop+1) for c in cases(z, d)}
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

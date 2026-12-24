"""Keep the ordinary members when pricing marked layers. See thirtytwo.md."""
from functools import cache
from itertools import product
from math import comb as C
from pathlib import Path

from laminar import L, choose, dot
from retained_five import verify as verify_restriction
from thirtythree import pure_limit, reserve
from thirtyfive import LIMITS, ODD, cases, majority, unit_cost
from thirtysix import S, labelled
from triangle_prices import charge, lower, plain8


# Minimum numbers of distinct pure exceptions and of split exceptions.
MINIMA = {4: (2, 2), 5: (3, 2), 6: (3, 3)}
OFFSET = (0, 2, 4, 5, 6, 0)


def forest_check(forest):
    """After the inactive classes, l more classes can disappear on stable sets."""
    for l, p, t, q in product(range(6), range(7), range(7), range(7)):
        if p+t+q <= l or t+q <= l-2:  # cases 0, 1
            continue
        if (l >= 4 and t <= 3 and q == 0) or (l >= 5 and q <= l-4):
            continue  # cases 2, 3
        # l >= 6 is covered by case 4. Otherwise we need at most six traces.
        assert any(forest(0, i, j, l+1-i-j) for i in range(q+1) for j in range(t+1)
                   if 0 <= l+1-i-j <= p), (l, p, t, q)


def traces(kind, t, k):
    key = kind, t, k
    inactive = ((kind == 'marked' and k > 0) or (kind == 'triangle' and k >= 2)
                or key == ('ordinary', 5, 5))
    pair = key in (('marked', 2, 0), ('ordinary', 5, 4), ('triangle', 3, 1))
    triple = key in (('marked', 3, 0), ('ordinary', 4, 4))
    quad = key == ('marked', 4, 0)
    return inactive, pair, triple, quad


@cache
def removal2(m, a2, r, cap):
    """Twice the minimum price after paying a2/2 per deleted point."""
    assert 16 <= cap <= m
    def keep(s):
        return plain8(s, 5, 4*r)//4
    return min(keep(cap), min((m-s)*a2+keep(s) for s in range(cap)))


def cost2(kind, t, k, a2, r, cap):
    """Pay for vertices, edges and uncovered members, in half units."""
    edge = 2*r
    if kind == 'marked':
        return 0 if k else min(edge, a2, 2*C(cap-t, 5-t))
    if kind == 'triangle':
        if not k:
            return min(2*a2, 3*edge)
        return min(edge, a2) if k == 1 else 0
    if not t:
        return min(5*a2, 2*C(cap-1, 4))
    if t == 5:
        return min(a2, (5-k)*edge)+2*int(not k)
    if k:
        return min(a2, (5-k)*edge)
    if t == 1:
        return 2*a2
    return a2+min(a2, edge, 2*C(cap-t, 5-t))


def ordinary_rest(m, caps, kind, t, k):
    if kind == 'triangle':
        return 0
    if kind == 'marked':
        return 0 if k else C(m-t, 5-t)
    return caps(m+k)[t]-L(m+k, t) if t < 5 else int(not k)


def allowed(kind, t, k, case, d):
    if kind == 'marked':
        if t == 1 and k == 0:  # single crossing edge, entered at its ordinary end
            return False
        if case == 2 and 0 < k < t and (t == 4 or not d):
            return False
        if t == 4 and case >= 4 and (k in (2, 3) or (case == 6 and k)):
            return False
    return not (case == 2 and kind == 'triangle' and k == 2)


def bills(n, caps, z, d, case, cl, row, extra, removals):
    m = n-z
    y = row[:6]
    edge, _, levy, hm, left, right = row[6:12]
    p, q = row[12:17], row[17:20]
    first, second, split, pay, single, triangle, close = row[20:27]
    pure_price, mate, t0, s0, inactive, short, quad = row[27:34]
    max_marked = max(y[1]+extra, *y[2:])
    limit = 3 if z == 5 and d <= 2 else 4 if z == 5 or case >= 3 else 5
    for item in labelled(n, z, caps(n), limit, case == 2):
        kind, t, k, f, rest, _, is_hm, pure, e, g, size = item
        if not allowed(kind, t, k, case, d):
            continue
        a, b, c, h = traces(kind, t, k)
        if h and cl == 2:
            continue
        ordinary = min(rest, ordinary_rest(m, caps, kind, t, k))
        value = dot(y, f)+ordinary*S+(rest-ordinary)*max_marked-hm*is_hm
        value -= inactive*(a or (cl <= 1 and (c or h)) or (cl == 0 and b))
        value -= short*c+quad*(a or h)+pure_price*pure
        value += (sum(w*cost2(kind, t, k, a2, r, cap) for a2, r, cap, w in removals)+1)//2
        value += e*(edge+left-right+levy*g)
        value += charge(kind, t, k, e, triangle, close)
        if case == 5 and (kind, t, k) == ('marked', 4, 1):
            value -= single
        if g > d:
            value -= (g-d)*p[size-1]
        if kind != 'ordinary' or not is_hm:
            yield value
            continue
        yield value+(mate+t0-first)*pure-sum(a*majority(z, k, j) for j, a in zip(ODD, q))
        if pure:
            yield value-mate-second-split+s0
            if case in (3, 5):
                yield value-mate-second-(5-d)*pay


def read_weights(row):
    k = row[34]
    price = 35+2*k
    j = row[price]
    end = price+1+4*j
    assert len(row) >= end and (len(row)-end) % 3 == 0
    weights = tuple(tuple(row[i:i+2]) for i in range(35, price, 2))
    costs = tuple(tuple(row[i:i+4]) for i in range(price+1, end, 4))
    mix = tuple(tuple(row[i:i+3]) for i in range(end, len(row), 3))
    return weights, costs, mix


def margin(n, caps, z, d, case, cl, lo, hi, row):
    m, b, units = n-z, n-9+z+d, z-d
    y = row[:6]
    edge, price, levy, hm, left, right = row[6:12]
    p, q = row[12:17], row[17:20]
    first, second, split, pay, single, triangle, close = row[20:27]
    pure, mate, t0, s0, inactive, short, quad = row[27:34]
    weights, removals, mix = read_weights(row)
    count, separate, together, one = LIMITS[case]
    assert m >= 12 and 0 <= d <= min(4, z) and cl in range(6)
    assert min(row) >= 0 and max(y) <= S and not y[0] and close <= triangle
    assert not any(row[20:25]) or count
    assert not pay or together
    assert not single or one
    assert not pure or case == 0
    assert not inactive or cl < 5
    assert not short or cl == 2
    assert not quad or cl == 3
    extra = sum(w for rate, w in weights)
    assert y[1]+extra <= S
    credit = [sum(w*reserve(m, r, rate, True) for rate, w in weights) for r in range(m)]
    high = units*sum(w*rate for rate, w in weights)
    demand = tuple(((1+i)*C(z, i)+d*choose(z-1, i-1))*C(m, 5-i)
                   for i in range(6))
    required = dot(y, demand)+left*lo-right*hi
    required += lower(m, S, edge-2*high, units*price+high, triangle, mix)+4*m*high
    required -= units*unit_cost(m, p, y[1], lo, levy, price, pay, together, credit)
    required -= hm*(n-12 if z == 5 else b-3)
    required -= 4*sum(a*C(z, j) for j, a in zip(ODD, q))
    required -= (first+second)*count+split*separate+single*one+pure*pure_limit(z, d)
    required += dot((t0, s0), MINIMA.get(case, (0, 0)))
    slack = b-(m-8)
    required -= inactive*(slack-OFFSET[cl])+3*short+quad*(slack-4)
    required += sum(w*removal2(m, a2, r, cap) for a2, r, cap, w in removals)//2
    return required-b*max(bills(n, caps, z, d, case, cl, row, extra, removals))


def verify(caps, forest):
    verify_restriction(caps)
    forest_check(forest)
    n = 32
    needed = {(z, d, c) for d, stop in enumerate((11, 10, 8, 7, 6))
              for z in range(5, stop+1) for c in cases(z, d)}
    start = {}
    margins = []
    for line in Path(__file__).with_suffix('.txt').read_text().splitlines():
        z, d, case, cl, lo, hi, *row = map(int, line.split())
        key = z, d, case, cl
        assert key[:3] in needed and start.get(key, 0) == lo <= hi
        start[key] = hi+1
        gap = margin(n, caps, *key, lo, hi, row)
        assert gap > 0, (key, lo, hi, gap)
        margins.append((gap, key, lo, hi))
    for key in needed:
        assert {cl for z, d, c, cl in start if (z, d, c) == key} in ({5}, set(range(5)))
    assert all(end > 5*(n-9+z+d) for (z, d, _, _), end in start.items())
    proved = {(n, z+d, z) for z, d, _ in needed}
    print(n, 'profiles', len(proved), 'rows', len(margins), 'minimum margin', *min(margins))
    return proved


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import caps, forest
    verify(caps, forest)

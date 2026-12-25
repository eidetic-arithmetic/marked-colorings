"""Class prices with a common deletion test. See twentynine.md."""
from collections import defaultdict
from itertools import product
from math import comb as C
from pathlib import Path

import cross_four
import cross_mixed
import deletion_prices
import overlap_prices
from laminar import L, choose, dot
from retained_five import verify as verify_restriction
from thirty import BOUNDS, CENTERS, exception_cases, terms
from thirtyfive import ODD, majority
from thirtyone import graph, triangle_charge
from thirtysix import S, labelled
from thirtythree import pure_limit
from thirtytwo import (MINIMA, OFFSET, allowed, cost2, forest_check, ordinary_rest,
                       removal2, traces)


OFFSETS = OFFSET+(6, 7, 8, 5, 5, 7)
JOINT = (3, 9, 10, 11)  # The quadruple price also counts inactive classes.


def eight_traces(forest):
    """Split the last trace case. Four triples and four quadruples fit as well."""
    assert forest(0, 3, 3, 1)
    assert forest(0, 1, 5, 0) and forest(0, 2, 5, 0)
    for l, p, t, q in product((6, 7), range(9), range(9), range(9)):
        if p+t+q <= l or t+q <= l-2 or q <= l-4:
            continue  # cases 0, 1 and 3
        if (l == 6 and t <= 2 and q <= 3) or (l == 7 and t <= 3):
            continue  # cases 6 and 7
        if l == 7 and q >= 4 and t >= 4:
            continue  # the extra eight-trace lemma
        assert any(forest(0, i, j, l+1-i-j) for i in range(q+1) for j in range(t+1)
                   if 0 <= l+1-i-j <= p), (l, p, t, q)


def discounts(n, z, d, case, b, row):
    """Three independent upper prices, on ordinary, selected and all centers."""
    h = z-5 if z in CENTERS and d <= 1 else z+d
    if case >= 3:
        h = 0
    caps = (0, 2 if case else z+d, z+d)
    return sum(deletion_prices.maximum(n, k, b, n-13+(h if i else 0),
                                       row[58+6*i:64+6*i])
               for i, k in enumerate(caps))


def deduction(kind, t, k, role, row):
    """The six roles are one, two, three losses and traces of size 4, 3, 2."""
    if role is None:
        return 0
    ordinary = ((kind == 'ordinary' and (t, k) != (1, 1))
                or (kind == 'triangle' and k < 3))
    return (row[58+role]*ordinary + row[64+role]*(ordinary or t >= 4)
            + row[70+role])


def possibilities(kind, t, k, case, d, present):
    """Pairs (role, guaranteed lower bound on original exception count)."""
    if kind == 'triangle':
        return [(5, 0)]
    if not t:
        return [(None, 0)]
    if t == 5:
        return [(0, 1)]
    if t == 4:
        return [(3, 3)] if present else [(1, 2), (3, 3)]
    if t == 1:
        return [(1, 2), (None, 3)]
    long_list = (7-t, 4)
    if not d and case in (4, 5, 6) and (kind, t, k) == ('marked', 3, 3):
        return [long_list]
    return [(1, 2), (2, 3), long_list]


def unforced(n, t, g):
    """Beyond the pairs, on any n retained points containing the center and leaves."""
    if t == 4:
        return n-5
    if t == 1:
        assert n-2 >= 12
        return cross_four.hits(n-2, 4)+3
    return cross_mixed.bound(n-1-t, 5-t, g)


def skipped(m, d, kind, g, groups, size, e, price, p, allowance):
    if not price:
        return 0
    if kind == 'ordinary':
        count = C(m-1, 3)-C(m-1-e, 3)
    else:
        count = e*C(m-2, 2)-2*(m-3)*(e == 3)
    j = g-groups
    assert 0 <= j <= d
    cost = (d-j)*count*price
    if j:
        cost += j*min(price*L(m+1, size), count*price+p[size-1]+allowance)
    return cost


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
        if z == 6 and d <= 1 and (kind, t, k) == ('marked', 4, 3):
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
        value -= skipped(m, d, kind, g, groups, size, e, row[44], p, allowance)
        if h:
            for role, level in possibilities(kind, t, k, case, d, False):
                cap = n-5 if level == 3 else rest
                yield (value+cap*maximum-inactive-quad*(cl in JOINT)-path
                       - deduction(kind, t, k, role, row))
            if cl == 2:
                continue
        value -= inactive*(a or (cl <= 1 and (c or h)) or (cl == 0 and b))
        value -= short*c+quad*(h or (cl in JOINT and a))+pure_price*pure+path*a
        value += (sum(w*cost2(kind, t, k, a2, r, cap) for a2, r, cap, w in removals)+1)//2
        for role, level in possibilities(kind, t, k, case, d, h):
            cap = rest
            ordinary = ordinary_rest(m, caps, kind, t, k)
            if level >= 3:
                cap = min(cap, unforced(n, t, level))
                if kind == 'ordinary':
                    ordinary = min(ordinary, unforced(m+k, t, level))
            total = value+min(cap, ordinary)*S+max(0, cap-ordinary)*maximum
            total -= deduction(kind, t, k, role, row)
            if case == 3 and not d and (kind, t, k) == ('marked', 3, 3) and level < 4:
                total -= 3*row[56]
            if kind != 'ordinary' or not is_hm:
                yield total
                continue
            yield total+(mate+t0-first)*pure-sum(v*majority(z, k, j) for j, v in zip(ODD, q))
            if pure:
                if case != 7:
                    yield total-mate-second-split+s0
                if case in (3, 5, 7, 8):
                    yield total-mate-second-(5-d)*pay


def margin(n, caps, z, d, case, cl, xmin, xmax, lo, hi, row):
    m, b, units = n-z, n-9+z+d, z-d
    y, q = row[:6], row[17:20]
    edge, price, _, hm, left, right = row[6:12]
    first, second, split, pay, single, triangle, unused = row[20:27]
    pure, _, t0, s0, inactive, short, quad = row[27:34]
    path, centers = row[34:36]
    alpha, beta = row[45:47]
    weights, removals, mix = terms(row[76:])
    count, separate, together, one = BOUNDS[case]
    assert m >= 19 and 0 <= d <= min(4, z) and cl in range(len(OFFSETS))
    assert min(row) >= 0 and max(y) <= S and not y[0] and not unused
    assert not row[44] or (d > 0 and row[44] <= y[1])
    assert max(row[36:39]) <= triangle
    assert not d or not any(row[39:44]+row[47:58])
    assert not any(row[47:50]) or (not d and case in (3, 7, 8))
    assert not centers or (z in CENTERS and d <= 1)
    assert not any(row[20:25]) or count
    assert not pay or together
    assert not single or one
    assert not pure or case == 0
    assert not inactive or cl != 5
    assert not short or cl in (2, 6, 7, 10)
    assert not quad or cl in JOINT or cl == 6
    high = units*sum(w*h for h, _, _, w in weights)
    color = sum(w*c for _, c, _, w in weights)
    available = sum(w*a for _, _, a, w in weights)
    maximum = max(y[1]+sum(w for _, _, _, w in weights), y[2]+row[42], *y[3:])
    assert maximum <= S
    demand = tuple(((1+i)*C(z, i)+d*choose(z-1, i-1))*C(m, 5-i)
                   for i in range(6))
    required = dot(y, demand)+left*lo-right*hi+alpha*xmin-beta*xmax
    required -= 3*d*C(m, 4)*row[44]
    required += graph(m, edge, units*price, high, triangle, mix, alpha, beta)
    required -= overlap_prices.unit_total(m, z, d, case, lo, row, weights, together)
    required += overlap_prices.paired(m, z, d, case, lo, hi, xmax, row)
    required -= hm*(b-3)+CENTERS.get(z, 0)*centers
    required -= 4*sum(a*C(z, j) for j, a in zip(ODD, q))
    required -= (first+second)*count+split*separate+single*one+pure*pure_limit(z, d)
    minimum = (1, 1) if case in (3, 8) and not d else MINIMA.get(case, (0, 0))
    required += dot((t0, s0), minimum)
    slack = b-(m-8)
    required -= inactive*(slack-OFFSETS[cl])+path*slack
    required -= short*{6: 2, 10: 4}.get(cl, 3)
    required -= quad*(3 if cl == 6 else slack-5 if cl == 9 else slack-4)
    required -= discounts(n, z, d, case, b, row)
    required += sum(w*removal2(m, a2, r, cap) for a2, r, cap, w in removals)//2
    return required-b*max(bills(n, caps, z, d, case, cl, row, maximum, removals, color, available))


def verify(caps, forest):
    verify_restriction(caps)
    cross_four.verify()
    cross_mixed.verify()
    forest_check(forest)
    eight_traces(forest)
    n = 29
    needed = {(z, d, c) for z in range(6, 11) for d in range(11-z)
              for c in exception_cases(z, d)}
    cover = defaultdict(lambda: defaultdict(list))
    margins = []
    for line in Path(__file__).with_suffix('.txt').read_text().splitlines():
        z, d, case, cl, xmin, xmax, lo, hi, *row = map(int, line.split())
        key = z, d, case, cl
        end = 5*(n-9+z+d)
        assert key[:3] in needed and 0 <= lo <= hi <= end and 0 <= xmin <= xmax <= 2*end
        for x in range(xmin, xmax+1):
            cover[key][x].append((lo, hi))
        gap = margin(n, caps, *key, xmin, xmax, lo, hi, row)
        assert gap > 0, (key, xmin, xmax, lo, hi, gap)
        margins.append((gap, key, xmin, xmax, lo, hi))
    for key in needed:
        cases = {k[3] for k in cover if k[:3] == key}
        if key == (6, 0, 6) and cases == {0, 1, 2, 3}:
            continue  # At least six inactive split colors, so l <= 5.
        assert cases in ({5}, set(range(5)), {0, 1, 2, 3, 6, 7, 8},
                         {0, 1, 2, 6, 7, 8, 9, 10, 11}), (key, cases)
    for (z, d, case, cl), intervals in cover.items():
        end = 5*(n-9+z+d)
        for x in range(2*end+1):
            start = 0
            for lo, hi in sorted(intervals[x]):
                assert lo == start, (z, d, case, cl, x, lo, start)
                start = hi+1
            assert start > end
    proved = {(n, z+d, z) for z, d, _ in needed}
    print(n, 'profiles', len(proved), 'rows', len(margins), 'minimum margin', *min(margins))
    return proved


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import caps, forest
    verify(caps, forest)

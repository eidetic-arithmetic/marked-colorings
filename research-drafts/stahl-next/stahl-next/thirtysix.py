"""Independent sets, ordinary degrees and saturated four-sets. See thirtysix.md."""
from functools import cache
from math import comb as C
from pathlib import Path

from forty import EMPTY, extend
from laminar import L, choose, dot, elementary, saturated, triangle, unit_profiles

S = 10**6
D = 4


@cache
def cliques(m):
    """Edge count, independent five-sets and total degree shortfall."""
    def visit(left, limit, a, short):
        if not left:
            yield C(m, 2)-a[2], a[5], short
        for j in range(1, min(left, limit)+1):
            yield from visit(left-j, j, extend(a, j), short+j*max(0, D+1-j))

    return tuple(visit(m, m, EMPTY, 0))


@cache
def incident(m, c):
    """Extra saturated sites per incident endpoint, or a repeated neighbor."""
    groups = [i for i, count in enumerate(c, 1) for _ in range(count)]
    r = sum(groups)
    if len(groups) < 2 or r > m-6:
        return 0, 0
    d = r-groups[-1]
    # Six times the count per edge with an endpoint in the union.
    bound = 6*(C(m-3, 2)-C(m-3-(d-1), 2))
    for h in range(1, 6):
        a = m-7+h
        bound = min(bound, 6*(C(a, 2)-C(a-d, 2))
                    -3*(h-1)*(a-h+1)-4*C(h-1, 2))
    bonus = max(0, (bound-6*elementary(groups)[2])//12)
    repeat = (d-groups[-2])*C(m-r, 2)
    return bonus, repeat


def rebate(m, p, y, lo, levy, price, reserve=()):
    assert all(v <= y*L(m+1, j) for j, v in enumerate(p, 1))
    best = 0
    for c, excess in unit_profiles(m):
        r = sum(i*a for i, a in enumerate(c, 1))
        limit = 4*c[0]+c[1]
        credit = reserve[r] if r < len(reserve) else 0
        w = saturated(m, c) if lo else 0
        bonus, repeat = incident(m, c)
        # The two breakpoints of the positive parts. D is even.
        for s in {0, limit, min(limit, lo), min(limit, D*r//2)}:
            ends = max(0, D*r-2*s)
            extra = min(y*repeat, min(price, y*bonus)*ends)
            waste = y*(excess+w*max(0, lo-s))+extra
            best = max(best, dot(p, c)-s*levy-waste-credit)
    return best


def forced(m, z, kind, t, k):
    """Counts on the six layers. k of t leaves (or triangle vertices) are marks."""
    u = t-k
    for i in range(6):
        if kind == 'triangle':
            yield sum(C(k, a)*C(u, b)*choose(z-k, i-a)*choose(m-u, 5-i-b)
                      for a in range(k+1) for b in range(u+1) if a+b >= 2)
        else:
            v = int(kind == 'marked')
            yield (choose(z-v, i-v)*choose(m-1+v, 4-i+v)
                   -choose(z-v-k, i-v)*choose(m-1+v-u, 4-i+v))


def labelled(n, z, T, max_marked, omit_pure=False):
    m = n-z
    for kind in ('ordinary', 'marked', 'triangle'):
        if kind == 'triangle':
            sizes = (3,)
        elif kind == 'marked':
            sizes = range(1, max_marked+1)
        else:
            sizes = range(6)
        for t in sizes:
            for k in range(1+min(t, z-int(kind == 'marked'))):
                u = t-k
                if kind == 'marked' and t == 5 and u:
                    continue
                pure = kind == 'ordinary' and k == t == 5
                if omit_pure and pure:
                    continue
                f = tuple(forced(m, z, kind, t, k))
                if kind == 'triangle':
                    assert sum(f) == triangle(n)
                    yield kind, t, k, f, 0, False, False, False, C(u, 2), k if u else 0, u
                else:
                    assert sum(f) == L(n, t)
                    marked = kind == 'marked'
                    yield (kind, t, k, f, T[t]-sum(f), marked and k > 0, t == 5, pure,
                           0 if marked else u, int(u > 0) if marked else k,
                           u if marked else 1)


def patterns(n, z, case, T):
    limit = 3 if z == 5 else 4 if case == 1 else 5
    for row in labelled(n, z, T, limit, case == 2):
        yield row[3:]


def margin(n, T, z, d, case, lo, hi, row):
    m, b = n-z, n-9+z+d
    units = z-d
    y = row[:6]
    edge, price, levy, hm, pure, lower, upper, *p = row[6:]
    assert len(p) == 5 and min(row) >= 0 and max(y) <= S
    assert not pure or (z, d) == (5, 0) or case == 2
    demand = tuple(((1+i)*C(z, i)+d*choose(z-1, i-1))*C(m, 5-i)
                   for i in range(6))
    required = dot(y, demand)+lower*lo-upper*hi
    required += min((S-y[0])*i+edge*e-units*price*h
                    for e, i, h in cliques(m))
    required -= units*rebate(m, p, y[1], lo, levy, price)
    required -= hm*(n-12 if z == 5 else b-3)
    if case != 2:
        required -= pure*6

    bills = []
    for f, rest, marked, is_hm, is_pure, e, groups, size in patterns(n, z, case, T):
        value = dot(y, f)+rest*(max(y[1:]) if marked else S)
        value += (edge+lower-upper+levy*groups)*e
        value -= hm*is_hm+pure*is_pure
        if groups > d:
            value -= (groups-d)*p[size-1]
        bills.append(value)
    return required-b*max(bills)


def verify(caps):
    n = 36
    T = caps(n)
    cases = {(z, d, case) for d, stop in enumerate((9, 8, 6))
             for z in range(5, stop+1)
             for case in ((1, 2) if (z, d) == (6, 0) else (0,))}
    start = {c: 0 for c in cases}
    margins = []
    for line in Path(__file__).with_suffix('.txt').read_text().splitlines():
        z, d, case, lo, hi, *row = map(int, line.split())
        assert start[z, d, case] == lo <= hi
        start[z, d, case] = hi+1
        gap = margin(n, T, z, d, case, lo, hi, row)
        assert gap > 0, (z, d, case, lo, hi, gap)
        margins.append(gap)
    assert all(end > 5*(n-9+z+d) for (z, d, _), end in start.items())
    proved = {(n, z+d, z) for z, d, _ in cases}
    print(n, 'profiles', len(proved), 'rows', len(margins), 'minimum margin', min(margins))
    return proved


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import caps
    verify(caps)

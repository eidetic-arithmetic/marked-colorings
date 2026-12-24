"""Prices for a mark of weight five. See laminar.md."""
from functools import cache
from math import comb as C
from pathlib import Path

from star_prices import floor
from cross_four import hits, verify as cross_four
from link import (choose, combine, links, prices, profiles, residual_tests,
                  shadows, triangle, types)

SCALE = 1000000


def at_five(n, q, tied, g, t, tri):
    # Do not require a tie for this relaxation.
    if t == 4:
        return q >= 10
    if n == 14:
        return True
    if n == 15 and q == 0:
        return False
    return t != 3 or q >= 2


def possible(caps):
    for n in range(14, 37):
        T = caps(n)
        rows = types(n, T)
        impossible = residual_tests(n, caps)
        for q in range(2 if n == 14 else 0, 12):
            cases = profiles(n, q, False, T, rows, impossible, 5, at_five)
            if next(cases, None) is not None:
                assert q <= 6
                for z in range((q+4)//5, q+1):
                    if n > 14 or z >= 2:
                        yield n, q, z
        for table in (links, prices, shadows, combine):
            table.cache_clear()


def L(n, t):
    return C(n-1, 4)-C(n-1-t, 4)


def demand(n, q, z):
    m = n-1-z
    return [(1+5*j)*C(z, i)*choose(m, 5-i-j)
            + (q*C(z-1, i-1)*choose(m, 5-i-j) if i else 0)
            for j in (1, 0) for i in range(z+1)]


def forced(n, z, kind, t, h, k):
    """In each layer, all sites containing a transversal pair."""
    m, u = n-1-z, t-h-k
    for j in (1, 0):
        for i in range(z+1):
            if kind == 'triangle':
                yield sum(C(k, a)*choose(z-k, i-a)*C(u, c)*choose(m-u, 5-j-i-c)
                          for a in range(k+1) for c in range(u+1) if h*j+a+c >= 2)
            elif kind == 'x' and not j:
                yield 0
            else:
                v, w = int(kind == 'marked'), int(kind == 'ordinary')
                all_center = choose(z-v, i-v)*choose(m-w, 5-i-j-w)
                avoid = 0 if h*j else choose(z-v-k, i-v)*choose(m-w-u, 5-i-j-w)
                yield all_center-avoid


def patterns(n, z, T):
    """kind, t, x-leaf, other marked leaves, ordinary leaves, forced, total."""
    for kind in ('x', 'marked', 'ordinary', 'triangle'):
        if not z and kind == 'marked':
            continue
        counts = [3] if kind == 'triangle' else range(4 if kind == 'x' else 6)
        for t in counts:
            for h in range(1+int(t > 0 and kind != 'x')):
                for k in range(1+min(z-int(kind == 'marked'), t-h)):
                    u = t-h-k
                    if kind == 'marked':
                        if t == 5 and u:
                            continue
                        if t == 4 and z-h-k < 2 and u:
                            continue
                        if t == 4 and z-h-k == 0:
                            continue
                    if t == 1 and h:  # already the one-leaf case centered at x
                        continue
                    f = tuple(forced(n, z, kind, t, h, k))
                    if kind == 'triangle':
                        total = triangle(n)
                        assert sum(f) == total
                    else:
                        total = T[t]
                        assert sum(f) == L(n, t)
                    yield kind, t, h, k, u, f, total


def crossings(kind, h, k, u):
    """xy pairs to ordinary and marked points, then groups at the other marks."""
    if kind == 'x':
        return u, k, []
    if kind == 'ordinary':
        return h, 0, [1]*k
    if kind == 'marked':
        return 0, h, [u] if u else []
    return h*u, h*k, [u]*k if u else []


def ordinary_pairs(kind, u):
    return C(u, 2) if kind == 'triangle' else u if kind == 'ordinary' else 0


def elementary(groups):
    s = [1, 0, 0, 0, 0]
    for a in groups:
        for j in range(4, 0, -1):
            s[j] += a*s[j-1]
    return s


@cache
def unit_profiles(m):
    """Groups of sizes one through five at a single unit mark."""
    assert m >= 16 and m*L(m+1, 5) >= 10*C(m, 4)

    def visit(groups, r):
        if r <= m:
            _, _, e2, e3, e4 = elementary(groups)
            loss = (m-r)*e3 + 2*e4 + sum(C(a, 2)*(e2-a*(r-a)) for a in groups)
        else:
            loss = max(0, sum(L(m+1, a) for a in groups)-2*C(m, 4))
        yield tuple(groups.count(j) for j in range(1, 6)), loss
        if r > m:
            return
        for j in range(groups[-1] if groups else 1, 6):
            yield from visit(groups+[j], r+j)

    return tuple(visit([], 0))


@cache
def heavy_profiles(m):
    """Two other unit marks. Maximize the rebate over a laminar forest."""
    best = {}
    for triple in (0, 1):
        for a in range((m-triple)//3+1):
            for b in range((m-triple-3*a)//2+1):
                for c in range(m-triple-3*a-2*b+1):
                    doubled = [3]*a + [2]*b + [1]*c
                    _, d, e2, e3, e4 = elementary(doubled)
                    for s in range(m-triple-d+1):
                        # Place singles in blocks with most doubles first.
                        s2 = min(s, b)
                        s1 = min(s-s2, 2*c)
                        s0 = s-s1-s2
                        cost = 2*e4 + 3*triple*e3
                        for j, v in enumerate((s0, s1, s2)):
                            other2 = e2-j*(d-j)
                            other3 = e3-j*other2
                            cost += v*(other3+2*triple*other2)
                        r = s+2*d+3*triple
                        best[r] = min(best.get(r, cost), cost)
    return tuple(sorted(best.items()))


def dot(a, b):
    assert len(a) == len(b)
    return sum(i*j for i, j in zip(a, b))


def alone(n, T, profile, row):
    # Prices on the link, ordinary sites, edges, x-pairs, cheap deletions, HM.
    X, O, P, A, B, H = row
    assert 0 <= O <= SCALE <= X
    m = n-1
    D = 6*C(m, 4)*X+C(m, 5)*O
    D += min(P*k+(SCALE-O)*i for k, i in profile(m))
    bills = []
    for kind, t, h, k, u, (d, g), total in patterns(n, 0, T):
        c, _, _ = crossings(kind, h, k, u)
        if kind == 'x' and t == 1:
            link = C(n-2, 3)+2
            cost = max((total-2)*X+2*SCALE-B,
                       link*X+(total-link)*SCALE,
                       (C(n-2, 3)+hits(n-2, 4))*X+3*SCALE)
        else:
            if kind == 'x' and t == 3:
                total = triangle(n)
            cost = X*(total-g)+O*g
            if c >= 2:
                cost -= B
        bills.append(cost+P*ordinary_pairs(kind, u)-A*c-H*(t == 5))
    return D-(n-4)*max(bills)-A*m-4*B-H*(n-13+(n > 28))


@cache
def saturated(m, counts):
    groups = [i for i, k in enumerate(counts, 1) for _ in range(k)]
    if sum(groups) > m-6 or not groups:
        return 0
    return min((m-4)*d-C(d+1, 2)+elementary([max(0, a-d) for a in groups])[2]
               for d in range(max(groups)+1))


def unit_bill(m, units, Y, lo, levy):
    assert all(p <= Y*L(m+1, j) for j, p in enumerate(units, 1))
    bill = 0
    for u, v in unit_profiles(m):
        rate = Y*saturated(m, u) if lo else 0
        cut = min(lo, 4*u[0]+u[1])
        net = dot(u, units)-v*Y-lo*rate+max(0, rate-levy)*cut
        bill = max(bill, net)
    return bill


def several(n, q, z, T, profile, row, interval=None):
    m = n-1-z
    layer = row[:2*z+2]
    P, A, B, H, *units = row[2*z+2:]
    D = dot(demand(n, q, z), layer)
    lo = levy = five = four = 0
    if interval is not None:
        lo, hi = interval
        *units, levy, five, four = units
        D += floor(m, lo, hi, SCALE-layer[z+1], P, five, four)
    else:
        D += min(P*k+(SCALE-layer[z+1])*i for k, i in profile(m))
    assert len(units) == 5 and max(layer) <= SCALE
    if any(units) or lo:
        assert q == z or (q, z) == (3, 2)
        D -= (2*z-q)*unit_bill(m, units, layer[z+2], lo, levy)
    if z == q == 2:
        D -= max(A*r-e*layer[0] for r, e in heavy_profiles(m))
    else:
        D -= A*(m+2*q if z == 1 else (q+1)*m)
    D -= B*z*(q+1)
    budget = n-12+(0 if z <= 4 else q)
    D -= H*(budget-1+(budget > 16))

    bills = []
    X = max(layer[:z+1])
    W = max(X, max(layer[z+2:]))
    for kind, t, h, k, u, f, total in patterns(n, z, T):
        a, b, groups = crossings(kind, h, k, u)
        edges = ordinary_pairs(kind, u)
        value = dot(f, layer)+P*edges-A*a-B*b-H*(t == 5)
        value -= five*(edges == 5)+four*(edges == 4)
        value += levy*edges*len(groups)
        if (q, z) == (3, 2) and not (kind == 'marked' and t == 4):
            groups = groups[1:]  # One potential double mark.
        value -= sum(units[i-1] for i in groups)
        extra = total-sum(f)
        if kind == 'x' and t == 3:
            if z-k >= 2:
                # Above triangle size, at most n-4 exceptions off x.
                e = n-4
                assert extra >= e
                if z == 2:
                    v = min(extra-e, C(m-5, 2))
                    bill = e*SCALE + v*X + (extra-e-v)*max(layer[1:z+1])
                else:
                    bill = e*SCALE + (extra-e)*X
                bills.append(value+bill)
            extra = triangle(n)-sum(f)
        wet = kind in ('x', 'marked') and h+k > 0
        bills.append(value+extra*(W if wet else SCALE))
    return D-(n-4+q)*max(bills)


def margin(n, q, z, T, profile, row):
    assert all(v >= 0 for v in row)
    if not q:
        return alone(n, T, profile, row)
    return several(n, q, z, T, profile, row)


def star_rows(caps, profile, left):
    progress = {}
    margins = []
    for line in Path(__file__).with_name('star-prices.txt').read_text().splitlines():
        n, q, z, lo, hi, *row = map(int, line.split())
        key = n, q, z
        assert key in left and n >= 23 and min(row) >= 0
        assert lo == progress.get(key, 0)
        progress[key] = hi+1
        gap = several(n, q, z, caps(n), profile, row, (lo, hi))
        assert gap > 0, (key, lo, hi, gap)
        margins.append(gap)
    for (n, q, z), end in progress.items():
        assert end > 5*(n-4+q)
    print('grouped stars', len(margins), 'minimum scaled margin', min(margins))
    return set(left)-progress.keys()


def verify(caps, profile, forest):
    cross_four()
    for k in range(6):
        # k pair prescriptions first. They form a matching.
        assert forest(2*(5-k), 0, 0, k) or k+2*(5-k) <= 8
    data = {}
    for line in Path(__file__).with_name('laminar.txt').read_text().splitlines():
        n, q, z, *row = map(int, line.split())
        key = n, q, z
        assert key not in data and n >= 23 and 0 <= q <= 6
        data[key] = margin(n, q, z, caps(n), profile, row)
        assert data[key] > 0, (key, data[key])
    covered = set()
    left = []
    for key in possible(caps):
        n, q, z = key
        if key in data:
            covered.add(key)
        else:
            left.append(key)
    assert covered == data.keys()
    assert max(n for n, q, z in left) == 24
    print('weight five prices', len(data), 'minimum scaled margin', min(data.values()))
    left = star_rows(caps, profile, left)
    assert max(n for n, q, z in left) == 22
    return left


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import caps, forest, profile
    verify(caps, profile, forest)

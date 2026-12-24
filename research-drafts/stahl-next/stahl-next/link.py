"""Original link and shrinking residual ground. See link.md."""
from functools import cache
from math import comb as C

from heavy import prefixes, graph
from large_thirteen import shadow


def triangle(n):
    return C(n-1, 4)-C(n-4, 4)+C(n-4, 2)


def choose(a, b):
    return C(a, b) if 0 <= b <= a else 0


def types(n, T):
    """(diversity, common trace size, tail triangle) -> upper bound on size."""
    m, A = n-4, C(n-1, 4)
    K = triangle(n)
    out = {}

    def add(g, t, tri, size):
        if size > K:
            assert 2 <= g <= m and size <= T[4]
            out[g, t, tri] = max(size, out.get((g, t, tri), 0))

    for t in range(1, 5):
        add(2, t, False, T[t])
    for g in range(3, m):
        add(g, 4, False, A-C(m-1, 4)+choose(m-1-g, 4-g)+g)
    if n in (14, 15):
        add(3, 2, False, A-(157 if n == 14 else 270))
    if n == 14:
        add(3, 3, False, A-163)
    # Two vertices meeting all tail edges. a,b count their neighbors outside
    # the pair, k counts shared neighbors, e records the edge between them.
    for a in range(1, m-1):
        for b in range(1, a+1):
            for k in range(max(0, a+b-m+2), b+1):
                for e in (0, 1):
                    g = a+b+e
                    if not 3 <= g <= m:
                        continue
                    v = a+b-k
                    P = (C(m-2, 2)+choose(m-2-a, 3-a)+choose(m-2-b, 3-b)
                         +(1-e)*choose(m-2-v, 4-v))
                    add(g, 3, bool(e*k), A-C(m, 4)+P+g)
    return out


def at_six(n, q, tied, g, t, tri):
    if t == 4:
        return tied
    if n == 14:
        return True
    if n in (15, 16) and 6 > n-11+q:
        return False
    if g == 2 and 2*(t-1) > q:
        return False
    if t == 3 and (q < 3 or (q == 3 and not tri)):
        return False
    return True


def frontier(items):
    """Keep coordinatewise maximal (exception count, size) allowances."""
    best, result = -1, []
    for g, size in sorted(items, reverse=True):
        if size > best:
            result.append((g, size))
            best = size
    return tuple(result)


@cache
def combine(P, R, p, r):
    if not p+r:
        return ((0, 0),)
    rest = combine(P, R, p-1, r) if p else combine(P, R, 0, r-1)
    return frontier((s+g, d+v) for s, d in rest for g, v in (P if p else R))


@cache
def shadows(g, k):
    """Kruskal--Katona shadow sizes from rank k to ranks 4,...,0."""
    return tuple(shadow(g, k, 4-i) for i in range(5))


def forbidden(n, m, g):
    return sum(C(n-1-m, i)*v for i, v in enumerate(shadows(g, m-5)))


@cache
def links(n, m):
    """Upper bounds on original link sizes by number of residual members."""
    A, K = C(n-1, 4), triangle(n)
    assert 10 <= m < n
    assert forbidden(n, m, 0) == 0
    result = []
    for g in range(min(C(m-1, 4), K)+1):
        result.append(min(K-g, A-forbidden(n, m, g)))
    assert all(a >= b >= 0 for a, b in zip(result, result[1:]))
    return result


@cache
def prices(n, m, bound):
    """Upper hull of (residual, link). Return all its supporting lines."""
    points = links(n, m)
    hull = []
    for g, d in enumerate(points[:bound+1]):
        while len(hull) >= 2:
            (a, b), (x, y) = hull[-2:]
            if (b-y)*(g-x) < (y-d)*(x-a):
                break
            hull.pop()
        hull.append((g, d))
    result = [(1, 1, triangle(n)), (0, 1, hull[-1][0])]
    for (x, y), (a, b) in zip(hull, hull[1:]):
        u, v = a-x, y-b
        assert v >= u > 0
        result.append((u, v, u*y+v*x))
    return result


def fits(n, m, j, L, G, bound):
    return all(u*L+v*G <= j*c for u, v, c in prices(n, m, bound))


def residual_tests(n, caps):
    @cache
    def impossible(m, j, L, E):
        if m < 10:
            return False
        G = C(m, 5)-E
        if not fits(n, m, j, L, G, C(m-1, 4)):
            return True
        if m < 12 or not j:
            return False
        T = caps(m)
        for bound, cost in [(T[5], 0), (T[4], 1), (triangle(m), m-4)]:
            if fits(n, m, j, L, G, bound):
                continue
            if bound+1 >= len(links(n, m)):
                return True
            if impossible(m-1, j-1, L-links(n, m)[bound+1], E+cost):
                return True
        return False
    return impossible


def profiles(n, q, tied, T, rows, impossible, h=6, allowed=at_six):
    """h at x. q is all weight outside x. See also laminar.md."""
    A, B, K = C(n-1, 4), C(n-2, 3), triangle(n)
    b = n-9+h+q
    total = C(n, 5)+(h+q)*A
    through = (h+1)*A+q*B
    few = q <= 4 or (tied and q-h+2 <= 5)
    budget = n-12+(0 if few else q)
    limit = min(b, budget-1+(budget > 16)) if q <= 10 else b
    R = frontier((g, v) for (g, t, tri), v in rows.items())
    P = frontier((g, v) for (g, t, tri), v in rows.items()
                 if allowed(n, q, tied, g, t, tri))
    X = max([K]+[v for g, v in P])
    for u in range(limit+1):
        for r in range(b-u+1):
            for p in range(b-u-r+1 if P else 1):
                j = b-u-r-p
                need = total-j*K-u*T[5]
                if p*X+r*T[4] < need:
                    continue
                E = u+max(g for g, v in combine(P, R, p, r) if v >= need)
                ep = max(g for g, v in combine(P, R, p, 0) if v >= need-r*T[4])
                if total-through > r*T[4]+u*T[5]+j*K+ep:
                    continue
                if (j <= 1 and E < 126) or (j == 2 and E < 70) or (j == 3 and E <= 22):
                    continue
                L = through-p*X-(u+r)*B
                left = n-1-u-r
                if j*K < L+C(max(0, left), 5)-E or impossible(left, j, L, E):
                    continue
                for k in range(min(u, n-11)+1):
                    m = n-1-k
                    S = C(m-1, 4)
                    single = S-C(m-6, 4)
                    double = S-2*C(m-6, 4)+C(m-7, 4)
                    mass = q if k == 0 or q <= 4 else 0
                    G = C(m, 5)+mass*S-(u-k)*single-r*double-E
                    if not fits(n, m, j, L, G, S):
                        break
                else:
                    yield (n, q, tied, j, p, r, u, E), L


def verify(caps):
    prefixes(14)
    graph(10)
    for m in range(12, 37):
        assert all(shadow(g, m-6, 4)-g >= C(m-4, 4)-C(m-4, 2)
                   for g in range(m-3, C(m-4, 2)))
    remaining = []
    for n in range(14, 37):
        T = caps(n)
        rows = types(n, T)
        impossible = residual_tests(n, caps)
        for q in range(2 if n == 14 else 0, 11):
            for tied in ([False, True] if q >= 6 else [False]):
                for record, L in profiles(n, q, tied, T, rows, impossible):
                    _, _, _, j, p, r, u, E = record
                    assert j == 3 and p == 6 and E+28 < 70
                    assert 3*(C(n-1, 4)-forbidden(n, 11, 29)) < L-E
                    remaining.append(record)
        links.cache_clear()
        prices.cache_clear()
        shadows.cache_clear()
        combine.cache_clear()
    assert remaining == [(17, 2, False, 3, 6, 5, 2, 34),
                         (18, 2, False, 3, 6, 6, 2, 26)]
    print('weight six last cases', remaining)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import caps, outside
    from heavy import verify as heavy
    heavy(caps, outside)
    verify(caps)

"""A triple mark forces units everywhere else. See triple-units.md."""
from collections import Counter
from functools import cache
from math import comb as C

from link import combine, triangle, types
from paid_centers import allowances, charges, long_gap, profiles
from thirteen import K, force_points, small
from triple_mass import local, twelve
from wide_fourteen import SLOPES


def assignments(W):
    if W == 7:
        yield 0, 0
    else:
        yield from ((0, f) for f in range(W-2))
    for k in range(1, W-6):
        for f in range(2 if W == 8 else W-2-k):
            yield k, f


def target(n, W, k, f):
    if W == 7:
        return n >= 18
    if W == 8:
        # Six-traces forces an alternative with k = 1.
        return n >= 20-f if k else n >= 17 and f >= 3
    return n >= 18 and k > 0 and k+f >= 5


def mix(s, q):
    return s+8*q < 42 or q <= 5 and s <= (41, 36, 30, 25, 18, 13)[q]


@cache
def possible(r, base, a, d, total, strict):
    if r <= 3:
        return local(r, d, a, base-2*(a+d), 0, total, strict)
    if r >= 5:
        return True
    for ell in range(min(a, total)+1):
        p = min(2*d, strict, total-ell)
        for h in range(p//2+1):
            s, q = base-2*ell+p-3*h, ell+h
            if s+7*q >= 85 or not mix(s, q) or s+3*q >= 27+(q>0):
                return True
    return False


@cache
def remove(W, k, f, i, t, U, V, m, simple):
    groups = []
    b = int(k > 0 and i > 0 and (k == 1 or i == U))
    if W == 8 and k and f:
        b = 0
    t1 = max(0, t-V+k+f) if simple else t
    if W == 9 and not k and f <= 4:
        return ((0, min(f, 2*t), 0),)
    for h in range(min(k, b+t1)+1):
        for y in range(min(t1-max(0, h-b), f)+1):
            lost = h+max(0, y-1)
            penalty = 0
            if lost and W == 9:
                penalty = (k-h)*(C(m-6+lost, 4)-C(m-6, 4)+1)
            groups.append((h, y, penalty))
    return tuple(groups)


@cache
def nonpair(m):
    return {12: 36, 13: 82, 14: 157, 15: 270}.get(m, C(m-1, 4)-triangle(m))


def splits(n, W, j, d, a, u, k, f, caps, charge, slack):
    U, V = u-k, a-f
    for m, need in ((11, 85), (10, 126)):
        if U+V >= n-m and u+(m-4)*(n-m-U+f) < need:
            return
    if U+V >= n-12 and twelve(u, n-12-U+f):
        return
    for c in range(j+1):
        r = j-c
        base = u+2*(a+d+c)
        total, strict = a+2*d, 2*d
        if c and n < 18:
            break
        if not possible(r, base, a, d, total, strict):
            continue

        def room(m, A, H):
            J = charge(m)[0]
            limit = slack(m, j, d, A, H) - r*(nonpair(m)-J)
            if c and m == n:
                limit -= c*(triangle(n)-caps(n)[1+(n>=22)])
            return limit

        simple = False
        if W == 8 and not k and f == 2 and V >= 2:
            for i in range(U+1):
                for t in range(2, min(V, n-11-i)+1):
                    m = n-i-t+1
                    if room(m, a-t-f, u-i)+i+(m-4)*(t+f) < C(m-1, 4):
                        simple = True
        for i in range(U+1):
            for t in range(min(V, n-12-i)+1):
                m = n-i-t
                best = -1
                for h, y, extra in remove(W, k, f, i, t, U, V, m, simple):
                    q = min(t+y, total)
                    s = i+h+2*(t+y-q)
                    if m == 12 and mix(s, q):
                        continue
                    best = max(best, room(m, a-t-y, u-i-h)+s+(m-4)*q-extra)
                if best < 0:
                    break
                if not t:
                    total = min(total, best//long_gap(m))
                strict = min(strict, best//long_gap(m))
            else:
                continue
            break
        else:
            if possible(r, base, a, d, total, strict):
                yield c, total, strict


def near_triangle(caps):
    """At least 926 members of a maximal nonstar on sixteen points."""
    assert caps(16)[0] < 926 == C(15, 4)-439
    allowed = [g for g in range(1, C(14, 4)+1)
               if K(g, 10, 4) <= min(439+g, C(14, 4)-g)]
    assert allowed == list(range(1, 22))+list(range(56, 67))+list(range(276, 287))
    nodes = sum(small(g, 439, 3, 0, 15) for g in range(4, 16))
    for g in allowed:
        if g >= 16:
            force_points(g, 439, 0, 3 if g <= 66 else 2, 15, SLOPES)
    assert C(13, 3)-C(9, 3) < 276
    return nodes


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    counts = Counter()
    rest = []
    for n in range(16, 32):
        T = caps(n)
        rows = types(n, T)
        initial = [allowances(rows, m) for m in range(9, 13)]
        charge, slack = charges(n, caps)
        for W in (7, 8, 9):
            options = [(k, f) for k, f in assignments(W) if not target(n, W, k, f)]
            if not options:
                continue
            for j, d, a, u in profiles(n, W, caps, initial, max(k for k, f in options)):
                for k, f in options:
                    if k > u or f > a or u-k >= n-12:
                        continue
                    counts[W] += 1
                    row = (n, W, j, d, a, u, k, f)
                    z = list(splits(*row, caps, charge, slack))
                    if z:
                        rest.append((row, z))
        combine.cache_clear()
    assert rest == [((16, 8, 5, 2, 8, 0, 0, 5), [(0, 0, 0)])]
    assert charges(16, caps)[1](16, 5, 2, 8, 0) == 10
    print('triple mark, other marks all units', sorted(counts.items()),
          'last row', rest[0][0], 'prefixes', near_triangle(caps))


if __name__ == '__main__':
    from five import caps
    verify(caps)

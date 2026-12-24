"""Deleting centers with the marks that paid for them. See paid-centers.md."""
from collections import Counter
from functools import cache
from math import comb as C

from link import combine, frontier, triangle, types
from projection import small_charge

# Bounds for the number of weight units paying for Hilton--Milner classes.
LIMIT = {8: 0, 9: 1, 10: 3, 11: 4, 12: 6}


def assignments(W):
    if W == 8:
        yield 0, 0
        return
    for k in range(LIMIT.get(W, W-4)+1):
        limit = W-4 if W <= 11 else W
        if W == 9 and k == 1:
            limit = 2
        for f in range(limit-k+1):
            yield k, f


def long_gap(m):
    """T_4 minus the allowance with three or more extensions."""
    return C(m-7, 2)+2-(m-5)


def projection_tests(m, caps):
    A = C(m-1, 4)
    T = caps(m)
    assert A-C(m-4, 4)+m-3 <= T[3]
    assert A-C(m-5, 4)-C(m-7, 3)+m-3 <= T[3]
    assert T[4]+1-C(m-7, 3) <= T[3]
    assert C(m-8, 2) >= m-6
    assert T[4]-long_gap(m) == A-C(m-5, 4)+m-5
    assert m-3 <= T[3] <= T[4] <= T[5] <= A
    assert long_gap(m) > 0


def allowances(rows, m):
    D = frontier((min(g, m-3), v) for (g, t, _), v in rows.items() if t < 4)
    F = frontier((min(g, m-4), v) for (g, t, _), v in rows.items() if t == 4)
    return D, F


def profiles(n, W, caps, local, max_assigned=None):
    """j small, d other large, a with four common points, u Hilton--Milner."""
    b = n-9+W
    total = C(n, 5)+W*C(n-1, 4)
    T = caps(n)
    if max_assigned is None:
        max_assigned = LIMIT.get(W, W-4)
    for u in range(n-12+max_assigned):
        for j in range(b-u+1):
            need = total-j*triangle(n)-u*T[5]
            if (b-u-j)*T[4] < need:
                break
            for a in range(b-u-j+1):
                d = b-u-j-a
                if d*T[3]+a*T[4] < need:
                    continue
                if j <= 3:
                    D, F = local[j]
                    loss = (126, 126, 85, 42)[j]
                    if not any(v >= need and g+u >= loss for g, v in combine(D, F, d, a)):
                        continue
                yield j, d, a, u


def charges(n, caps):
    @cache
    def charge(m):
        A = C(m-1, 4)
        small = A-triangle(n) if n == m else small_charge(n, m)
        return small, *(A-t for t in caps(m)[3:])

    def slack(m, j, d, a, u):
        J, D, F, H = charge(m)
        return (m-9)*C(m-1, 4)-C(m, 5)-j*J-d*D-a*F-u*H

    return charge, slack


def reject(n, W, j, d, a, u, k, f, charge, slack):
    U, V = u-k, a-f
    assert 0 <= U < n-12 and 0 <= V

    for m, threshold in ((11, 85), (10, 126)):
        if U+V >= n-m and u+(m-4)*(n-m-U+f) < threshold:
            return m

    # Limit paid companions of the unassigned Hilton--Milner classes.
    extra = k
    if W == 9 and (k, f) == (1, 1):
        extra = 0
    if W == 10 and k == 3:
        extra = 1

    long = a
    for i in range(U+1):
        m = n-i
        b = i+min(i, extra) if W in (9, 10) else i+k
        room = slack(m, j, d, a, u-b)+b
        if W == 10 and k == 3 and i:
            # No paid companion, or two surviving classes lose one leaf each.
            room -= min(charge(m)[3]+1, 2*(C(m-6, 3)+1))
        if room < 0:
            return 'HM'
        long = min(long, room//long_gap(m))

        for t in range(min(V, m-12)+1):
            w = m-t
            if W in (9, 10):
                double = W == 10 and k == 0 and f <= 4
                y = min(f, (1+double)*t)
                v = b+min(k-(b-i), max(0, t-y))
            else:
                y, v = f, i+k
            z = t+y
            grouped = min(z, long)
            single = v+2*(z-grouped)
            losses = single+(w-4)*grouped
            if w == 12 and losses < 42:
                return 12
            if w == 12 and (single, grouped) == (10, 4):
                return 'matching'
            if slack(w, j, d, a-z, u-v)+losses < 0:
                return 'four'
    raise AssertionError((n, W, j, d, a, u, k, f, long))


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    for m in range(12, 37):
        projection_tests(m, caps)
    counts = Counter()
    for n in range(16, 37):
        # At mass 16 even n-12 HM classes cannot supply the total size.
        T = caps(n)
        assert (n-12)*T[5]+19*T[4] < C(n, 5)+16*C(n-1, 4)
        rows = types(n, caps(n))
        local = [allowances(rows, m) for m in range(9, 13)]
        charge, slack = charges(n, caps)
        for W in range(8, 17):
            for j, d, a, u in profiles(n, W, caps, local):
                for k, f in assignments(W):
                    if k <= u and f <= a and u-k < n-12:
                        assert W <= 11
                        tag = reject(n, W, j, d, a, u, k, f, charge, slack)
                        counts[W, str(tag)] += 1
        combine.cache_clear()
    print('weight at least four, paid centers', sorted(counts.items()))


if __name__ == '__main__':
    from five import caps
    verify(caps)

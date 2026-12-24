"""A mark of weight three forces total weight at most nine. See triple-mass.md."""
from collections import Counter
from functools import cache
from itertools import product
from math import comb as C

from link import combine, triangle, types
from paid_centers import allowances, charges, long_gap, profiles


def tail_test(m, caps):
    A = C(m-1, 4)
    T = caps(m)
    gap = long_gap(m)
    assert gap == C(m-8, 2)-1
    assert m-3 <= triangle(m) <= T[3]-2*gap
    assert A-C(m-4, 4)+m-4 <= T[3]-2*gap
    assert A-C(m-5, 4)-C(m-7, 3)+m-4 <= T[3]-2*gap
    # Only the two-vertex-cover rows are needed here, even at 12 and 13.
    for (g, t, _), size in types(m, T).items():
        if g >= 3 and t == 3:
            assert size <= T[3]-min(g-2, 2)*gap


def companions(k, f, i, t, m):
    """Paid HM and four-point companions removed, extra charge on surviving HM."""
    if not k or k == 1 and f <= 5:
        yield k, f if t else 0, 0
        return
    groups = {1: [(1,)], 2: [(2,), (1, 1)], 3: [(3,), (1, 2)], 4: [(4,)]}
    for blocks in groups[k]:
        for removed in product(*(range(g+1) for g in blocks)):
            h = sum(removed)
            by_hm = min(i, sum(v > 0 for v in removed))
            for y in range(min(f, t-h+by_hm)+1):
                extra = 0
                for g, v in zip(blocks, removed):
                    lost = v+max(0, y-(2-k+g))
                    if lost:
                        extra += (g-v)*(C(m-6+lost, 4)-C(m-6, 4)+1)
                yield h, y, extra


def twelve(single, four):
    return single+8*four < 42 or (single <= 18 and four <= 4)


def local(j, d, a, u, c, total, strict):
    """Return True if the local losses could suffice after moving c small classes."""
    r = j-c
    if r > 3:
        return True
    for ell in range(min(a, total)+1):
        p = min(2*d, strict, total-ell)
        base = u+2*(d+a+c)
        if r == 3:
            if base+2*ell+p+p//2 >= 42:
                return True
        else:
            m = 9+r
            if base+(m-6)*ell+(m-5)*(p//2)+p%2 >= (126, 126, 85)[r]:
                return True
    return False


def mass_ten(n, j, d, a, u, k, f, charge, slack):
    U, V = u-k, a-f
    for c in range(j+1):
        total, strict = a+2*d, 2*d
        if not local(j, d, a, u, c, total, strict):
            continue
        for i in range(U+1):
            for t in range(min(V, n-12-i)+1):
                m = n-i-t
                nonpair = {12: 36, 13: 82, 14: 157, 15: 270}.get(m, C(m-1, 4)-triangle(m))
                surcharge = (j-c)*(nonpair-charge(m)[0])
                assert surcharge >= 0
                best = -1
                for h, y, extra in companion_table(k, f, i, t, m):
                    ell = min(total, t+y)
                    single = i+h+2*(t+y-ell)
                    if m == 12 and twelve(single, ell):
                        continue
                    room = slack(m, j, d, a-t-y, u-i-h)
                    best = max(best, room+single+(m-4)*ell-extra-surcharge)
                if best < 0:
                    break
                if t == 0:
                    total = min(total, best//long_gap(m))
                strict = min(strict, best//long_gap(m))
            else:
                continue
            break
        else:
            if local(j, d, a, u, c, total, strict):
                raise AssertionError((n, j, d, a, u, k, f, c, total, strict))


@cache
def companion_table(k, f, i, t, m):
    return tuple(companions(k, f, i, t, m))


def reject(n, W, j, d, a, u, k, f, charge, slack):
    U, V = u-k, a-f
    for m, threshold in ((11, 85), (10, 126)):
        if U+V >= n-m and u+(m-4)*(n-m-U+f) < threshold:
            return str(m)
    if U+V >= n-12 and twelve(u, n-12-U+f):
        return '12'
    if W == 11 and k == 6:
        assert U == n-13 and slack(13, j, d, a, k)+U < 0
        return 'six'
    assert W == 10
    mass_ten(n, j, d, a, u, k, f, charge, slack)
    return 'charges'


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    for m in range(12, 37):
        tail_test(m, caps)
    counts = Counter()
    for n in range(16, 37):
        T = caps(n)
        for W in (15, 16):
            assert (n-10)*T[5]+(W+1)*T[4] < C(n, 5)+W*C(n-1, 4)
        rows = types(n, T)
        initial = [allowances(rows, m) for m in range(9, 13)]
        charge, slack = charges(n, caps)
        for W in range(10, 17):
            limit = {10: 4, 11: 6, 12: 8}.get(W, W-3)
            for j, d, a, u in profiles(n, W, caps, initial, limit):
                for k in range(max(0, u-n+13), min(u, limit)+1):
                    assert W <= 12
                    available = W-3 if k >= W-10 else W
                    for f in range(min(a, available-k)+1):
                        tag = reject(n, W, j, d, a, u, k, f, charge, slack)
                        counts[W, tag] += 1
        combine.cache_clear()
    print('triple mark, mass at least ten', sorted(counts.items()))


if __name__ == '__main__':
    from five import caps
    verify(caps)

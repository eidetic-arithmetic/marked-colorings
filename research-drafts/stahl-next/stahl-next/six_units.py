"""A unit profile needs seven small classes at fifteen. See six-units.md."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement as multisets, product

from paid_fifteen import large_table
from paired_cycles import options
from six_double import distributions
from surplus_fifteen import margin, total
from triple_fifteen import build
from two_surpluses import HM, OTHER, STRICT, HIDE, add, groups
from unit_fifteen import center_limit


def profiles(j):
    for Y, count, slack in distributions(1):
        if count != j or not center_limit(Y):
            continue
        U, = (v for v in Y if v.extra())
        V = total([v for v in Y if not v.extra()])
        W = U.weight+V.weight
        assert 5 <= W <= 10 and V.weight-V.count() == j-5
        if W >= 9 and V.hm+(U.hm > 0 and U.weight) > max(6, 2*(W-6)):
            continue
        yield Y, U, V, W, slack


def room(j, L, G):
    """Off U and one other point. Return room at a deficit and at full marks."""
    b = 410*j-1287-495*(j-5)+L[3]+9*L[4]-add(*G)[2]
    return b+495, tuple(b+c[2]+c[3]+9*c[4] for c in G)


def charges(j):
    for Y, U, V, W, slack in profiles(j):
        assert not V.other or not V.strict
        off = margin(Y, j, (U,))+V.fee(14)-U.hm-11*(U.other+U.strict)
        for L in groups(U, slack):
            for A in multisets(STRICT if W == 5 else OTHER, V.other+V.strict):
                G = (HM,)*V.hm+A
                Q = add(*G)
                b = {15: 3003-275*j-L[0]-Q[0], 14: off-Q[1]+L[3]+10*L[4]}
                if min(b.values()) < 0:
                    continue
                if (W == 6 and (V.hm or U.weight*U.hm)
                        and sum(v[0] in (180, 200) for v in A) > 1):
                    continue
                d, R = room(j, L, G)
                assert max(R, default=0) < 610 and W <= 10
                yield W, U, V, G, L, b, d, R


@cache
def hits(a, q, pairs, at_surplus):
    if a+6*q <= 17:
        return True
    if pairs == 2:
        return a+4*(q-min(2, at_surplus)) <= 9
    row = HIDE[pairs, 2-pairs]
    return q < len(row) and a <= row[q]


def fits(k, G, L, R, budget, m):
    """Can k small classes avoid the deletion tests with no choice in D?"""
    hard, extra = (55, 30) if m == 15 else (36, 18)
    if budget >= k*hard:
        return True
    n = len(G)
    prices = [(g[3], g[4]) for g in G]+[(0, 0)]
    assert max(R, default=0) < 610 and L[3]+6*L[4] <= 14
    assert all(hits(L[3]+2*(2-p), L[4], p, L[4]) for p in range(3))

    def compatible(A, e, B, f):
        pairs = (e == 0)+(f == 0)
        # The last position is a free choice (ordinary point or U).
        if not set(A).isdisjoint(B):
            return False
        def reject(i, t):
            a, q = prices[i]
            c, r = prices[t]
            return hits(L[3]+a+c+e+f, L[4]+q+r, pairs, L[4])
        return not (all if pairs == 2 else any)(reject(i, t) for i, t in product(A, B))

    fixed = [i for i in range(n) if R[i] >= 365]+[n]
    triangle = [i for i in range(n) if R[i] >= 245]
    kinds = [((i,), 1, 0) for i in fixed]
    kinds += [(A+((n,) if r < 3 else ()), 0, 0)
              for r in range(4) for A in combinations(triangle, r)]
    kinds += [((i,), 2, extra) for i in fixed]

    def visit(start, left, count, used):
        if left >= count*hard:
            return True
        for i in range(start, len(kinds)):
            A, e, cost = kinds[i]
            if cost*count > left:
                break
            if all(compatible(A, e, B, f) for B, f in used):
                if visit(i+1, left-cost, count-1, used+[(A, e)]):
                    return True
        return False

    return visit(0, budget, k, [])


def schedule(h, q, t, p, forest):
    if t+p == 1:
        if p and 16*h+48*q < 264:
            return True
        if t and 40*h+128*q < 792:
            return True
    return forest(h, q, t, p)


def coarse(z):
    g, t = z
    if t == 4:
        return OTHER[0 if g == 2 else 1]
    return STRICT[min(3, g-2)]


def assignments(table, forest, stats):
    strict = [v for v in table if v[2] < 4]
    for Y, U, V, W, slack in profiles(6):
        # Only at five marks will the location of the large lists matter.
        if W == 5:
            x = U
            y = V
        else:
            x = total(Y)
            y = total([])
        assert not y.other and not y.hm and not (x.other and x.strict)
        for r, A in build(strict if x.strict else table, x.strict+x.other,
                          215 if x.strict else 180, slack):
            for budget, B in build(strict, y.strict, 215, r):
                splits = options(tuple(sorted(A+B)))

                def can(pair, out):
                    return any(schedule(h+x.hm+out, q, t+1-pair, p+pair, forest)
                               for h, q, t, p in splits)

                stats['schedules'] += 1
                assert can(0, 1)
                pair = can(1, 0)
                triple = budget < 30 or can(0, 2)
                if pair and triple:
                    continue
                assert W == 5 and not U.hm and not V.hm and pair != triple
                L, G = add(*map(coarse, A)), tuple(map(coarse, B))
                d, R = room(6, L, G)
                if not pair:
                    stats['pair'] += 1
                    assert budget == 33
                    k = d//245
                    used = 0
                else:
                    stats['triple'] += 1
                    k = min(d//365, budget//30)
                    used = 30
                for i in range(1, k+1):
                    assert not fits(6-i, G, L, R, budget-used*i, 15)
                    stats['partial'] += 1


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    stats = Counter()
    assignments(large_table(caps), forest, stats)
    for W, U, V, G, L, b, d, R in charges(6):
        stats['budgets'] += 1
        if not fits(6, G, L, R, b[15], 15):
            continue
        stats['restricted'] += 1
        a, q = add(L, *G)[3:]
        assert 16*a+48*q < 264 and 40*(a+2)+128*q < 792
        if not fits(6, G, L, R, b[14], 14):
            continue
        assert W == 5 and U.weight and G == (STRICT[0],)*3
        assert L == add(STRICT[0], STRICT[0]) and b == {15: 278, 14: 230}
        stats['last'] += 1
    assert stats['budgets'] == 5914 and stats['last'] == 1
    print('fifteen, one surplus and six small unit classes', sorted(stats.items()))


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

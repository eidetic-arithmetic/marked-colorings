"""A double and one unpaid unit at fifteen. See six-double.md."""
from collections import Counter
from functools import cache
from itertools import combinations, product

from low_fifteen import remaining
from paid_fifteen import large_table
from paired_cycles import options
from surplus_fifteen import Point, margin, total
from triple_fifteen import build
from two_surpluses import HIDE, groups, portions


EMPTY = Point(0, 0, 0, 0)


def distributions(h):
    """One surplus, no second double. Strengthen the prices at support five."""
    for Y, j, s, slack in remaining(h, Counter()):
        if s != 1 or j < 6 or Y[1].weight > 1:
            continue
        if sum(x.weight > 0 for x in Y) == 5:
            Y = tuple(Point(v.weight, v.hm, 0, v.strict+v.other)
                      if v.weight else v for v in Y)
            slack = 3003-275*j-total(Y).fee()
        if slack >= 0:
            yield Y, j, slack


def cases(Y, j, slack):
    """Groups U, V at the surplus point and off it. L, Q are their allowances."""
    U, = (v for v in Y if v.extra())
    rest = tuple(v for v in Y if not v.extra())
    V = total(rest)
    assert U.extra() == 1 and V.weight-V.count() == j-5
    assert sum(not v.weight for v in rest) >= 2
    raw = margin(Y, j, (U,))+V.fee(14)-U.hm-11*(U.other+U.strict)
    for L in groups(U, slack):
        for Q in groups(V, slack+U.fee()-L[0]):
            b = {15: 3003-275*j-L[0]-Q[0], 14: raw-Q[1]+L[3]+10*L[4]}
            if min(b.values()) >= 0:
                yield rest, V, L, Q, b


def cycle15(Y, slack, table, forest):
    x = total(Y)
    strict = [v for v in table if v[2] < 4]
    count = 0
    for rest, A in build(table, x.other, 180, slack):
        for budget, B in build(strict, x.strict, 215, rest):
            splits = options(tuple(sorted(A+B)))
            for pair in (0, 1):
                triples = 1-pair
                extra = triples*(1+(budget >= 30))

                def works(h, q, t, p):
                    h, t, p = h+x.hm+extra, t+triples, p+pair
                    if p+t == 1:
                        if p and 16*h+48*q < 264:
                            return True
                        if t and 40*h+128*q < 792:
                            return True
                    return forest(h, q, t, p)

                assert any(works(*choice) for choice in splits)
                count += 1
    return count


def room(j, y, V, L, Q):
    """Capacity available for reductions off the surplus and y."""
    d = j-5+y.count()-y.weight
    base = 410*j-1287-495*d+L[3]+9*L[4]-Q[2]
    return base+max(g[2]+g[3]+9*g[4] for g in portions(y, V, Q))


def fit(j, rest, V, L, Q, budget, m, skip=0):
    """Can j-skip classes with full choices escape every two-class test?"""
    hard, extra = (55, 30) if m == 15 else (36, 18)
    full = tuple(v for v in rest if v.weight and v.count() == v.weight)
    space = [room(j, v, V, L, Q) for v in full]
    if min(space, default=0) < 0:
        return False
    n = len(full)
    centers = full+(EMPTY,)

    @cache
    def reject(x, pairs, sites):
        for g in portions(x, V, Q):
            a, q = L[3]+g[3]+sites, L[4]+g[4]
            if a+6*q <= 17:
                continue
            if pairs == 2:
                if a+4*(q-min(2, L[4])) <= 9:
                    continue
            else:
                row = HIDE[pairs, 2-pairs]
                if q < len(row) and a <= row[q]:
                    continue
            return False
        return True

    @cache
    def incompatible(a, b):
        A, e = a
        B, h = b
        pairs = int(e == 0)+int(h == 0)

        def test(i, k):
            x = centers[i] if i == k else total((centers[i], centers[k]))
            return reject(x, pairs, e+h)

        # At two triangles choose centers to fit the lists at U.
        # For zero or one triangle we may use any choice we like.
        check = all if pairs == 2 else any
        return check(test(i, k) for i, k in product(A, B))

    kinds = [(((i,), 1), 0) for i in range(n+1)]
    kinds += [((A+(n,)*(3-r), 0), 0) for r in range(4)
              for A in combinations(range(n), r)]
    kinds += [(((i,), 2), extra) for i in range(n+1)]
    used = []

    def visit(start, left, need):
        if hard*need <= left:
            return True
        for k in range(start, len(kinds)):
            obj, cost = kinds[k]
            if cost*need > left:
                break
            A, e = obj
            fee = 365 if e else 245
            if any(space[i] < fee for i in A if i < n):
                continue
            if any(incompatible(obj, other) for other in used):
                continue
            for i in A:
                if i < n:
                    space[i] -= fee
            used.append(obj)
            if visit(k, left-cost, need-1):
                return True
            used.pop()
            for i in A:
                if i < n:
                    space[i] += fee
        return False

    return visit(0, budget, j-skip)


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    table = large_table(caps)
    stats = Counter()
    for Y, j, slack in distributions(2):
        if j != 6:
            continue
        stats['rows'] += 1
        stats['cycles'] += cycle15(Y, slack, table, forest)
        for rest, V, L, Q, b in cases(Y, j, slack):
            if not fit(j, rest, V, L, Q, b[15], 15):
                stats['fifteen'] += 1
                continue
            a, q = L[3]+Q[3], L[4]+Q[4]
            assert 16*a+48*q < 264 and 40*(a+2)+128*q < 792
            assert not fit(j, rest, V, L, Q, b[14], 14)
            stats['fourteen'] += 1
    assert (stats['rows'], stats['fifteen'], stats['fourteen']) == (80, 1725, 25)
    print('fifteen, one double and six small classes', sorted(stats.items()))


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

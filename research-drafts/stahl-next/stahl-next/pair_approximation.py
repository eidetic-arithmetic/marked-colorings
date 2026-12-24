"""Transversals of the exceptional sets. See pair-approximation.md."""
from functools import cache
from itertools import combinations
from math import comb as C


@cache
def covers(m, k, p, delta):
    """k-covers of a graph with at least p edges and maximum degree at most delta."""
    if k < 0:
        return 0
    if p <= 0:
        return C(m, k)
    if k*delta < p:
        return 0
    return max(covers(m-1, k-1, p-d, d) + covers(m-1-d, k-d, p-d*d, d)
               for d in range((p-1)//k + 1, min(p, delta)+1))


@cache
def hit(m, k, p, rank=4, first=None):
    """k-covers of a nontrivial family of rank at most rank with at most p pair covers."""
    sizes = [m-2-i-j for i in range(first or rank) for j in range(rank)]
    bonuses = sorted((C(s-rank, k-2) for s in sizes), reverse=True)
    return sum(C(s, k-2) for s in sizes) - sum(bonuses[p:])


def one_pair(n):
    m = n-2

    def side(p, q):
        return min(covers(m, 4, p, 4), hit(m, 4, q))

    return max(side(p, q)+side(q, p) for p in range(9) for q in range(9))


def four_cover(n):
    m = n-4
    deg = C(m-1, 2)-C(m-5, 2)
    both = max(a*deg + (3-a)**2*(m-2) for a in range(3))
    paired = max(hit(m, 3, 16)+1, 2*both)
    return 4*hit(m, 4, 0) + 3*paired + 4*m + 1


def three_cover(n, triples, pair_cost=None):
    """Three nontrivial patterns. Enumerate supports of two-point traces."""
    ground = frozenset(''.join(triples))
    m = len(ground)
    h = n-m
    pairs = [frozenset(q) for q in combinations(sorted(ground), 2)
             if all(set(q).intersection(t) for t in triples)]
    M = C(h, 3)-C(h-3, 3)
    L = C(h, 3)-C(h-2, 3)
    T = C(h, 2)
    R = T-C(h-3, 2)

    # Two cross-intersecting triple families, each of size at least two.
    small = 3*(h-2)
    two = max(a*C(h-1, 2)+(3-a)**2*(h-2) for a in range(2))
    assert max(small + L+h-2, 2*two) <= M+1
    best = 0
    for mask in range(1 << len(pairs)):
        support = tuple(q for i, q in enumerate(pairs) if mask >> i & 1)

        def opposite(a):
            return any(a.isdisjoint(q) for q in support)

        @cache
        def price(rest):
            if not rest:
                return 0
            p, tail = rest[0], rest[1:]
            bound = (M if opposite(p) else L) + price(tail)
            for q in tail:
                if p.isdisjoint(q):
                    bound = min(bound, M+1+price(tuple(x for x in tail if x != q)))
            return bound

        def bill(chosen):
            def bought(a):
                return any(p <= a for p in chosen)

            def cost(a):
                if bought(a) or any(a.isdisjoint(t) for t in triples):
                    return 0
                return R if opposite(a) else T

            total = len(chosen)*(pair_cost or 0) + price(tuple(p for p in support if p not in chosen))
            for k in range(3, 6):
                for subset in combinations(sorted(ground), k):
                    a = frozenset(subset)
                    if k > 3:
                        if not bought(a):
                            total += C(h, 5-k)
                    elif m == 6:
                        if '1' in a:
                            total += min(T, cost(a)+cost(ground-a))
                    else:
                        total += cost(a)
            return total

        best = max(best, min(bill(q) for count in range(1 if pair_cost is None else 3)
                            for q in combinations(support, count)))
    return best


def star(n):
    m = n-3
    singleton = [hit(m, 4, 0), hit(m-1, 3, 16), C(m-2, 2)-C(m-6, 2), m-3, 1]
    double = [C(m, 3)-C(m-c, 3)+(4-c)**2*(m-5) for c in range(5)]
    best = 0
    for d in range(1, 6):
        for e in range(1, d+1):
            for p in range(17-d-e):  # p + d + e - 1 <= 15
                D = min(4, d)
                limit = covers(m, 4, p, D)
                total = C(m, 2) + hit(m, 4, p) + min(double[0], covers(m, 3, p, D))
                for c in (d-1, e-1):
                    total += min(limit, singleton[c]) + double[c]
                best = max(best, total)
    return best


def verify():
    assert covers(37, 4, 9, 4) == covers(38, 5, 16, 5) == 68
    assert one_pair(39) == 7258
    assert four_cover(39) == 8963
    assert three_cover(39, ('123', '124', '134', '234')) == 7173
    assert three_cover(39, ('123', '145', '235')) == 8485
    assert three_cover(39, ('123', '145', '246')) == 8664
    assert star(39) == 9232


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify()

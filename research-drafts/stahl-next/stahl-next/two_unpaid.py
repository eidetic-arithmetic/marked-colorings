"""At fifteen, two unpaid units cannot suffice. See two-unpaid.md."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb
from typing import NamedTuple

from paired_cycles import options
from six_units import charges, coarse, hits
from two_surpluses import HM, OTHER, add


def retention():
    """Worst frequencies for two triple prescriptions on fourteen."""
    for overlap, expected in ((0, (Fraction(272, 567), Fraction(416, 567))),
                              (1, (Fraction(11, 21), Fraction(7, 9)))):
        A, B = set(range(3)), set(range(3-overlap, 6-overlap))
        edges = [(set(x), set(y)) for x, y in product(combinations(A, 2), combinations(B, 2))
                 if set(x).isdisjoint(y) and A & B <= set(x+y)]
        assert len(edges) == (4 if overlap else 9)

        def chance(k, site):
            value = 0
            for x, y in edges:
                if x <= site or y <= site:
                    continue
                h = k-len((x | y) & site)
                value += Fraction(2**h*comb(5, h), comb(10, h))
            return value/len(edges)

        for k, bound in zip((5, 4), expected):
            assert bound == max(chance(k, set(s)) for r in range(k+1)
                                for s in combinations(A | B, r))


def refinements(G, L, number, slack, table):
    """Return possible original lists with the extra charge deducted."""
    single = [(HM, (1, 0), 0)]
    for cost, g, t in table:
        row = coarse((g, t))
        assert cost >= row[0]
        single.append((row, (g, t), cost-row[0]))
    parts = [[(z, c) for row, z, c in single if row == v] for v in G]
    assert all(parts)
    first = [tuple((z, c) for _, z, c in group)
             for group in product(single, repeat=number)
             if add(*(row for row, _, _ in group)) == L]
    assert first
    seen = {}
    for part in first:
        for tail in product(*parts):
            left = slack-sum(c for _, c in part+tail)
            if left >= 0:
                key = tuple(sorted(z for z, _ in part+tail))
                seen[key] = max(left, seen.get(key, -1))
    return seen.items()


@cache
def cycle(lists, triangles, outliers, forest):
    """Assignment of one class per deficit. The two opposite pairs are disjoint."""
    for a, q, t, p in options(lists):
        a += outliers
        if forest(a, q, t+2-triangles, p+triangles):
            return True
        if t+p == 0:
            if not triangles and 33*a+98*q < 504:
                return True
            if triangles and 6*a+16*q < 72:
                return True
    return False


class Offer(NamedTuple):
    points: tuple
    extra: int  # zero signifies a triangle

    def fee(self):
        return 365 if self.extra else 245


def offers(n, d, space):
    """0..n-1 paid marks, n..n+d-1 unpaid, -1 free, possibly repeated."""
    vertices = range(n+d)
    for extra in (1, 0, 2):
        if extra:
            for i in range(-1, n+d):
                if i == -1 or space[i] >= 365:
                    yield Offer((i,), extra)
        else:
            for r in range(4):
                for A in combinations(vertices, r):
                    if all(space[i] >= 245 for i in A):
                        yield Offer((-1,)*(3-r)+A, 0)


def deleted(P, Q, G, L):
    n = len(G)
    F, H = (set(i for i in v.points if i < n) for v in (P, Q))
    if not F or not H:
        return False
    pairs = (P.extra == 0)+(Q.extra == 0)

    def test(i, k):
        a, q = L[3]+P.extra+Q.extra, L[4]
        for x in {i, k}:
            if x >= 0:
                a += G[x][3]
                q += G[x][4]
        if pairs == 2:
            return a+6*q <= 17
        return hits(a, q, pairs, L[4])

    if pairs == 2:
        if (F & H)-{-1}:
            return True
        common = {i for i in set(P.points) & set(Q.points) if i >= n}
        if len(common) == 2:
            return True
        if common:
            return False
    return any(test(i, k) for i, k in product(F, H))


def fit(G, L, d, R, slack, m, allowed):
    hard, extra = (55, 30) if m == 15 else (36, 18)
    n = len(G)
    space = R+(d, d)
    pool = tuple(offers(n, 2, space))

    @cache
    def reject(P, Q):
        if deleted(P, Q, G, L):
            return True
        if (n in P.points and n+1 in Q.points) or (n in Q.points and n+1 in P.points):
            t = (P.extra == 0)+(Q.extra == 0)
            return (t, P.extra+Q.extra) not in allowed
        return False

    def visit(choices, count, budget, rooms):
        if budget >= count*hard:
            return True
        for i, P in enumerate(choices):
            cost = extra if P.extra == 2 else 0
            if cost*count > budget:
                break
            new = list(rooms)
            for v in P.points:
                if v >= 0:
                    new[v] -= P.fee()
            if min(new) < 0:
                continue
            keep = tuple(Q for Q in choices[i:] if not reject(P, Q))
            if visit(keep, count-1, budget-cost, tuple(new)):
                return True
        return False

    answer = visit(pool, 7, slack, space)
    reject.cache_clear()
    return answer


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    from paid_fifteen import large_table
    table = large_table(caps)
    retention()
    all_types = [(p, e) for p in range(3) for e in range(2-p, 2*(2-p)+1)]
    stats = Counter()
    for W, U, V, G, L, b, d, R in charges(7):
        stats['budgets'] += 1
        order = sorted((15, 14), key=lambda m: b[m]*(36 if m == 15 else 55))
        if any(not fit(G, L, d, R, b[m], m, all_types) for m in order):
            continue
        stats['to refine'] += 1
        for lists, r in refinements(G, L, U.count(), b[15], table):
            allowed = [(p, e) for p, e in all_types if not cycle(lists, p, e, forest)]
            if not fit(G, L, d, R, r, 15, allowed):
                stats['fifteen'] += 1
                continue
            assert not fit(G, L, d, R, b[14], 14, allowed)
            stats['fourteen'] += 1
    assert stats['budgets'] == 1365 and stats['to refine'] == 128
    print('fifteen, two unpaid units', sorted(stats.items()))


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

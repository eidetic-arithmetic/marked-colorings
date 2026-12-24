"""No surplus on fifteen with seven or eight small classes. See seven-units.md."""
from collections import Counter
from itertools import combinations, combinations_with_replacement as multisets, product

from filled_double import cheapest
from low_fifteen import remaining
from paid_fifteen import large_table
from paired_cycles import options
from surplus_fifteen import Point, total
from triple_fifteen import build
from two_surpluses import HIDE, groups
from unit_fifteen import center_limit


def rows():
    for Y, j, s, _ in remaining(1, Counter()):
        if s or j < 7 or not center_limit(Y):
            continue
        assert all(v.weight == 1 for v in Y if v.count())
        x = total(Y)
        # The other unit centers are interchangeable.
        free = 0 if x.weight == 5 else 1 if x.weight == 6 and x.hm else x.other
        out = []
        for v in Y:
            if v.other and not free:
                v = Point(1, 0, 0, 1)
            elif v.other:
                free -= 1
            out.append(v)
        slack = 3003-275*j-total(out).fee()
        if slack >= 0:
            yield tuple(out), j, slack


def cycles(Y, j, slack, table, forest, stats):
    x = total(Y)
    strict = [v for v in table if v[2] < 4]
    for rest, A in build(table, x.other, 180, slack):
        for cash, B in build(strict, x.strict, 215, rest):
            splits = options(tuple(sorted(A+B)))
            for p in range(j-5):
                t = j-6-p
                for e in range(min(t, cash//30)+1):
                    if any(forest(h+x.hm+t+e, q, r+t, l+p) for h, q, r, l in splits):
                        stats['cycles'] += 1
                        continue
                    assert x.weight == 5 and not x.hm and j == 8 and e == 2
                    assert cash <= 98 and sum(g for g, _ in A+B) <= 7
                    stats['two expensive triples'] += 1


def budgets(Y, j, slack):
    full = [v for v in Y if v.count()]
    for G in product(*(groups(v, slack) for v in full)):
        if any(u == v and g > h for u, v, g, h in zip(full, full[1:], G, G[1:])):
            continue
        left = 3003-275*j-sum(g[0] for g in G)
        if left < 0:
            continue
        B = 552*j-2002-715*(j-6)-sum(g[1] for g in G)
        room = [B+g[1]+g[3]+10*g[4] for g in G]
        if B >= 0 and min(room, default=0) >= 0:
            yield G, room, left, B


def affordable(trio, G):
    # Position n stands for an ordinary point. In the second coordinate,
    # 0 is a triangle, 1 and 2 are outlier allowances, 3 is the cheapest
    # fixed type (triple with no outlier or at most three sites).
    v = [G[i] for i, e in trio if i < len(G)]
    a = sum(g[3] for g in v)+sum(1 if e == 3 else e for i, e in trio)
    q = sum(g[4] for g in v)
    if a+5*q <= 12:
        return True
    tri = [i for i, e in trio if not e]
    if len(tri) == 2 and tri[0] == tri[1] and tri[0] < len(G):
        g = G[tri[0]]
        if a+5*q-g[3]-5*g[4] <= 12:
            return True
    if not tri and any(e == 3 for i, e in trio):
        row = HIDE[0, 2]
        return a-1+5*q <= 12 and q < len(row) and a+2 <= row[q]
    return False


def prices(G, space, k, cash, stats):
    n = len(G)
    W = [g[3]+5*g[4] for g in G]
    assert 3 <= k and n <= 8 and max(W) <= 6
    assert all(g[3]+7*g[4] <= 8 for g in G)
    entries = [w for w, b in zip(W, space) for _ in range(b//332)]
    if cheapest(k, entries+[0]*k)+3+min(3, cash//30) <= 12:
        stats['direct'] += 1
        return
    stats['refine'] += 1
    for t in range(3):  # three triangles are handled in the proof
        for M in multisets(range(n+1), t):
            triangles = tuple((i, 0) for i in M)
            left = [b-332*M.count(i) for i, b in enumerate(space)]
            if min(left) < 0:
                continue
            for P in multisets(range(n+1), k-t):
                if any(left[i] < 497*P.count(i) for i in set(P) if i < n):
                    continue
                for u in range(min(k-t, cash//30)+1):
                    for high in combinations(range(k-t), u):
                        base = triangles+tuple((i, 1+int(l in high)) for l, i in enumerate(P))
                        if any(affordable(S, G) for S in combinations(base, 3)):
                            stats['sums'] += 1
                            continue
                        # Force the extra seven units for each noncheap T1.
                        other = [l for l in range(k-t) if l not in high]
                        for mid in combinations(other, min(len(other), (cash-30*u)//7)):
                            classes = triangles+tuple((i, 2 if l in high else 1 if l in mid else 3)
                                                      for l, i in enumerate(P))
                            assert any(affordable(S, G) for S in combinations(classes, 3))
                            stats['short lists'] += 1


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    stats = Counter()
    table = large_table(caps)
    for Y, j, slack in rows():
        if j >= 9:
            continue
        stats['rows'] += 1
        cycles(Y, j, slack, table, forest, stats)
        for G, space, left, B in budgets(Y, j, slack):
            for outside in range(left//55+1):
                claimed = 0 if j == 7 else (B+715)//332
                k = j-outside-claimed
                if k < 3:
                    assert k == 2 and j == 8 and claimed == 4 and outside == 2
                    assert B+715 == 1330 and max(space) <= 740
                    assert len(G) == 3 and all(g[3:] == (2, 0) for g in G)
                    stats['four triangles'] += 1
                    k = 3  # otherwise use the four-triangle argument
                prices(G, space, k, left-55*outside, stats)
    print('fifteen, seven or eight small with no surplus', sorted(stats.items()))


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

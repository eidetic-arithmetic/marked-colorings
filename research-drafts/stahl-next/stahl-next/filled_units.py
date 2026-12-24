"""Without a surplus at fifteen, the unit rows are impossible. See filled-units.md."""
from collections import Counter
from itertools import combinations, combinations_with_replacement as multisets

from low_fifteen import remaining
from paid_fifteen import large_table
from paired_cycles import options
from surplus_fifteen import total
from triple_fifteen import build
from two_surpluses import HM, OTHER, STRICT, add


def profiles():
    for Y, j, s, slack in remaining(1, Counter()):
        if s or j < 7:
            continue
        x = total(Y)
        W = x.weight
        assert 5 <= W <= 9 and x.count() == W+6-j
        assert all(v.weight >= v.count() for v in Y)
        if x.hm > {5: 0, 6: 1, 7: 3, 8: 4, 9: 6}[W]:
            continue
        if W == 5:
            slack -= 35*x.other
        if slack >= 0:
            yield W, j, x.hm, slack


def fixed_path(a, q, t, edges):
    """The initial pairs have already been placed in a linear forest."""
    slots = 0
    for i, k in enumerate([3]*t+[4]*q+[5]*a, edges):
        slots -= max(0, i-2*k+3)
        if slots < 0:
            return False
        slots += i < 2*k-4
    return True


def schedules(W, j, hm, slack, table, forest, counts):
    # With three or more triangles require their pairs to form a linear forest.
    if W == 5:
        table = [v for v in table if v[2] < 4]
    for r, A in build(table, W+6-j-hm, 215 if W == 5 else 180, slack):
        splits = options(tuple(sorted(A)))
        for pairs in range(j-5):
            triples = j-6-pairs
            extra = min(triples, r//30)
            if j == 8 and r < 120 and pairs == 0:
                extra = min(extra, 1)
            if j >= 9 and pairs == 0:
                # Two distinct available nontriangles per point, use the cheaper.
                extra = min(extra, r//60)
            h = hm+triples+extra
            if pairs >= 3:
                assert any(not p and fixed_path(a+h, q, t+triples, pairs)
                           for a, q, t, p in splits)
            else:
                assert any(forest(a+h, q, t+triples, p+pairs) for a, q, t, p in splits)
            counts[j, 'schedules'] += 1


def pricing(P, B, k, r, j, counts):
    """k guaranteed medium classes with full choices, r remaining slack."""
    assert k >= 3 and P[-1] == 0 and max(P) <= 6 and len(B) <= 7
    for t in range(3):
        for tri in multisets(range(len(P)), t):
            if any(332*tri.count(i) > b for i, b in enumerate(B)):
                continue
            if t == 2 and tri[0] == tri[1] and len(B) <= 5 and P[tri[0]]:
                # Two triangles share a full mark.
                counts[j, 'shared'] += 1
                continue
            top = sorted((p for i, (p, b) in enumerate(zip(P, B))
                          if b >= 497 and i not in tri), reverse=True)
            prices = [P[i] for i in tri]+(top+[0]*k)[:k-t]

            def bill(I):
                u = sum(i >= t for i in I)
                return sum(prices[i] for i in I)+u+min(u, r//30)

            if min(map(bill, combinations(range(k), 3))) <= 12:
                counts[j, 'prices'] += 1
                continue
            assert t == 0
            case = j, tuple(P[:-1]), k, r
            assert case in {(8, (2, 2, 6), 3, 8), (7, (5,)*5, 6, 23),
                            (8, (5,)*4, 5, 3)}, case
            counts[j, 'short lists'] += 1


def totals(W, j, hm, counts):
    n = W+6-j-hm
    for others in multisets(STRICT if W == 5 else OTHER, n):
        if W == 6 and hm and sum(g[0] in (180, 200) for g in others) >= 2:
            continue
        G = (HM,)*hm+others
        charges = add(*G)
        slack = 3003-275*j-charges[0]
        if slack < 0:
            continue
        P = [g[3]+5*g[4] for g in G]+[0]
        b = 552*j-2002-715*(j-6)-charges[1]
        B = [b+g[1]+g[3]+10*g[4] for g in G]
        assert max(B+[b]) < 829
        if j == 8 and b+715 >= 4*332:
            assert b == 615 and W == 5 and P == [2, 2, 2, 0]
        if j >= 9:
            assert b+715 <= 1290 and b < 664 and slack < 110
            assert W == 5 or (W == 6 and max(B) < 664)
            if j == 10:
                assert W == 5 and max(B) < 664 and slack < 55 and charges[3] <= 3
                assert charges[4] == 0
        for hard in range(slack//55+1):
            if j == 7:
                k = j-hard
            elif j == 8:
                k = j-hard-3
            elif j == 9:
                k = 4-hard
            else:
                assert j == 10
                k = 3
            counts[j, 'budgets'] += 1
            pricing(P, B, k, slack-55*hard, j, counts)


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    table = large_table(caps)
    counts = Counter()
    for W, j, hm, slack in profiles():
        counts[j, 'rows'] += 1
        schedules(W, j, hm, slack, table, forest, counts)
        totals(W, j, hm, counts)
    for j in range(7, 11):
        print('fifteen, all units and no surplus, small count', j,
              sorted((label, v) for (m, label), v in counts.items() if m == j))


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

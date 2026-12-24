"""A double mark needs a surplus center at fifteen. See filled-double.md."""
from collections import Counter
from itertools import combinations_with_replacement as multisets, product

from low_fifteen import remaining
from paid_fifteen import large_table
from paired_cycles import options
from surplus_fifteen import total
from triple_fifteen import build
from two_surpluses import groups


def assignment(Y, j, slack, table, forest):
    """All but one type of full assignment lead to a cycle."""
    x = total(Y)
    hm = [(x.hm, 0)]
    if sum(v.weight > 0 for v in Y) == 6 and x.hm >= 4:
        hm.append((x.hm-4, 1))
    strict = [v for v in table if v[2] < 4]
    count = 0
    for rest, A in build(table, x.other, 180, slack):
        for budget, B in build(strict, x.strict, 215, rest):
            splits = options(tuple(sorted(A+B)))
            for pairs in range(min(j-6, 2)+1):
                triples = j-6-pairs
                extra = triples+min(triples, budget//30)
                assert any(forest(a+h+extra, q, t+triples, p+r+pairs)
                           for (a, r), (h, q, t, p) in product(hm, splits))
                count += 1
    return count


def capacity(Y, j, v):
    """Loss in small-class capacity available off v at minimal charges."""
    return (552*j-2002-715*(j-6+v.count()-v.weight)
            -total(Y).fee(14)+v.fee(14)+v.hm+11*(v.count()-v.hm))


def unavailable(Y, j):
    """Upper bound on medium classes with any choice at a deficit point."""
    D = [v for v in Y if v.count() < v.weight]
    if j == 7:
        return 0
    if j == 8:
        if len(D) == 1:
            return 1
        assert len(D) == 2
        return max([1]+[capacity(Y, j, v)//332 for v in D])
    assert j == 9 and [v.weight-v.count() for v in D] == [2, 1]
    assert [capacity(Y, j, v)//332 for v in D] == [5, 3]
    assert all(capacity(Y, j, v) < 2*332 for v in Y if v not in D)
    assert any(not v.weight for v in Y)
    return 6


def cheapest(k, prices):
    # Take the three smallest from the k largest.
    assert k >= 3 and len(prices) >= k
    return sum(sorted(prices, reverse=True)[k-3:k])


def full_centers(Y, j, slack, stats):
    full = [v for v in Y if v.weight and v.count() == v.weight]
    claimed = unavailable(Y, j)
    for G in product(*(groups(v, slack) for v in full)):
        rest = slack-sum(g[0]-v.fee() for v, g in zip(full, G))
        if rest < 0:
            continue
        # Refine the one-point bounds using the allowances at all full marks.
        delta = sum(g[1]-v.fee(14) for v, g in zip(full, G))
        B = [capacity(Y, j, v)-delta+g[1]-v.fee(14)
             +g[3]+10*g[4]-v.hm-11*(v.count()-v.hm) for v, g in zip(full, G)]
        if min(B, default=0) < 0:
            continue
        W = [g[3]+5*g[4] for g in G]+[0]  # last position is ordinary
        for outside in range(rest//55+1):
            k = j-outside-claimed
            e = min(3, (rest-55*outside)//30)
            prices = [w for w, b in zip(W, B) for _ in range(b//332)]
            if cheapest(k, prices+[0]*k)+3+e <= 12:
                stats[j, 'direct'] += 1
                continue
            assert j == 7 and len(full) == 4 and max(W) <= 5
            stats[j, 'refine'] += 1
            # Three triangles are handled directly in the proof.
            for t in range(3):
                for choices in multisets(range(len(W)), t):
                    space = [b-332*choices.count(i) for i, b in enumerate(B)]
                    if min(space) < 0:
                        continue
                    prices = [W[i] for i in choices]
                    prices += [w+1 for w, b in zip(W, space) for _ in range(b//497)]
                    assert cheapest(k, prices+[1]*k)+e <= 12
                    stats[j, 'few triangles'] += 1


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    table = large_table(caps)
    stats = Counter()
    for Y, j, s, slack in remaining(2, Counter()):
        if Y[1].weight == 2 or s or j == 6:
            continue
        assert 7 <= j <= 9 and all(not v.count() for v in Y if not v.weight)
        assert sum(v.weight == 0 for v in Y) >= 3
        stats[j, 'rows'] += 1
        stats[j, 'cycles'] += assignment(Y, j, slack, table, forest)
        full_centers(Y, j, slack, stats)
    assert [stats[j, 'rows'] for j in (7, 8, 9)] == [14, 10, 1]
    print('fifteen, no surplus with one double', sorted(stats.items()))


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

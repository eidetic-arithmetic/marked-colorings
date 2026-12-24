"""Thirteen-point restrictions and the final cycles with weight three."""
from itertools import combinations, combinations_with_replacement
from math import comb as C

from large_thirteen import classify
from link import types
from triple_fourteen import verify as triples


def restriction():
    triples12 = list(map(frozenset, combinations(range(12), 3)))
    shadows = {}
    best = 165

    def inspect(family, charge):
        nonlocal best
        lost = 0
        for e in family:
            if e not in shadows:
                shadows[e] = sum(1 << i for i, t in enumerate(triples12)
                                 if not e & t)
            lost |= shadows[e]
        # 220 triples, with every surviving triple forced in the old link.
        d = lost.bit_count()
        lower = max(charge, 165-d)
        best = min(best, lower)
        assert lower >= 86
        if lower < 90:
            assert len(family) <= 3

    costs = classify(inspect)
    assert best == 86
    assert min(costs.values()) == 34
    assert min(c for (g, t), c in costs.items() if g >= 2) == 53
    assert min(c for (g, t), c in costs.items() if t <= 3) == 63
    assert min(C(8, 4)+C(6, 3)-9, 2*C(8, 4)-C(7, 4)-9) >= 63


def extra_center(q, j, p, r, u):
    """Budget for the j small classes if an outside point has a surplus."""
    assert r+u in (q, q+1) and p <= 3
    best = -1
    for c in (1, 2):
        if q == 4 and u and c == 2:
            continue  # an ordinary HM center already has a surplus
        for h in range(c+1):
            if h > u or c-h > r:
                continue
            E = h+10*(c-h)
            budget = 693+E-63*p-34*(u-h)-53*(r-c+h)
            best = max(best, budget)
    return best


def allowances(items):
    # Lower charge, upper number of exceptions, size of a common trace.
    rows = set(items)
    return sorted((l, g, t) for l, g, t in rows
                  if not any(a <= l and b >= g and c <= t and
                             (a, b, c) != (l, g, t) for a, b, c in rows))


def count_cycles(rows, j, p, r, u, forest):
    high = allowances((715-s, g, t) for (g, t, _), s in rows.items() if t < 4)
    other = allowances((715-s, g, t) for (g, t, _), s in rows.items())
    assert (j, p) in ((4, 4), (5, 3))
    count = 0
    for a in combinations_with_replacement(high, p):
        for b in combinations_with_replacement(other, r):
            if sum(l for l, g, t in a+b)+69*u+165*j > 1573:
                continue
            # At j=4 all the HM exceptions contain the deleted triple mark.
            options = {(u if j == 5 else 0, 0, 0, 0)}
            for l, g, t in a+b:
                split = {(h+g, f, s, z) for h, f, s, z in options}
                if t >= 2:
                    split |= {(h, f+(t == 4), s+(t == 3), z+(t == 2))
                              for h, f, s, z in options}
                options = split
            assert any(forest(*args) for args in options)
            count += 1
    return count


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    restriction()
    cases = triples(caps)
    rows = types(14, caps(14))
    budgets = {}
    cycles = {}
    for (_, _, q), (j, p, r, u, E) in cases:
        assert r+u in (q, q+1)
        if p <= 3:  # try a surplus off x
            B = extra_center(q, j, p, r, u)
            if r+u == q:
                assert j == 5 and B < 5*86
            else:
                cheap = min(j, (330*j-742)//(330-121))
                need = 86*cheap+112*(j-cheap)
                assert need > B
                budgets[j] = max(budgets.get(j, -1), B)
        if r+u == q:  # no surplus off x
            if q == 4 and u:
                continue  # no HM center can be marked
            cycles[q, j, r, u] = count_cycles(rows, j, p, r, u, forest)
    assert budgets == {4: 388, 5: 451, 6: 505, 7: 559}
    print('retained budgets', sorted(budgets.items()))
    print('triple-mark cycles', sorted(cycles.items()))


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

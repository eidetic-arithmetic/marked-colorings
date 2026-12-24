"""Diversity costs and hiding grouped exceptions at thirteen. See large-thirteen.md."""
from itertools import combinations
from math import comb as C


def shadow(g, k, d):
    """Kruskal-Katona d-shadow of g k-sets."""
    size = 0
    while g:
        t = k
        while C(t+1, k) <= g:
            t += 1
        if d >= 0:
            size += C(t, d)
        g -= C(t, k)
        k -= 1
        d -= 1
    return size


def classify(inspect=None):
    """Record minimum charges by diversity and intersection of the exceptions."""
    sets = [frozenset(s) for s in combinations(range(12), 5)]
    traces = [frozenset(s) for s in combinations(range(12), 4)]
    forbidden = {s: sum(1 << i for i, a in enumerate(traces) if a.isdisjoint(s))
                 for s in sets}
    costs = {}
    nodes = 0

    def visit(family, lost):
        nonlocal nodes
        nodes += 1
        g = len(family)
        charge = lost.bit_count()-g
        if charge < 90:
            t = len(frozenset.intersection(*family))
            costs[g, t] = min(costs.get((g, t), 90), charge)
            if inspect is not None:
                inspect(family, charge)
        if g == 9:
            return
        cells = [sum(1 << i for i, s in enumerate(family) if v in s) for v in range(12)]
        seen = set()
        for e in sets:
            new = lost | forbidden[e]
            if new.bit_count() > 98 or e in family or any(e.isdisjoint(s) for s in family):
                continue
            # A permutation within each membership cell fixes the entire prefix.
            key = tuple(sorted(cells[v] for v in e))
            if key not in seen:
                seen.add(key)
                visit(family + [e], new)

    visit([sets[0]], forbidden[sets[0]])
    print(13, 'exception prefixes', nodes)
    return costs


# Lower bound for the charge, singles, quadruples, triples, total losses allowed.
ITEMS = [(34, 1, 0, 0, 1), (53, 2, 0, 0, 2), (62, 0, 1, 0, 8),
         (72, 0, 0, 1, 3), (81, 0, 0, 1, 9), (82, 3, 0, 0, 3)]


def budgets(price, first=0, h=0, q=0, t=0, r=0):
    yield h, q, t, r
    for i in range(first, len(ITEMS)):
        cost, a, b, c, d = ITEMS[i]
        if cost <= price:
            yield from budgets(price-cost, i, h+a, q+b, t+c, r+d)


def verify(forest):
    assert min(shadow(g, 7, 4)-g for g in range(10, 36)) >= 90
    assert min(shadow(g, 5, 4)-g for g in range(8, 21)) >= 14
    assert all(shadow(g, 5, 4) >= 2*g for g in range(1, 8))
    costs = classify()
    for (g, s), cost in costs.items():
        assert 4*cost >= 31*g
        assert any(cost >= c and g <= r and ((q and s >= 4) or (t and s >= 3) or h >= g)
                   for c, h, q, t, r in ITEMS)
        assert g == 1 or cost >= 53
    for h, q, t, r in budgets(265):
        if r <= 16:
            continue
        sizes = [3]*t + [4]*q + [5]*max(0, h-3)
        assert len(sizes) <= 3 or (len(sizes) == 4 and t <= 1)
    for h, q, t, r in budgets(333):
        assert r <= 14 or forest(h, q, t, 0)
    for h, q, t, r in budgets(423):
        # Expected stable count times 990 for the grouped prescriptions.
        assert (r <= 22 or 45*h+210*q+504*t < 990 or forest(h, q, t, 0)
                or (h, q, t) == (10, 1, 1))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import forest
    verify(forest)

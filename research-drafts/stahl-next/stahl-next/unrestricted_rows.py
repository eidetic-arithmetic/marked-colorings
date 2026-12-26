"""All seven-point rows in Unrestricted-Rows.md. Uses exact integers."""
from itertools import combinations, permutations, product

from interlace_winding import coefficient


def graphs(n):
    """One representative for each isomorphism type, sorted by degree."""
    if n == 1:
        yield frozenset()
        return
    seen = set()
    for small in graphs(n - 1):
        for mask in range(1 << (n - 1)):
            edges = small | {(i, n - 1) for i in range(n - 1) if mask & (1 << i)}
            degrees = [sum(i in e for e in edges) for i in range(n)]
            if degrees[-1] < max(degrees):
                continue
            order = sorted(range(n), key=degrees.__getitem__)
            index = {x: i for i, x in enumerate(order)}
            edges = frozenset(tuple(sorted((index[x], index[y]))) for x, y in edges)
            if edges in seen:
                continue
            degrees.sort()
            blocks = [[i for i in range(n) if degrees[i] == d]
                      for d in sorted(set(degrees))]
            for parts in product(*(permutations(block) for block in blocks)):
                p = sum(parts, ())
                seen.add(frozenset(tuple(sorted((p[x], p[y]))) for x, y in edges))
            yield edges


def price(edges):
    """Return three times the local path price, or a reason to skip."""
    odd = []
    potential = 0
    for triple in combinations(range(7), 3):
        t = sum(e in edges for e in combinations(triple, 2))
        if t % 2:
            odd.append(set(triple))
        potential += t * (2 - t)
    if not odd:
        return 'zero row'

    costs = {}
    for mask in range(128):
        k = {x for x in range(7) if mask & (1 << x)}
        if any(triple <= k for triple in odd):
            continue
        cost = covered = 0
        for i, edge in enumerate(edges):
            b = len(set(edge) - k)
            a = 7 - len(k) - b
            if b == 0:
                covered |= 1 << i
            cost += min((6 // t) * a - 3 * (2 - t) for t in range(1, b + 2))
        costs[covered] = min(costs.get(covered, 10000), cost)

    # A superset of covered edges at weakly lower cost dominates.
    costs = {s: c for s, c in costs.items()
             if not any(t != s and (s | t) == t and d <= c
                        for t, d in costs.items())}
    dp = {0: 0}
    for _ in range(5):
        new = {}
        for old, c in dp.items():
            for addition, d in costs.items():
                union = old | addition
                new[union] = min(new.get(union, 10000), c + d)
        dp = new
    target = (1 << len(edges)) - 1
    if target not in dp:
        return 'no cover'
    return 3 * potential + dp[target]


def main():
    counts = {'zero row': 0, 'no cover': 0, 'checked': 0}
    high = {}
    for edges in graphs(7):
        p = price(edges)
        if isinstance(p, str):
            counts[p] += 1
            continue
        counts['checked'] += 1
        _, z = coefficient(edges)
        difference = 6 * z - 5 * p
        assert difference <= 1890, (edges, z, p)
        high[len(edges)] = max(high.get(len(edges), -100000), difference)
    print(counts)
    print(sorted(high.items()))
    assert sum(counts.values()) == 1044
    assert max(high.values()) == 1890


if __name__ == '__main__':
    main()

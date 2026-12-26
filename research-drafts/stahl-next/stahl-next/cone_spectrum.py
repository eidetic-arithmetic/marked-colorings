"""Local winding and path inequality in Cone-Spectrum.md."""
from itertools import combinations, product

from interlace_winding import coefficient


POINTS = set(range(7))


def path_price(edges):
    odd = [set(t) for t in combinations(range(7), 3)
           if sum(e in edges for e in combinations(t, 2)) % 2]
    cost = {}
    bonus = {e: 7 for e in edges}
    for mask in range(128):
        k = {x for x in POINTS if mask & (1 << x)}
        if any(t <= k for t in odd):
            continue
        covered = frozenset(e for e in edges if set(e) <= k)
        for e in covered:
            bonus[e] = min(bonus[e], 6 - len(k))
        counts = [len(POINTS - k - set(e)) for e in edges]
        price = sum(a - (a == 0) for a in counts)
        cost[covered] = min(cost.get(covered, 100), price)
    dp = {frozenset(): 0}
    for _ in range(5):
        new = {}
        for old, value in dp.items():
            for subset, price in cost.items():
                union = old | subset
                new[union] = min(new.get(union, 1000), value + price)
        dp = new
    degrees = [sum(i in e for e in edges) for i in range(7)]
    return (sum(7 - degrees[i] - degrees[j] for i, j in edges)
            + sum(bonus.values()) + dp[edges])


def main():
    for left in (1, 2, 3):
        pairs = list(product(range(left), range(left, 6)))
        best = 0
        for mask in range(1, 1 << len(pairs)):
            edges = frozenset(pair for i, pair in enumerate(pairs)
                              if mask & (1 << i))
            _, score = coefficient(edges)
            price = path_price(edges)
            best = max(best, 2 * score - 5 * price)
            assert 2 * score <= 632 + 5 * price
        print(left, len(pairs), (1 << len(pairs)) - 1, best)


if __name__ == '__main__':
    main()

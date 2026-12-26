"""Bounds allowing incomplete replacement in One-Defect.md."""
from itertools import combinations

from unrestricted_rows import coefficient, graphs, price


def losses(edges, free=False):
    """Yield (uncovered edge count, six times excess over 311)."""
    odd = []
    potential = 0
    for triple in combinations(range(7), 3):
        t = sum(e in edges for e in combinations(triple, 2))
        if t % 2:
            odd.append(set(triple))
        potential += t * (2 - t)
    if not odd:
        return
    indexed = sorted(edges)
    costs = {}
    for mask in range(128):
        k = {x for x in range(7) if mask & (1 << x)}
        if any(triple <= k for triple in odd):
            continue
        cost = covered = 0
        for i, edge in enumerate(indexed):
            b = len(set(edge) - k)
            a = 7 - len(k) - b
            if b == 0:
                covered |= 1 << i
            cost += min((6 // t) * a - 3 * (2 - t) for t in range(1, b + 2))
        costs[covered] = min(costs.get(covered, 10000), cost)
    _, z = coefficient(edges)
    if free:
        yield 0, 6 * (z - 311) - 5 * (3 * potential + 5 * min(costs.values()))
        return
    # Retain even dominated states, to track the exact uncovered count.
    dp = {0: 0}
    for _ in range(5):
        new = {}
        for old, c in dp.items():
            for addition, d in costs.items():
                union = old | addition
                new[union] = min(new.get(union, 10000), c + d)
        dp = new
    for mask, value in dp.items():
        missing = len(edges) - mask.bit_count()
        yield missing, 6 * (z - 311) - 5 * (3 * potential + value)


def main():
    best, sixth, free = {}, {}, {}
    for edges in graphs(7):
        for _, score in losses(edges, free=True):
            d = len(edges)
            free[d] = max(score, free.get(d, -100000))
            assert score <= 960
            if d <= 2:
                assert score <= -216
            if d == 1:
                assert score <= -876
            if d <= 12:
                assert score <= 630
        if len(edges) > 6:
            continue
        out = best if len(edges) <= 5 else sixth
        for u, score in losses(edges):
            out[u] = max(score, out.get(u, -100000))
            if out is best:
                assert score <= 120 * u
            else:
                assert score <= 552
    print(sorted(free.items()))
    print(sorted(best.items()))
    print(sorted(sixth.items()))
    for d in range(1, 6):
        star = frozenset((0, i) for i in range(1, d + 1))
        score = 6 * (coefficient(star)[1] - 311) - 5 * price(star)
        print(d, score)
        assert score + 120 * d <= 354


if __name__ == '__main__':
    main()

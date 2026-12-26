"""Small independent replays for Diagonal-Loss.md. No external packages."""

from itertools import combinations, combinations_with_replacement
from math import comb


def pair_price(weights):
    """Enumerate multisets of maximal color classes, up to a capacity cut."""
    z = len(weights)
    edges = list(combinations(range(z), 2))
    demand = [1 + weights[i] + weights[j] for i, j in edges]
    triangles = [
        tuple(k for k, (i, j) in enumerate(edges) if i in T and j in T)
        for T in combinations(range(z), 3)
    ]
    price = z - 2 + sum(weights)
    checked = 0
    for h in range(price + 1):
        a = 2 + h
        b = price - h
        target = comb(min(z, a), 2) + max(0, a - z) * (z - 1) if h else 0
        ties = 0
        for j in range(b + 1):
            if sum(demand) - ((b - j) * (z - 1) + 3 * j) > target:
                continue
            for stars in combinations_with_replacement(range(z), b - j):
                s = [stars.count(i) for i in range(z)]
                left = [d - s[u] - s[v] for d, (u, v) in zip(demand, edges)]
                if sum(max(0, n) for n in left) > target + 3 * j:
                    continue
                for tris in combinations_with_replacement(triangles, j):
                    residual = left.copy()
                    for tri in tris:
                        for k in tri:
                            residual[k] -= 1
                    cost = sum(max(0, n) for n in residual)
                    checked += 1
                    assert cost >= target
                    if cost != target:
                        continue
                    ties += 1
                    if z <= max(4, a):
                        continue
                    extra = [n - w for n, w in zip(s, weights)]
                    assert set(extra) <= {0, 1}
                    inner = {i for i, n in enumerate(extra) if n == 0}
                    assert len(inner) == a + j
                    assert j in ({1} if not h else {0, 1} if h == 1 else {0})
                    for tri in tris:
                        assert all(set(edges[k]) <= inner for k in tri)
                    for d, e in zip(residual, edges):
                        if inner.intersection(e):
                            assert d in (0, 1)
                        else:
                            assert d == -1
        assert ties
    return checked


def flexible_diagonals(z, q):
    """Two maps, differing only at a specified pair, at the odd threshold."""
    edges = list(combinations(range(z), 2))
    t, m = 2 * q - 1, q * z - 2
    for e in edges:
        order = e + tuple(i for i in range(z) if i not in e)
        maps = []
        for choice in e:
            f = {}
            for edge in edges:
                center = choice if edge == e else min(edge, key=order.index)
                f[edge] = {k * z + v for v in edge for k in range(q - 1)}
                f[edge].add((q - 1) * z + min(order.index(center), z - 3))
                assert len(f[edge]) == t and max(f[edge]) < m
            for x, y in combinations(edges, 2):
                if set(x).isdisjoint(y):
                    assert f[x].isdisjoint(f[y])
            maps.append(f)
        assert [x for x in edges if maps[0][x] != maps[1][x]] == [e]
        assert len(maps[0][e] ^ maps[1][e]) == 2
    return len(edges)


if __name__ == "__main__":
    profiles = [
        w for z in (4, 5, 6) for w in combinations_with_replacement(range(4), z)
        if sum(w) <= 3
    ] + [(1,) * 6, (1,) * 5 + (2,)]
    print("weight profiles, candidate palettes:", len(profiles),
          sum(map(pair_price, profiles)))
    print("flexible pairs:", sum(flexible_diagonals(z, q)
          for z in range(5, 11) for q in range(1, 5)))
    print("six units, m=10, nine colors:", 3 * comb(10, 3))

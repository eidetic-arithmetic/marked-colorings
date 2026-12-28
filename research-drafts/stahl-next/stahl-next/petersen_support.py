"""The 18 vertices on Petersen support, by exact integer double description."""

from collections import Counter
from itertools import combinations

from projective_cube_dd import dot, double_description, primitive, rank_profile


def check():
    nodes = list(combinations(range(5), 2))
    edges = [
        (i, j)
        for i, j in combinations(range(10), 2)
        if not set(nodes[i]) & set(nodes[j])
    ]
    omitted = [next(iter(set(range(5)) - set(nodes[i] + nodes[j]))) for i, j in edges]
    assert len(edges) == 15
    directions = [tuple(int(k == i) for k in omitted) for i in range(5)]
    signings = [
        tuple(1 - ((z >> i ^ z >> j) & 1) for i, j in edges) for z in range(0, 1024, 2)
    ]
    assert set(directions) == {s for s in signings if sum(s) == 3}

    candidates = []
    for five in combinations(range(15), 5):
        row = tuple(int(i in five) for i in range(15))
        degrees = Counter(x for e in five for x in edges[e])
        if len(degrees) == 5 and set(degrees.values()) == {2}:
            candidates.append(row)
        if len(degrees) == 10:
            candidates.append(tuple(1 + x for x in row))
    assert Counter(map(sum, candidates)) == {5: 12, 20: 6}
    assert len(rank_profile(candidates)[0]) == 11
    loads = [sum(r) // 5 for r in candidates]
    assert all(dot(r, c) == u for r, u in zip(candidates, loads) for c in directions)
    inequalities = {primitive(tuple(r[j] for r in candidates)) for j in range(15)}
    for cut in signings:
        ev = tuple(dot(r, cut) - u for r, u in zip(candidates, loads))
        assert min(ev) >= 0
        if max(ev):
            inequalities.add(primitive(ev))
    for i in range(18):
        active = [c for c in inequalities if c[i] == 0]
        assert len(rank_profile(active)[0]) == 10
    facets = double_description(candidates)
    assert facets <= inequalities
    print("Petersen vertices", len(candidates), "facets", len(facets))


if __name__ == "__main__":
    check()

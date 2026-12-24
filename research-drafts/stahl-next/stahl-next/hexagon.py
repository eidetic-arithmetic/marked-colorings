"""Exact cost for three colors on the matching graph, hexagon.md."""
from functools import cache
from itertools import combinations
from math import comb


def penalty(i, j):
    return max(0, min((i-j) % 6, (j-i) % 6)-1)


@cache
def best(code):
    """Least incident cost with these neighbors already labeled."""
    return min(sum(penalty(c, i)*((code >> (3*i)) & 7) for i in range(6))
               for c in range(6))


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    # The cyclic list of nonempty proper subsets, written as bit masks.
    labels = [1, 3, 2, 6, 4, 5]
    for i, a in enumerate(labels):
        assert labels[(i+3) % 6] == 7-a
        for j, b in enumerate(labels):
            assert penalty(i, j) == (not a & b) + ((a | b) == 7)

    pairs = list(combinations(range(6), 2))
    triples = [(0, i, j) for i, j in combinations(range(1, 6), 2)]
    updates = []
    for t in triples:
        incident = [(k, 0 if set(p) <= set(t) else 3)
                    for k, p in enumerate(pairs) if set(p) <= set(t) or not set(p) & set(t)]
        assert len(incident) == 6
        updates.append([[(k, 1 << (3*((c+offset) % 6))) for k, offset in incident]
                        for c in range(6)])

    nodes = [0]*11

    def search(depth, cost):
        if cost >= 10:
            return
        nodes[depth] += 1
        assert depth < 10
        for changes in updates[depth]:
            new = cost
            for k, delta in changes:
                new -= best(rows[k])
                rows[k] += delta
                new += best(rows[k])
            search(depth+1, new)
            for k, delta in changes:
                rows[k] -= delta

    for r in range(7):
        for s in range(min(r, 6-r)+1):
            single = [0]*s+[1]*(6-r-s)+[2]*r
            rows = [sum(1 << (3*single[i]) for i in p) for p in pairs]
            assert all(best(row) == 0 for row in rows)
            search(0, 0)
    print('hexagon prefixes', nodes)

    # Equality on the cube. Check all edges, including their opposites.
    def label(x):
        w = x.bit_count()
        if w <= 1:
            return 1
        if w == 2:
            return 1 if x & 1 else 2
        if w == 3:
            return 0 if x & 1 else 3
        return (label(63-x)+3) % 6

    assert all((label(x)+3) % 6 == label(63-x) for x in range(64))
    lost = sum(not labels[label(x)] & labels[label(x | (1 << i))]
               for x in range(64) for i in range(6) if not (x >> i & 1))
    assert lost == 10
    print('cube losses', lost, 'whole-ground lower bound', (lost*comb(12, 5)+191)//192)


if __name__ == '__main__':
    verify()

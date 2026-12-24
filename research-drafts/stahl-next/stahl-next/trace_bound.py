"""Maximum size of a 2-intersecting family of four-subsets of eight."""
from itertools import combinations

def maximum():
    masks = [sum(1 << x for x in t) for t in combinations(range(8), 4)]
    edges = [sum(1 << j for j,b in enumerate(masks)
                 if 2 <= (a & b).bit_count() < 4) for a in masks]
    best = 1
    def visit(size, candidates):
        nonlocal best
        best = max(size, best)
        while size + candidates.bit_count() > best:
            bit = candidates & -candidates
            candidates ^= bit
            visit(size+1, candidates & edges[bit.bit_length()-1])
    visit(1, edges[0])
    return best


def closure_conflict(traces):
    """Return whether forced one-mark-palette equalities join a disjoint pair."""
    traces = list(dict.fromkeys(frozenset(a) for a in traces))
    disjoint = [(i, j) for i, j in combinations(range(len(traces)), 2)
                if not traces[i] & traces[j]]
    active = {i for pair in disjoint for i in pair}
    parent = list(range(len(traces)))

    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for i, j in combinations(range(len(traces)), 2):
        if (i in active or j in active) and len(traces[i] & traces[j]) == len(traces[i]) - 1:
            parent[root(i)] = root(j)
    return any(root(i) == root(j) for i, j in disjoint)


def six_trace_regression():
    traces = list(map(frozenset, ((2, 3, 6, 7), (0, 1, 4, 8),
                                  (3, 6, 7, 8), (0, 1, 2, 6),
                                  (3, 4, 7, 8), (0, 4, 7, 8))))
    disjoint = [(i, j) for i, j in combinations(range(6), 2)
                if not traces[i] & traces[j]]
    assert disjoint == [(0, 1), (3, 4)]
    for omitted in range(9):
        ground = set(range(9)) - {omitted}
        pairs = [(i, j) for i, j in disjoint
                 if (traces[i] | traces[j]) == ground]
        if omitted == 5:
            assert pairs == disjoint
            assert len(traces[0] & traces[3]) == 2
        else:
            assert not pairs
    assert closure_conflict(traces)
    assert all(not closure_conflict(a) for a in combinations(traces, 5))


if __name__ == '__main__':
    six_trace_regression()
    print(maximum())

"""Check the orientation bound and the three-mark palette obstructions."""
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


def check_path(family, row):
    path = [set(map(int, word)) for word in row.split()]
    assert all(a in family for a in path)
    assert not path[0] & path[-1]
    for a, b in zip(path, path[1:]):
        assert len(a & b) == 3
        assert any(not a & t or not b & t for t in family)
    assert closure_conflict(family)


def common_name_regression():
    for shift in (3, 4):
        blocks = [set(range(start, start + 4)) for start in (0, shift)]
        family = [set(a) for a in combinations(range(9), 4)
                  if all(len(block.intersection(a)) >= 2 for block in blocks)]
        row = ("0145 0134 0347 0367 2367" if shift == 3 else
               "0145 0146 0167 0267 2367")
        check_path(family, row)


def two_color_regression():
    ground = set(range(9))
    for shift in range(1, 5):
        blocks = [set(range(start, start + 5)) for start in (0, shift)]
        family = [set(a) for a in combinations(ground, 4)
                  if any(len(block.intersection(a)) >= 3 for block in blocks)]
        row = ("0126 0123 0137 0347 3457" if shift == 1 else
               "0123 0124 0145 0456 4567")
        check_path(family, row)
    cycle = [{(4*i + j) % 9 for j in range(4)} for i in range(9)]
    assert all(not a & b for a, b in zip(cycle, cycle[1:] + cycle[:1]))


if __name__ == '__main__':
    common_name_regression()
    two_color_regression()
    six_trace_regression()
    print(maximum())

"""The five-point path test of one-mark.md. Standard library only."""
from functools import cache
from itertools import combinations, permutations, product


X = frozenset(range(5))
EDGES = tuple(combinations(range(5), 2))
ORDERS = tuple(permutations(range(5)))
TRACES = tuple(frozenset(t) for k in range(5) for t in combinations(range(5), k))


def stable_sets(order):
    neighbors = list(zip(order, order[1:]))
    return tuple(t for t in TRACES if not any(i in t and j in t for i, j in neighbors))


STABLE = {order: stable_sets(order) for order in ORDERS}


def path_endpoints(bad):
    good = set(EDGES) - set(bad)
    return {order[0] for order in ORDERS
            if all(any(t.isdisjoint(e) for e in good) for t in STABLE[order])}


def relabel(edges, p):
    return tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in edges))


def minimal_graphs(loss):
    # Every bad graph is visited, without using symmetry until the last line.
    missing = {}
    representatives = set()
    for size in range(11):
        for edges in combinations(EDGES, size):
            missing[edges] = 5 - len(path_endpoints(edges))
            if missing[edges] < loss:
                continue
            if any(missing[edges[:i] + edges[i+1:]] >= loss for i in range(size)):
                continue
            representatives.add(min(relabel(edges, p) for p in ORDERS))
    return sorted(representatives)


@cache
def can_survive(edges):
    # At least one stable trace has to meet all the edges of this name.
    return all(any(all(not t.isdisjoint(e) for e in edges) for t in stable)
               for stable in STABLE.values())


def options(edges, t):
    return {c for c in range(4) if all(not t.isdisjoint(e) for e in edges[c])}


def can_color_traces(edges):
    choices = {t: options(edges, t) for t in TRACES}
    while all(choices.values()):
        smaller = {
            t: names - {next(iter(single)) for u, single in choices.items()
                        if len(single) == 1 and t.isdisjoint(u) and len(t) + len(u) >= 3}
            for t, names in choices.items()
        }
        if smaller == choices:
            return True
        choices = smaller
    return False


def two_deletions(edges):
    for i, j in permutations(range(5), 2):
        for c, d in permutations(range(3), 2):
            leaves = {x for x in X - {i, j}
                      if tuple(sorted((i, x))) in edges[c] and tuple(sorted((j, x))) in edges[d]}
            if len(leaves) >= 2:
                return True
    return False


def three_deletions(edges):
    for i, j in EDGES:
        if options(edges, {i}) != {3} or options(edges, {j}) != {3}:
            continue
        removed = sorted(X - {i, j})
        left = list(product(*(options(edges, {i, x}) - {3} for x in removed)))
        right = list(product(*(options(edges, {j, x}) - {3} for x in removed)))
        if all(len(set(a)) == len(set(b)) == 3
               for a in left for b in right
               if all(a[r] != b[s] for r, s in permutations(range(3), 2))):
            return True
    return False


def check_labels(graph):
    survivors = 0
    for word in product(range(3), repeat=len(graph)):
        by_name = [tuple(e for e, v in zip(graph, word) if v == c) for c in range(4)]
        if not all(map(can_survive, by_name)):
            continue
        if not can_color_traces(by_name):
            continue
        if two_deletions(by_name) or three_deletions(by_name):
            continue
        survivors += 1
        assert len(set(word)) == 3
        for c, d in combinations(range(3), 2):
            assert any(not set(e).isdisjoint(f) for e in by_name[c] for f in by_name[d])
    return survivors


def verify():
    for loss in (1, 2):
        graphs = minimal_graphs(loss)
        assert len(graphs) == (1 if loss == 1 else 3)
        for graph in graphs:
            count = check_labels(graph)
            print(loss, ' '.join(f'{i}{j}' for i, j in graph),
                  3**len(graph), 'labelings,', count, 'survive')
            if loss == 2:
                assert count == 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify()

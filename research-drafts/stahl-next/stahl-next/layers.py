"""Check shared transversal formulas against independent choices of color sets."""
from itertools import combinations, product


def matching(edges):
    adj = {}
    for a, b in edges:
        adj.setdefault(a, []).append(b)
    mate = {}

    def extend(a, seen):
        for b in adj[a]:
            if b not in seen:
                seen.add(b)
                if b not in mate or extend(mate[b], seen):
                    mate[b] = a
                    return True
        return False

    return sum(extend(a, set()) for a in adj)


def layers(k, demands, edges):
    return [matching((a, b) for a, b in edges
                     if demands[a] >= j and demands[b] >= k+1-j)
            for j in range(1, k+1)]


def small():
    count = 0
    possible = list(product(range(2), range(2, 4)))
    for mask in range(16):
        edges = [e for i, e in enumerate(possible) if mask >> i & 1]
        legal = [x for x in product(range(2), repeat=4)
                 if all(x[a]+x[b] <= 1 for a, b in edges)]
        for k in range(1, 4):
            totals = {tuple(map(sum, zip(*choices)))
                      for choices in product(legal, repeat=k)}
            for d in product(range(k+2), repeat=4):
                exact = min(sum(max(0, a-b) for a, b in zip(d, t)) for t in totals)
                price = sum(max(0, a-k) for a in d) + sum(layers(k, d, edges))
                assert price == exact, (edges, k, d)
                count += 1
    print(count, "graph, multiplicity and demand instances")


def marked():
    v = range(8)
    triples = list(map(frozenset, combinations(v, 3)))
    outer = list(map(frozenset, combinations(v, 4)))
    special = frozenset(range(4))
    fixed = [{s for s in outer if i in s and s & special} | {special}
             for i in (6, 7)]
    h = len(set(outer) - set.union(*fixed))
    allowed = [{t for t in triples if all(s & t for s in f)} for f in fixed]
    for i, w in zip((6, 7), allowed):
        assert w == {t for t in triples if i in t and t & special}
    r = [sum(t in w for w in allowed) for t in triples]
    edges = [(i, j+len(triples)) for i, s in enumerate(triples)
             for j, t in enumerate(triples) if not s & t]
    for k in (1, 2):
        d = [max(0, need-x-(2-k)) for need in (2, 1) for x in r]
        print(k, "colors", h, "outer +", layers(k, d, edges))
    assert h == 15 and layers(2, d, edges) == [0, 22]


if __name__ == "__main__":
    small()
    marked()

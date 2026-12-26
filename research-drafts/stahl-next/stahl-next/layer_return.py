"""Two consecutive layer tests. Run with Python 3 and assertions on."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

from matching48 import A, B, C, M, orbit, survives


def layers(matching):
    for gap in range(6):
        edges = matching[:gap]+matching[gap+1:]
        for orientation in product(range(2), repeat=5):
            first = {e[b] for e, b in zip(edges, orientation)}
            second = {e[1-b] for e, b in zip(edges, orientation)}
            layer = {frozenset(e[b ^ (i in choice)]
                               for i, (e, b) in enumerate(zip(edges, orientation)))
                     for choice in combinations(range(5), 2)}
            assert len(layer) == 10
            assert all(len(s & first) == 3 and len(s & second) == 2 for s in layer)
            yield layer, second, set(matching[gap])


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ref = {frozenset(i if i in choice else i+5 for i in range(5))
           for choice in combinations(range(5), 2)}
    possible = set()
    cases = Counter()
    for matching in (A, B):
        keep = {s for s in ref if survives(s, matching)}
        matrix = Counter()
        for layer, second, spare in layers(matching):
            outside = {s for s in layer-ref if survives(s, M)}
            unmatched = keep-layer
            matrix[len(unmatched), len(outside)] += 1
            if len(unmatched) <= 1:
                assert matching == A and len(unmatched) == 1 and outside
                if len(outside) == 1:
                    e = next(iter(outside))
                    possible.add(e)
                    t = next(iter(unmatched))
                    cases[orbit(e)[1:], (len(t & second), len(t & spare))] += 1
                    assert len(t & spare) == 1 and len(t & second) < 4
        print("A" if matching == A else "B", sorted(matrix.items()))
        assert sum(matrix.values()) == 192
    assert sum(cases.values()) == 12 and len(possible) == 6
    print("First and return types", sorted(cases.items()))

    rows = defaultdict(list)
    for s in map(frozenset, combinations(range(12), 5)):
        if survives(s, M):
            rows[orbit(s)[1:]].append(s)
    for (a, z), row in sorted(rows.items()):
        total = sum(w for s in row for w, m in ((6, A), (3, B), (2, C))
                    if survives(s, m))
        marked = sum(s in possible for s in row)
        price = Fraction(total + 6*marked, len(row))
        print(a, z, len(row), total, marked, price)
        assert total <= 5*len(row)
        if z == 1 and a < 4:
            assert price <= 5


if __name__ == "__main__":
    check()

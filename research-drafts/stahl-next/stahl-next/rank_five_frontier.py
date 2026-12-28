"""Cross-check the joins of the last rank-five reductions.

The original arithmetic routines supply their actual rows.  Here we check
set equality with the hypotheses of the succeeding proofs, and independently
enumerate the equality payment and the one-site palettes.
"""

from collections import Counter
from itertools import combinations, permutations, product

from upper25_adaptive import inputs, survivors
from upper25_center_restriction import excluded, remaining_rows
from upper25_palette_thirteen import profiles, small_sites
from upper25_quartic_budget import candidates, paid_cycle
from upper25_thirteen import rows


def key(n, a, cores):
    return n, a, int("".join(map(str, cores)))


def frontier():
    budget = set(candidates())
    assert len(budget) == 1114
    low = {key(n, a, c) for n, a, z, c, room in budget
           if a <= 1 and not paid_cycle(n, a, c)}
    assert low == {(13, 1, t) for t in (22244, 2444, 3344, 3444, 4444)} | {
        (14, 1, 3444), (14, 1, 4444), (15, 1, 4444)}
    thirteen = {(a, z, key(13, a, c)[-1]) for a, z, c in rows(13)}
    assert thirteen == {(2, 6, 3444), (2, 6, 4444), (3, 7, 4444), (4, 7, 23444)} | {
        (3, 6, t) for t in (22444, 23344, 23444, 24444, 33334, 33344)}
    before = list(remaining_rows())
    central = {row for row in before if not excluded(*row)}
    assert len(before) == 193 and len(central) == 175
    assert {(a, z, key(n, a, c)[-1]) for n, a, z, c, _ in before if n == 13} <= thirteen
    incoming = set(inputs())
    assert len(incoming) == 98 and incoming <= central
    print("Budget, low weight, thirteen, center input/output, adaptive input",
          len(budget), len(low), len(thirteen), len(before), len(central), len(incoming))

    active = {}
    for row in sorted(incoming):
        n, a, z, c, room = row
        assert z == n - 5 + a - len(c)
        assert 0 <= len(c) - a <= 3
        assert sum(c) >= n + a
        count = sum(1 for _ in survivors(row))
        if count:
            k = key(n, a, c)
            assert k not in active
            active[k] = (sum(c) - n - a, room, count)
    assert len(active) == 27
    assert sum(v[2] for v in active.values()) == 1153
    majority = {(3*a+8, a, int("4" * (a+2))) for a in (2, 3, 4)}
    unmarked = {(15, 3, 222444): (0, 1017), (16, 4, 2222444): (0, 912),
                (17, 4, 2223444): (0, 1446), (17, 4, 2224444): (1, 1368),
                (17, 4, 2233344): (0, 1160), (18, 4, 2224444): (0, 2508),
                (21, 5, 22244444): (0, 3671)}
    fourteen = {(14, 3, 23444), (14, 3, 24444)}
    pay = {(15, 3, t) for t in (24444, 33444, 34444, 44444)} | {
        (16, 3, 34444), (16, 3, 44444), (18, 4, 244444), (18, 4, 334444),
        (19, 4, 344444), (19, 4, 444444)}
    short = {(16, 4, 224444), (17, 4, 234444)}
    assignments = {(15, 4, 34444), (15, 4, 44444)}
    three_marks = {(16, 4, 44444)}
    parts = majority, set(unmarked), fourteen, pay, short, assignments, three_marks
    assert set.union(*parts) == set(active)
    assert sum(map(len, parts)) == len(active)
    assert all(active[k][:2] == v for k, v in unmarked.items())
    assert all(len(str(t)) - a == 2 for n, a, t in pay | short)
    assert all(len(str(t)) - a == 1 for n, a, t in assignments | three_marks)
    print("Surviving category counts", sum(v[2] for v in active.values()))
    print("Disjoint profile partition", *(len(p) for p in parts))


def choices(rows, weights):
    """Every payment followed by every choice of padding marks at equality."""
    for i, row in enumerate(rows):
        for x in row & set(range(len(weights))):
            positive = {j for j, w in enumerate(weights) if w > (x == j)}
            others = rows[:i] + rows[i+1:]
            for extra in combinations(set(range(16)) - positive, 3 - len(positive)):
                marks = positive.union(extra)
                sizes = sorted(len(r - marks) for r in others)
                assert len(set.union(*others) - marks) == sum(sizes)
                if sizes[0] >= 2 and sum(sizes) >= 10:
                    yield "short projections"
                elif sizes == [1, 4, 4, 4]:
                    yield "singleton"


def payments():
    for weights, expected in (((1, 1, 1, 1), 10000), ((2, 1, 1), 1000)):
        counts = Counter()
        # Each original positive point occurs in exactly 1+w rows. Each
        # other point fills a single slot. Relabeling them loses no cases.
        for incidences in product(*(combinations(range(5), 1+w) for w in weights)):
            points = iter(range(len(weights), 16))
            rows = []
            for i in range(5):
                row = {x for x, block in enumerate(incidences) if i in block}
                row.update(next(points) for _ in range(4-len(row)))
                rows.append(row)
            assert next(points, None) is None
            outcomes = tuple(sorted(set(choices(rows, weights))))
            assert outcomes, (incidences, weights)
            counts[outcomes] += 1
        assert sum(counts.values()) == expected
        short, singleton = "short projections", "singleton"
        assert counts == ({(short,): 9750, (short, singleton): 240, (singleton,): 10}
                          if weights[0] == 1 else {(short,): 1000})
        print("Payments", weights, sorted(counts.items()))


def shapes():
    # Think of the four one-site names as vertices. Each point in two
    # such names is an edge of a loopless multigraph on these vertices.
    V = range(4)
    E = tuple(combinations(V, 2))
    symmetries = [(p, tuple(E.index(tuple(sorted((p[i], p[j])))) for i, j in E))
                  for p in permutations(V)]
    found = set()
    for outside in (0, 1):
        for centers in product(V, repeat=2+outside):
            for partner in (V if outside else (-1,)):
                degrees = tuple(5 - centers.count(i) - (i == partner) for i in V)
                assert sum(degrees) == 2 * (9 - outside)
                # Choose m01, m02. Vertex 0 fixes m03 and the remaining
                # triangle has uniquely determined edge multiplicities.
                for a, b in product(range(degrees[0] + 1), repeat=2):
                    c = degrees[0] - a - b
                    x, y, z = degrees[1] - a, degrees[2] - b, degrees[3] - c
                    assert (x + y - z) % 2 == 0
                    d = (x + y - z) // 2
                    edges = a, b, c, d, x-d, y-d
                    if min(edges) < 0:
                        continue
                    images = []
                    for p, move in symmetries:
                        counts = [0] * 6
                        for index, value in zip(move, edges):
                            counts[index] = value
                        images.append((outside, tuple(sorted(p[i] for i in centers)),
                                       p[partner] if outside else -1, tuple(counts)))
                    found.add(min(images))
    assert tuple(sorted(found)) == profiles()
    coincident = []
    for shape in sorted(found):
        centers, sites = small_sites(shape)
        assert len(centers) == len(set(centers)) == 3
        assert all(len(site) == 5 and 12 not in site for site in sites)
        for i in range(12):
            assert (i in centers) + sum(i in s for s in sites) == 2 - (i == 11)
        if len(set(sites)) < 4:
            coincident.append(shape)
    assert (len(found), len(coincident)) == (47, 2)
    print("One-site shapes", len(found), "coincident", len(coincident),
          "five variants", 5 * (len(found)-len(coincident)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    frontier()
    payments()
    shapes()

"""Replay the four-dimensional face selection in Common-Labels.md."""

from collections import Counter
from itertools import combinations
from math import comb, prod


def vertices(fixed, moving, r):
    return [fixed | frozenset(x) for x in combinations(moving, r)]


def selected(m):
    ground = frozenset(range(2 * m))
    tests, facets = set(), set()
    ridges = Counter()
    sizes = Counter()

    def test_edges(sets):
        for x, y in combinations(sets, 2):
            if len(x - y) == 1:
                tests.add(x & y)
                tests.add(ground - x - y)

    def test_extra_points(fixed, moving):
        assert len(moving) == 4 and len(fixed) == m - 2
        for base in (fixed, ground - fixed - moving):
            u = min(ground - base - moving)
            test_edges(vertices(base, moving | {u}, 2))

    for ties in combinations(ground, 5):
        moving = frozenset(ties)
        above = frozenset(i for i in ground if prod(i - j for j in ties) > 0)
        for fixed in (above, ground - moving - above):
            r = m - len(fixed)
            if not 1 <= r <= 4:
                continue
            sizes[r] += 1
            facets.add((fixed, moving))
            test_edges(vertices(fixed, moving, r))
            for u in moving:
                for chosen in (0, 1):
                    if not 1 <= r - chosen <= 3:
                        continue
                    base = fixed | {u} if chosen else fixed
                    free = moving - {u}
                    ridges[base, free] += 1
                    if r - chosen == 2:
                        test_extra_points(base, free)

    assert all((ground - fixed - moving, moving) in facets for fixed, moving in facets)
    assert set(ridges.values()) == {2}
    for r in range(1, 5):
        assert sizes[r] == 2 * comb(m - r + 2, 2) * comb(m - 3 + r, 2)
    assert len(tests) <= 660 * len(facets) <= 5280 * m**4
    assert all(len(x) == m - 1 for x in tests)
    print(f"m={m} facets={len(facets)} ridges={len(ridges)} "
          f"tests={len(tests)}/{comb(2*m,m-1)}")


if __name__ == "__main__":
    for m in range(3, 11):
        selected(m)

"""A full ordinary singleton palette at both points of a short projection."""

from itertools import combinations


ORDINARY = frozenset(range(11))
A, X = 10, 9
MARKS = frozenset((11, 12, 13))
ROWS = tuple(frozenset(row) for row in (
    (A, X, 11, 12), (0, 1, 11, 13), (2, 3, 12, 13), (4, 5, 11, 12),
))
NINE = ORDINARY - {A, X}
Y = frozenset((0, 1, 2))
EXCEPTION = frozenset((X, 0, 1, 2, 3))
SINGLETONS = tuple(NINE - missing for missing in (
    frozenset((0, 1, 3, 4)),
    frozenset((0, 2, 5, 6)),
    frozenset((1, 2, 7, 8)),
))


def color(site):
    if site in SINGLETONS:
        return SINGLETONS.index(site)
    if site == EXCEPTION or A in site and site & EXCEPTION:
        return 3
    if A in site:
        return 5
    if X in site and site & Y or Y <= site:
        return 4
    return 5


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    sites = [(frozenset(choice), color(frozenset(choice)))
             for choice in combinations(ORDINARY, 5)]
    for i, (site, name) in enumerate(sites):
        assert all(name != other_name or site & other for other, other_name in sites[:i])
    all_names = {name for site, name in sites}
    assert all_names == set(range(6))
    for pair in combinations(ORDINARY, 2):
        h = sum(row <= frozenset(pair) | MARKS for row in ROWS)
        palette = {name for site, name in sites if not site.intersection(pair)}
        assert len(palette) <= 4 + h
    for point in (A, X):
        assert {name for site, name in sites if point not in site} == all_names
    assert sum(not site.intersection((A, X)) for site, _ in sites) == 126
    print("462 proper ordinary sites, 55 pair caps, both exceptional singletons use all six labels")


if __name__ == "__main__":
    verify()

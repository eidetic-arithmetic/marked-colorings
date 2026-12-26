"""Verify the six-trace obstruction in the handoff on all five-sites."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

V = frozenset(range(1, 17))
X, Y = frozenset((1, 2, 3, 4)), frozenset((1, 2, 3, 5))
P = frozenset((6, 7))
A, B = frozenset((8, 9)), frozenset((10, 11))
marked = P | A | B
outside = sorted(V - X - Y - marked)
sites = list(map(frozenset, combinations(sorted(V), 5)))


def family(center, leaves, extra):
    return {s for s in sites if
            (center in s and not s.isdisjoint(leaves))
            or (leaves <= s and (s - leaves) <= extra)
            or s == extra | {center}}


def triangle(triple):
    return {s for s in sites if len(s & triple) >= 2}


classes = {i: family(i, X, P | B) for i in A}
classes.update({i: family(i, Y, P | A) for i in B})
for k in range(4):
    classes[20 + k] = triangle(P | {outside[k]})
for k in range(5):
    classes[30 + k] = triangle(frozenset(outside[(k + t) % 5] for t in range(3)))

# A family is maximal intersecting iff it contains precisely those
# sites that meet every member. Store indices of sites as bits.
through = {v: sum(1 << i for i, s in enumerate(sites) if v in s) for v in V}
meeting = {}
for s in sites:
    mask = 0
    for v in s:
        mask |= through[v]
    meeting[s] = mask
for color in classes.values():
    members = sum(1 << i for i, s in enumerate(sites) if s in color)
    assert all((s in color) == (members & meeting[s] == members) for s in sites)
assert Counter(map(len, classes.values())) == {1040: 4, 936: 9}
capacity = sum(map(len, classes.values()))
demand = sum(1 + len(s & marked) for s in sites)
assert capacity - demand == 26
assert all(X | Y not in color for color in classes.values())
assert 13 * comb(15, 4) - capacity == 5161
print("Capacity, demand, unserved site:", capacity, demand, sorted(X | Y))

menus = {X: A, Y: B}
menus.update({P | {u, v}: frozenset((u, v)) for u in A for v in B})
for row, menu in menus.items():
    extensions = {j: sum(row | {y} in color for y in V - row)
                  for j, color in classes.items()}
    assert sum(a == 12 for a in extensions.values()) == len(row & marked)
    assert {j for j, a in extensions.items() if a in (4, 5)} == menu
    assert all(extensions[j] == 5 for j in menu)
    print("Trace, transversals, options:", sorted(row), len(row & marked), sorted(menu))


def polynomial(left, right):
    """Select left options at X, right at Y and one at each middle trace."""
    rows = list(menus)
    choices = [list(combinations(menus[s], left if s == X else right if s == Y else 1))
               for s in rows]
    edges = [(i, j) for i, j in combinations(range(6), 2) if rows[i].isdisjoint(rows[j])]
    result = Counter()
    for assignment in product(*choices):
        conflicts = sum(len(set(assignment[i]) & set(assignment[j])) for i, j in edges)
        result[conflicts] += 1
    return result


z, c, d = polynomial(1, 1), polynomial(0, 2), polynomial(2, 0)
assert z == {1: 16, 2: 32, 3: 16}
assert c == d == {j: comb(4, j) for j in range(5)}
t = Fraction(1, 8)


def value(poly):
    return sum(v * t**j for j, v in poly.items())


assert 4 * value(c) * value(d) > value(z)**2
print("Conflict polynomials for ordinary and defect states:", z, c, d)

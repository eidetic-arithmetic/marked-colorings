"""Ordinary targets at adjacent contacts. See Impure-Contact.md."""
from itertools import product

import ordinary_grids as o
from nonincident_grids import distance, grid, modes, offset


def paired_contact(x, a, y, b):
    # Positions on *actual* sides, so distance two means contact.
    return a == b == (3, 0) and distance(x, y) == 2


def two_surpluses(left, right):
    """Test the complementary positions at a two-surplus contact."""
    for x, (h, a) in left.items():
        for y, (k, b) in right.items():
            if h == k or distance(x, y) != 2 or not (a & y and b & x):
                continue
            u, v = o.TOP ^ y, o.TOP ^ x
            if o.can_add(u, h, left, right) or o.can_add(v, k, right, left):
                continue
            # Otherwise try all surplus locations at the two empty readings.
            def options(w, side):
                if w in side:
                    return
                for mark in o.bits(o.TOP ^ w):
                    if all(o.compatible(w, (0, mark), z, r, False)
                           for z, r in side.items()):
                        yield (0, mark)
            if not any(o.compatible(u, r, v, s, True)
                       for r, s in product(options(u, left), options(v, right))):
                return False
    return True


def paired_test(left, right):
    matches = []
    for x, a in left.items():
        for y, b in right.items():
            if paired_contact(x, a, y, b):
                matches.append((x, y))
            elif not o.compatible(x, a, y, b, True):
                return 0
    # Only 1 and 2 are added, so the old compatibility test for the
    # added reading applies, even against clean readings of 3.
    for x, y in matches:
        if not any(o.can_add(o.TOP ^ x, h, right, left)
                   and o.can_add(o.TOP ^ y, h ^ 3, left, right)
                   for h in (1, 2)):
            return 1
    if not o.extends(left, right) or not o.extends(right, left):
        return 2
    if not two_surpluses(left, right):
        return 3
    return 4


def paired_check():
    x, y = 7, 25
    counts = [0] * 5
    for i, j in product(o.TRIPLES, repeat=2):
        if distance(i, j) != 2 or distance(x, i) > 1 or distance(y, j) > 1:
            continue
        for left, right in product(o.sides(x, y), o.sides(i, j)):
            counts[paired_test(left, right)] += 1
    print("paired", counts)
    assert not counts[-1]


def can_add(x, h, side):
    """Same-side upper bound on excess for a new ordinary target."""
    if x in side:
        return side[x] == (h, 0)
    for y, (k, a) in side.items():
        excess = (h ^ k).bit_count()
        if a:
            excess += -1 if abs(a) & (x ^ y) else 1
        if excess > distance(x, y):
            return False
    return True


def nonincident_test(left, right):
    # Right positions are now reindexed by the antipode.
    neighbors = {1: (3, 9), 2: (3, 6), 4: (6, 12), 3: (1, 2), 6: (2, 4)}
    for x, (h, a) in left.items():
        for y, (k, b) in right.items():
            if a or b or h != k or distance(x, y) > 1:
                continue
            if x == y:
                return 0
            p, q = neighbors[h]
            if not any(can_add(y, u, left) and can_add(x, v, right)
                       for u, v in [(p, q), (q, p)]):
                return 0
    pairs = []
    for x, (h, a) in left.items():
        for y, (k, b) in right.items():
            if a and abs(a) == abs(b):
                continue
            excess = (h ^ k).bit_count()
            for mark in (a, b):
                if mark:
                    excess += 1 if abs(mark) & (x ^ y) else -1
            if excess < int(x == y):
                return 1
            if not excess and distance(x, y) == 1 and x in right and y in left:
                pairs.append((x, y))
    for x, y in pairs:
        h, a = left[x]
        k, b = right[y]
        u, v = left[y][0], right[x][0]
        z = offset(h, a)
        if z != offset(k, b) or z not in (0, 1):
            return 2
        if z == 0 and (h & ~u) != (k & ~v):
            return 2
        if z == 1 and (u & ~h) != (v & ~k):
            return 2
    return 3


def nonincident_check(top, reversed_path):
    triples = [w for w in range(top + 1) if w.bit_count() == 3]
    counts = [0] * 5
    for mode, e in [(0, 0), (1, 8), (2, 8)]:
        left = grid(7, 56, 1, 2, 4, mode, e)
        for x, y in product(triples, repeat=2):
            if x & y:
                continue
            fixed = top ^ x ^ y
            for m, f in modes(y):
                # Right pair has reindexed position x. On a reversed
                # path it must be selectable despite singleton priority.
                if reversed_path and (x == 7 or any(
                    t == (3, 0) and distance(x, w) <= 1
                    for w, t in left.items()
                )):
                    counts[0] += 1
                    continue
                a, c = (4, 1) if reversed_path else (1, 4)
                g = grid(x | fixed, y | fixed, a, 2, c, m, f)
                right = {top ^ w: t for w, t in g.items()}
                counts[1 + nonincident_test(left, right)] += 1
    print(top, reversed_path, counts)
    assert not counts[-1]


if __name__ == '__main__':
    paired_check()
    for free in (63, 127):
        for reverse in (False, True):
            nonincident_check(free, reverse)

"""Finite charge and trace checks for mixed-thirteen.md."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from large_thirteen import classify
from thirteen import force_points, masks, small


# Charge, individual sites and four-sets, for classes of charge below 90.
ROWS = ((53, 2, 0), (62, 0, 1), (72, 3, 0), (81, 4, 0), (81, 1, 1))


def large(family, cost):
    g = len(family)
    if g == 1:
        return
    counts = Counter(z for s in family for z in combinations(sorted(s), 4))
    assert any(cost >= p and g <= a + q * max(counts.values())
               for p, a, q in ROWS)
    if g >= 3 and cost < 72:
        assert max(counts.values()) == g


def middle(g):
    """Two common points are already known. Search triples on the other ten."""
    sets = masks(10, 3)
    forbidden = {s: sum(1 << i for i, x in enumerate(masks(10, 4))
                        if not x & s) for s in sets}
    pairs = {s: [x for x in masks(10, 2) if x & s == x] for s in sets}
    nodes = 0

    def visit(family, pool, lost):
        nonlocal nodes
        nodes += 1
        if len(family) + len(pool) < g:
            return
        if len(family) >= 3:
            whole = family + pool
            if any(sum(not x & (1 << p) for x in whole) <= 1 for p in range(10)):
                return
            for q in pairs[7]:
                rest = [x for x in whole if x & q != q]
                if len(rest) <= 7:
                    return
                if any(sum(x & z != z for x in rest) <= 1
                       for y in rest[:2] for z in pairs[y]):
                    return
        assert len(family) < g
        cells = [sum(1 << i for i, x in enumerate(family) if x >> j & 1)
                 for j in range(10)]
        seen = set()
        for s in pool:
            key = tuple(sorted(cells[j] for j in range(10) if s >> j & 1))
            if key in seen:
                continue
            seen.add(key)
            new = lost | forbidden[s]
            size = new.bit_count()
            cap = min(g+111, 2*size - lost.bit_count())
            tail = [x for x in pool if x != s
                    and (lost | forbidden[x]).bit_count() <= size
                    and (new | forbidden[x]).bit_count() <= cap]
            visit(family + [s], tail, new)

    assert sets[0] == 7
    visit([7], list(sets[1:]), forbidden[7])
    return nodes


def charges():
    for n in range(1, 8):
        for rows in combinations_with_replacement(ROWS, n):
            c, a, q = map(sum, zip(*rows))
            if c <= 317 and a+6*q >= 27:
                assert c > 280 and (a, q) in ((3, 4), (0, 5))
            if c <= 386 and 2*a+5*q >= 35:
                assert n == 5 and c >= 377

    # A surplus of two or more at a point. Count all the exceptional sites
    # of a selection of size at most W-1 when W is 9 or 10.
    for w in (9, 10):
        for j in range(9):
            n = w+4-j
            for k in range(1, min(n, w-1)+1):
                room = 746 - 90*j - 53*(n-k)
                for rows in combinations_with_replacement(ROWS, k):
                    c, a, q = map(sum, zip(*rows))
                    assert c > room or a+8*q < 64

    # All possible profiles after excluding j <= 4 and paying the large
    # classes. At four-point support every unit assignment costs at least 72.
    for z in (4, 5):
        for w in combinations_with_replacement(range(1, 7), z):
            if sum(w) > 6:
                continue
            for j in range(5, 9):
                n = sum(w)+4-j
                units = max(0, n-sum(x for x in w if x > 1)) if z == 4 else 0
                extra = 746 - 90*j - 53*n - 19*units
                if extra < 0:
                    continue
                limit = 90 + extra//4
                print('marks', ''.join(map(str, w)), 'small', j,
                      'large', n, 'selected through', limit)
                assert max(w) <= 2 and limit <= 111
                if max(w) == 1:
                    continue
                assert limit <= 101
                for paid in range(3):
                    # Number of large classes at a specified double mark.
                    if n-paid > sum(w)-2:
                        continue
                    elsewhere = sum(x for x in w if x > 1)-2
                    u = max(0, n-paid-elsewhere) if z == 4 else 0
                    rem = 746 - 90*j - 53*n - 19*u
                    if rem < 0:
                        continue
                    assert paid >= 1
                    if paid == 1:
                        assert 90 + rem//4 <= 97
                    if j >= 7:
                        assert paid == 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    classify(large)
    print('ten exceptions, charge 97, prefixes', small(10, 97, 3, 0))
    print('14 through 19 exceptions, prefixes', [middle(g) for g in range(14, 20)])
    for g in range(20, 38):
        force_points(g, 111, 1, 3, slopes=((0, 0), (0, 5), (1, 5), (4, 5)))
    charges()

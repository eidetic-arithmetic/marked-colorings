"""Overlap after paying weight units at opposite prescriptions."""
from collections import Counter
from math import comb

from upper25_quartic_budget import candidates, paid_cycle, reserve_four


def remaining():
    for row in sorted(set(candidates())):
        order, weight, empty, cores, room = row
        if weight < 2 or len(cores) < weight + 4 or paid_cycle(order, weight, cores):
            continue
        if any(reserve_four(order, empty, cores, room, s) for s in (12, 11, 10)):
            continue
        yield row


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    counts = Counter()
    triangles = []
    for order, weight, empty, cores, room in remaining():
        excess = sum(cores) - order - weight
        gap = len(cores) - weight
        counts[gap, excess] += 1
        assert 0 <= excess <= 3
        if gap > 4 or excess < 2:
            continue
        assert cores[:3] == (2, 2, 2)
        assert cores[3] >= 1 + excess and min(cores[4:]) == 4
        if excess == 3:
            loss = 2 * comb(order - 3, 2) - weight * (order - 4)
            assert reserve_four(order, empty, cores, room - loss, 11)
            triangles.append((order, weight, empty, room, loss))
        if order == 13:
            assert weight == 2 and excess == 2
    for gap in sorted(set(k[0] for k in counts)):
        print(gap, *(counts[gap, i] for i in range(4)))
    print(triangles)


if __name__ == '__main__':
    verify()

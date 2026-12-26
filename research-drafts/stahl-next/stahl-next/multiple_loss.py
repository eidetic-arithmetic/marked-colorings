"""Capacity and pair checks for Multiple-Loss.md, with no marked all-point price."""

from functools import cache
from itertools import combinations_with_replacement
from math import comb

from four import capacity, costs, lower, pieces
from radius_core import separated


@cache
def independent(n, types):
    stars = tuple(sorted(s for t in types for s in pieces(t, 3 if t == 5 else t)))
    return lower(n, stars)


def whole_ground(n, w, a, loss, types):
    """Both tests on the same list. Extras only in the size test."""
    demand = comb(n, 4) + w * comb(n - 1, 3)
    if sum(capacity(n, t) for t in types) + loss < demand:
        return False
    extra = sum(costs(n)[t] for t in types if t != 5)
    return independent(n, types) <= extra + loss


def first_profiles(n, w, a, loss):
    if n < 13:
        yield ()
        return
    # Use the true number of positive marks. A chosen point is never marked.
    supports = range(1, min(w, n) + 1) if w else (0,)
    if all(separated(n, w, z, a - 6, loss) for z in supports):
        return
    for types in combinations_with_replacement(range(6), n - a + w):
        if whole_ground(n, w, a, loss, types):
            yield types


def hm_margin(k, a, n):
    hm = comb(n - 1, k - 1) - comb(n - k - 1, k - 1) + 1
    return comb(n, k) - (n - a) * hm - comb(a, k)


def tail(k, a, start, bonus=0):
    row = [hm_margin(k, a, n) + bonus for n in range(start, start + k + 1)]
    while row:
        assert row[0] >= 0
        row = [y - x for x, y in zip(row, row[1:])]


def possible(a, loss, first=9):
    tail(4, a, 37, comb(a, 4) - loss - 1)
    for n in range(max(a + 1, first), 37):
        step = comb(n - 5, 3) - 1
        assert step > 0
        max_w = (loss - comb(a, 4) - hm_margin(4, a, n)) // step
        for w in range(max_w + 1):
            count = n - a + w
            h = min((t.count(4) for t in first_profiles(n, w, a, loss)), default=None)
            if h is not None:
                yield n, w, count, h


def verify():
    # At a fixed n, increasing a never decreases the HM margin while
    # C(a,k-1) <= H_n. Otherwise use concavity between the initial a and n.
    for k, a, start in ((3, 6, 6), (4, 12, 37), (5, 23, 55),
                        (6, 41, 216), (7, 67, 343), (8, 102, 512),
                        (9, 149, 729), (10, 208, 1000)):
        tail(k, a, start)
        assert all(hm_margin(k, a, n) >= 0 for n in range(a, start))
        print('rank, first a checked', k, a)
    for a in (9, 10, 11):
        rows = list(possible(a, comb(a, 4) - 1))
        print('a, (n, W, colors, minimum HM)', a, rows)
        if a >= 10:
            assert not rows
        else:
            assert all(12 <= n <= 16 and w <= 1 for n, w, _, _ in rows)
    for m in range(10, 17):
        K = 3 * comb(m - 3, 2) + m - 3
        for w in (0, 1):
            room = 125 + 17 - m + (m - 9 + w) * K - comb(m, 4) - w * comb(m - 1, 3)
            if m <= 13 or w:
                assert room < 0
            else:
                assert room < min(comb(m - 7, 2), 9 * (m - 10))
                print('three-pair case', m, room)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    verify()

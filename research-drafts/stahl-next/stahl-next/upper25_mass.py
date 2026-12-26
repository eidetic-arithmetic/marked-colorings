"""Projected conflict budgets after erasing ordinary Hilton–Milner centers."""
from functools import cache
from math import comb

from exterior_links import link
from exterior_spectrum import shadow, variance
from five import caps
from upper25_cores import star
from upper25_tradeoff import bound


@cache
def spectral(m, d):
    """The Exterior-Spectrum recurrence, jumping over forbidden degree intervals."""
    if m == 10:
        return 126
    previous = spectral(m - 1, d)
    top = link(m, d)
    upper = min(star(m), m * top // 5, m * previous // (m - 5))
    for f in range(upper, -1, -1):
        lo = max(0, f - previous)
        hi = min(top, f)
        while m * hi >= 5 * f:
            new = star(m) - shadow(f - hi, m - 6, 4)
            if hi <= new:
                if variance(m, f, lo, hi):
                    return f
                break
            hi = new
    raise AssertionError("Zero always passes")


@cache
def capacity(m, d):
    """One original non-HM class after restriction to m points."""
    table = caps(m)
    if not d:
        return table[4]
    possible = [table[0]]
    for t, limit in enumerate((0, 35, 15, 5, 1)):
        if d <= limit:
            forced = star(m) - comb(m - 1 - t, 4)
            possible.append(min(table[t], forced + bound(m, t, d)))
    return min(max(possible), spectral(m, d))


@cache
def total(m, count, required):
    """Maximum capacity for count classes with at least required deletions."""
    if not count:
        return 0 if not required else -10**8
    return max(capacity(m, d) + total(m, count - 1, required - d)
               for d in range(min(70, required) + 1))


def budget(m, weight, h, triple=False):
    count = m - 9 + weight - h
    loss = 25 - m
    if triple and m > 12:
        m -= 1
        weight -= 1
        h -= 3
        loss += 3
    target = comb(m, 5) + weight * star(m) - loss - h * caps(m)[5]
    lo, hi = -1, 70 * count + 1
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if total(m, count, mid) >= target:
            lo = mid
        else:
            hi = mid
    return lo


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    columns = [(8, 3), (9, 6), (10, 9)]
    rows = []
    for m in range(12, 26):
        values = [capacity(m, d) for d in range(71)]
        assert values == sorted(values, reverse=True)
        row = [max(budget(m, weight, h) for h in range(limit + 1))
               for weight, limit in columns]
        row.extend(max(budget(m, weight, h, True) for h in range(3, limit + 1))
                   for weight, limit in ((7, 3), (8, 6), (9, 7)))
        print(m, *row)
        rows.append(row)
    best = list(map(max, zip(*rows)))
    print("Upper bounds", best)
    assert best == [121, 111, 106, 106, 76, 38]


if __name__ == '__main__':
    verify()

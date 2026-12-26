"""Splitting exterior rank at a maximum-degree point. See Upper-25-Balance.md."""
from functools import cache
from math import comb

from exterior_links import link
from exterior_spectrum import shadow, variance
from five import caps
from upper25_cores import star
from upper25_mass import spectral
from upper25_tradeoff import bound, extension


@cache
def split(m, d, dimension):
    """Four-sets on dimension + m - 9 points, after dropping at most d witnesses."""
    points = dimension + m - 9
    u = comb(dimension, 4) - d
    ceiling = comb(points - 1, 3) - comb(m - 7, 3)
    best = 0
    for r in range(min(u, comb(dimension - 1, 4)) + 1):
        s = min(u - r, comb(dimension - 1, 3))
        degree = min(ceiling, extension(m, dimension - 4, s))
        size = min(points * degree // 4, degree + extension(m, dimension - 5, r))
        best = max(best, size)
    return d + best


@cache
def no_pair(m, d):
    """Spectral cap when the restriction contains no pair transversal of F."""
    if m == 10:
        return 126
    top = min(link(m, d), split(m, d, 8))
    previous = no_pair(m - 1, d)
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
    table = caps(m)
    if not d:
        return table[4]
    possibilities = [min(table[0], no_pair(m, d))]
    for t, limit in enumerate((0, 35, 15, 5, 1)):
        if d <= limit:
            extra = bound(m, t, d)
            if t == 1:
                extra = min(extra, 2 * split(m, d, 7))
            forced = star(m) - comb(m - 1 - t, 4)
            possibilities.append(min(table[t], forced + extra))
    return min(spectral(m, d), max(possibilities))


@cache
def total(m, count, required):
    if not count:
        return 0 if not required else -10**8
    return max(capacity(m, d) + total(m, count - 1, required - d)
               for d in range(min(70, required) + 1))


def budget(m, weight, h):
    count = m - 9 + weight - h
    target = comb(m, 5) + weight * star(m) - (25 - m) - h * caps(m)[5]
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
        raise RuntimeError("Assertions required")
    rows = []
    for m in range(13, 26):
        values = [capacity(m, d) for d in range(71)]
        assert values == sorted(values, reverse=True)
        row = [max(budget(m, weight, h) for h in range(limit + 1))
               for weight, limit in ((7, 0), (8, 5), (9, 6), (10, 9))]
        print(m, *row)
        rows.append(row)
    print("Maxima", *map(max, zip(*rows)))
    assert list(map(max, zip(*rows))) == [120, 121, 95, 87]


if __name__ == '__main__':
    verify()

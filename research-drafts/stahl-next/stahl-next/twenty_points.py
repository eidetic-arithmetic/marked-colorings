"""Exact arithmetic for Twenty-Points.md. No external packages required."""
from fractions import Fraction as F
from math import comb


def compositions(n, parts):
    if parts == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for rest in compositions(n - i, parts - 1):
            yield (i,) + rest


def score(counts):
    # Coefficients 0,1,2,3 in units of 1/5. Count ten-sets by their
    # coefficient sum and evaluate the doubled centered sum t.
    total = sum(i * c for i, c in enumerate(counts))
    value = mass = 0
    for ks in compositions(10, 4):
        t, mult = -total, 1
        for i, (n, k) in enumerate(zip(counts, ks)):
            t += 2 * i * k
            mult *= comb(n, k)
        value += mult * (10 * abs(t) - t * t)
        mass += mult
    assert mass == comb(20, 10)
    return value


def rounding():
    all_rows = rows = best = 0
    for counts in compositions(20, 4):
        all_rows += 1
        total = sum(i * c for i, c in enumerate(counts))
        # |i/5 - total/100| <= 57/200 + 1/5 for every occupied i.
        if any(c and 2 * abs(20 * i - total) > 97
               for i, c in enumerate(counts)):
            continue
        rows += 1
        best = max(best, score(counts))
    print("histograms, kept, best numerator:", all_rows, rows, best)
    assert (all_rows, rows, best) == (1771, 1689, 3267264)
    maximum = F(best, 25 * comb(20, 10))
    error = F(20**2, 19 * 300)
    assert maximum + error < F(78, 100)


def q(n, m, j, i):
    return F(sum((-1)**s * comb(j, s) * comb(m - j, i - s)
                 * comb(n - m - j, i - s) for s in range(min(j, i) + 1)),
             comb(m, i) * comb(n - m, i))


def distances():
    coeff = (F(80, 17), 0, 0, F(3150, 17), 90, 1560, 960, 3960, 2340, 2340)
    values = [sum(c * q(19, 9, j, i) for j, c in enumerate(coeff))
              for i in range(10)]
    print("distance kernel:", *values)
    assert values == [11440, *range(1, 9), -1421]
    for j in range(1, 11, 2):
        a, b, c = [(1 - q(20, 10, j, i)) / 2 for i in (1, 2, 3)]
        print("level", j, a, b, c, (19*a + 8*b + 7*c)/18)


if __name__ == "__main__":
    rounding()
    distances()

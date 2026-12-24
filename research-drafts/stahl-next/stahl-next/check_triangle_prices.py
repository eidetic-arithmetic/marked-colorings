"""Compare triangle_prices.py to direct subgraph counts."""
from itertools import combinations
from math import comb as C
from pathlib import Path
from random import Random

from thirtysix import S
from triangle_prices import fourth, fifth10, lower


def counts(m, edges):
    # Test the binomial layers directly on small grounds, and count increasing
    # independent sequences on larger grounds by maintaining a candidate mask.
    adjacent = [0]*m
    for x, y in edges:
        adjacent[x] |= 1 << y
        adjacent[y] |= 1 << x
    t = sum((adjacent[x] & adjacent[y]).bit_count() for x, y in edges)//3
    degrees = tuple(a.bit_count() for a in adjacent)

    def independent(left, k):
        if k == 1:
            return left.bit_count()
        s = 0
        while left.bit_count() >= k:
            x = left & -left
            left ^= x
            s += independent(left & ~adjacent[x.bit_length()-1], k-1)
        return s

    def number(k):
        if m <= 6:
            return sum(all((i, j) not in edges for i, j in combinations(subset, 2))
                       for subset in combinations(range(m), k))
        return independent((1 << m)-1, k)
    return len(edges), t, degrees, number(4), number(5)


def small():
    total = 0
    for m in range(1, 7):
        possible = list(combinations(range(m), 2))
        for mask in range(1 << len(possible)):
            edges = {edge for i, edge in enumerate(possible) if (mask >> i) & 1}
            e, t, degrees, i4, i5 = counts(m, edges)
            for u in range(5):
                for v in (0, 1, 2, 4):
                    assert fourth(m, u, v) <= i4+u*e+v*t
                    assert sum(fifth10(m, d, u, v) for d in degrees) <= (
                        10*i5+2*(3*u+(m-3)*v)*t)
            total += 1
    return total


def large():
    rng = Random(34)
    total = 0
    for line in Path(__file__).with_name('thirtyfour.txt').read_text().splitlines():
        z, d, case, lo, hi, *row = map(int, line.split())
        m = 34-z
        mix = tuple(zip(row[27::3], row[28::3], row[29::3]))
        edge, shortage, triangle = row[6], (z-d)*row[7], row[25]
        bound = lower(m, S, edge, shortage, triangle, mix)
        possible = list(combinations(range(m), 2))
        for target in (lo, (lo+hi)//2, hi):
            e, t, degrees, i4, i5 = counts(m, set(rng.sample(possible, target)))
            for u, v, _ in mix:
                assert fourth(m, u, v) <= i4+u*e+v*t
                assert sum(fifth10(m, k, u, v) for k in degrees) <= (
                    10*i5+2*(3*u+(m-3)*v)*t)
            b = sum(max(0, 4-k) for k in degrees)
            assert bound <= S*i5+edge*e-shortage*b+triangle*t
            total += 1
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print('Small labelled graphs', small())
    print('Sampled graphs', large())

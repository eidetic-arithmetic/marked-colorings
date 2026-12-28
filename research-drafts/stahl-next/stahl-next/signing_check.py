#!/usr/bin/env python3
"""Integer checks of the slice fourth moment and near-parity routing."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random


def middle_masks(m):
    return [sum(1 << i for i in row) for row in combinations(range(2 * m), m)]


def verify_moments(m, rng):
    n = 2 * m
    layer = middle_masks(m)
    for _ in range(20):
        coeff = [rng.randint(-7, 7) for _ in range(n - 1)]
        coeff.append(-sum(coeff))
        second = sum(value**2 for value in coeff)
        fourth = sum(value**4 for value in coeff)
        actual = sum(
            (2 * sum(coeff[i] for i in range(n) if row >> i & 1)) ** 4 for row in layer
        )
        assert actual * (n - 1) * (n - 3) == len(layer) * (
            3 * n * (n - 2) * second**2 - 2 * n * n * fourth
        )


def perfect_matchings(indices):
    if not indices:
        yield ()
        return
    a, *others = indices
    for position, b in enumerate(others):
        for matching in perfect_matchings(others[:position] + others[position + 1 :]):
            yield ((a, b),) + matching


def central_edges(m, a):
    A = (1 << a) - 1
    q = a // 2
    U = {x for x in middle_masks(m) if (x & A).bit_count() in (q, q + 1)}
    groups = [set(), set(), set()]
    for x in U:
        for i in range(2 * m):
            if not x >> i & 1:
                continue
            for j in range(2 * m):
                if x >> j & 1:
                    continue
                y = x ^ (1 << i) ^ (1 << j)
                if y in U:
                    groups[int(i >= a) + int(j >= a)].add((x, y))
    return U, groups


def verify_geodesic_averaging(m, a):
    counts = [Counter(), Counter(), Counter()]
    U, groups = central_edges(m, a)
    for i in range(a):
        for j in range(a, 2 * m):
            lefts = tuple(k for k in range(a) if k != i)
            rights = tuple(k for k in range(a, 2 * m) if k != j)
            for left, right in product(
                perfect_matchings(lefts), perfect_matchings(rights)
            ):
                matching = ((i, j),) + left + right
                for transversal in product(*matching):
                    x = sum(1 << k for k in transversal)
                    for b, c in matching:
                        y = x ^ (1 << b) ^ (1 << c)
                        counts[int(b >= a) + int(c >= a)][x, y] += 1
    for actual, expected in zip(counts, groups):
        assert set(actual) == expected
        assert len(set(actual.values())) <= 1
    p, q = (2 * m - a) // 2, a // 2
    assert [len(g) for g in groups] == [
        len(U) * v for v in (q * (q + 1), (q + 1) * (p + 1), p * (p + 1))
    ]
    assert 4 * a * len(U) ** 2 >= comb(2 * m, m) ** 2

    routed = [Counter(), Counter()]
    for x, y in groups[0]:
        changed = x ^ y
        upper = (x & ((1 << a) - 1)).bit_count() == q + 1
        first_A = (x if upper else y) & changed
        for j in range(a, 2 * m):
            if bool(x >> j & 1) != upper:
                z = x ^ first_A ^ (1 << j)
                routed[0][x, z] += 1
                routed[1][z, y] += 1
    for actual in routed:
        if groups[0]:
            assert set(actual) == groups[1]
            assert len(set(actual.values())) == 1


def main():
    rng = Random(734)
    for m in range(3, 8):
        verify_moments(m, rng)
    print("100 exact fourth-moment checks on the middle slices m=3 through 7.")
    for m in range(3, 7):
        for a in range(1, m + 1, 2):
            verify_geodesic_averaging(m, a)
            print(
                f"m={m} a={a}: matching marginals and both routed central cross swaps verified."
            )


if __name__ == "__main__":
    main()

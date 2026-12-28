"""Replay the incidence decompositions of Four-Site-Laws.md with rational arithmetic."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations

import sympy as sp


def reindex(mask, permutation):
    return sum(1 << permutation[i] for i in range(4) if mask & (1 << i))


def affine_vertices():
    for support_size in range(1, 5):
        for support in combinations(range(1, 16), support_size):
            coefficients = sp.Matrix([[int(bool(mask & (1 << i))) for mask in support] for i in range(4)])
            try:
                solution, free = coefficients.gauss_jordan_solve(sp.ones(4, 1))
            except ValueError:
                continue
            if len(free) or min(solution) <= 0:
                continue
            yield tuple(zip(support, map(Fraction, solution)))


def read_row(row):
    entries = [entry.split(':') for entry in row.split()]
    return tuple((int(mask), Fraction(weight)) for mask, weight in entries)


def read_distribution(row):
    entries = [entry.split(':') for entry in row.split()]
    return tuple((word, Fraction(weight)) for word, weight in entries)


certificates = {
    '1:1 2:1 4:1 8:1': '0123:1',
    '1:1 2:1 12:1': '0122:1',
    '1:1 14:1': '0111:1',
    '3:1 12:1': '0011:1',
    '15:1': '0000:1',
    '1:1/2 6:1/2 10:1/2 13:1/2': '0100:1/4 0101:1/4 0110:1/4 0111:1/4',
    '1:1 6:1/2 10:1/2 12:1/2': '0111:1/4 0112:1/4 0121:1/4 0122:1/4',
    '3:1/2 13:1/2 14:1/2': '0000:1/2 0122:1/2',
    '3:1/3 5:1/3 9:1/3 14:2/3': '0001:1/6 0010:1/6 0100:1/6 0111:1/2',
    '7:1/3 11:1/3 13:1/3 14:1/3': '0000:1/3 0001:1/6 0010:1/6 0100:1/6 0111:1/6',
}
certificates = {read_row(row): read_distribution(distribution) for row, distribution in certificates.items()}
canonical = Counter(min(tuple(sorted((reindex(mask, perm), weight) for mask, weight in vertex))
                        for perm in permutations(range(4))) for vertex in affine_vertices())
assert set(canonical) == set(certificates)
for vertex, distribution in certificates.items():
    assert all(len(word) == 4 and weight > 0 for word, weight in distribution)
    assert sum(weight for _, weight in distribution) == 1
    for i, j in combinations(range(4), 2):
        target = sum(weight for mask, weight in vertex if mask & (1 << i) and mask & (1 << j))
        actual = sum(weight for word, weight in distribution if word[i] == word[j])
        assert target == actual
print(f'{len(canonical)} exact incidence orbits across {sum(canonical.values())} vertices')

"""Exact level-count relaxation for two missing names at rank five.

Run python3 -B support_loss.py.  See Star-Quotient.md, 'A support
threshold for the second saving'.  Only the standard library is used.
"""

from collections import Counter
from itertools import product
from math import comb


def support_excesses(room, least=1):
    """Partitions of every integer <= room, with nondecreasing parts."""
    yield ()
    for first in range(least, room + 1):
        for tail in support_excesses(room - first, first):
            yield (first,) + tail


def missed_levels(size):
    """Vertices of the box from complementarity and uniform EKR."""
    for choices in product((0, 1), repeat=(size - 1) // 2):
        counts = [1] + [0] * size
        for level, upper in enumerate(choices, 1):
            counts[level] = comb(size - 1 + upper, level)
            counts[size - level] = comb(size, level) - counts[level]
        if size % 2 == 0:
            counts[size // 2] = comb(size, size // 2) // 2
        yield tuple(counts)


def losses(unused, factors):
    counts = [comb(unused, j) for j in range(6)]
    for factor in factors:
        counts = [
            sum(counts[i - j] * factor[j] for j in range(min(i + 1, len(factor))))
            for i in range(6)
        ]
    return counts[5]


def main():
    minima = {}
    low = Counter()
    profiles = vertices = 0
    for parts in support_excesses(10):
        profiles += 1
        for factors in product(*(missed_levels(a + 1) for a in parts)):
            vertices += 1
            value = losses(10 - sum(parts), factors)
            count = len(parts)
            minima[count] = min(value, minima.get(count, value))
            if value < 252:
                low[parts, factors, value] += 1
    print(f"{profiles} support profiles, {vertices} box vertices")
    print("Minimum by number of supports of size at least two:")
    print([minima[i] for i in range(11)])
    print("Below 252:", low)
    assert minima == {i: 243 if i == 5 else 252 for i in range(11)}
    assert low == Counter({((2,) * 5, ((1, 3, 0, 0),) * 5, 243): 1})


if __name__ == "__main__":
    main()

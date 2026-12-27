"""Integer replay for Tree-Radius-Signs.md."""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import factorial, prod

from tree_radius_orders import matchings, tail_sum


@lru_cache(None)
def polynomial_determinant(rows):
    """Coefficients in ascending degree for a matrix of linear polynomials."""
    if not rows:
        return (1,)
    values = [0]*(len(rows)+1)
    for j, (a, b) in enumerate(rows[0]):
        if a == b == 0:
            continue
        minor = tuple(row[:j] + row[j+1:] for row in rows[1:])
        sign = (-1)**j
        for i, x in enumerate(polynomial_determinant(minor)):
            values[i] += sign*a*x
            values[i+1] += sign*b*x
    return tuple(values)


def normalize(heads):
    # Retain pair 0 and equality of all other letters.
    ids = {0: 0}
    return tuple(ids.setdefault(x, len(ids)) for x in heads)


@lru_cache(None)
def integrated(heads):
    k = len(heads)

    def polynomial(add):
        return polynomial_determinant(tuple(tuple(
            ((x == y) - (2*k+1)*(x == 0) + add,
             2*(k-i) if i == j else 2*(i < j))
            for j, y in enumerate(heads)) for i, x in enumerate(heads)))

    p = polynomial(0)
    plus = polynomial(1)
    den = factorial(2*k+2)
    value = 0
    for s in range(k+1):
        coefficient = (
            p[s]*(den//factorial(k+s+1))
            + 2*k*(plus[s]-p[s])*(den//factorial(k+s+2)))
        value += (-1)**s * factorial(s) * coefficient
    value *= factorial(2*k)
    assert value % den == 0
    return value//den


@lru_cache(None)
def choices(k):
    terms = []
    for labels in combinations_with_replacement(range(2*k+2), k):
        counts = Counter(labels).values()
        weight = prod(prod(range(1, 2*s, 2)) for s in counts)
        divisor = prod(factorial(s) for s in counts)
        terms.append((labels, weight, divisor))
    return terms


def degree(word):
    k = len(word)//2 - 1
    total = 0
    for labels, weight, divisor in choices(k):
        value = integrated(normalize(word[p] for p in labels))
        assert value % divisor == 0
        total += value//divisor * weight
    return total


if __name__ == "__main__":
    for k in range(1, 5):
        if k <= 3:
            for h in product(range(k+1), repeat=k):
                assert tail_sum(h) == integrated(normalize(h))
        values = [degree(word) for word in matchings(k+1)]
        print(k+1, len(values), min(values), max(values), flush=True)
        assert all((-1)**k * v > 0 for v in values)
        assert sum(values) == (-1)**k * len(values) * factorial(2*k)

    for word, goal in [("001122334455", -12023808),
                       ("012345012345", 504192),
                       ("012345543210", -43008)]:
        value = degree(tuple(map(int, word)))
        print(word, value)
        assert value == goal

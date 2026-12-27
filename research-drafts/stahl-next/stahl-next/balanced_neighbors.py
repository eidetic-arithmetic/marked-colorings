"""Closed neighborhoods for One-Crossing.md."""
from itertools import combinations, product


def neighborhoods(m):
    # Represent a complementary pair by its member avoiding the last point.
    points = set(range(2*m-1))
    x = frozenset(range(m))
    y = frozenset({0} | (points - x))
    vertices = [frozenset(v) for v in combinations(sorted(points), m)]
    closed = {v: sum(1 << i for i, w in enumerate(vertices)
                     if len(v & w) in (m, m-1, 1))
              for v in vertices}
    return x, y, closed


def stars(x, y, closed):
    added = sorted(y - {0})
    for removed in product(sorted(x), repeat=len(added)):
        covered = closed[x]
        for a, b in zip(removed, added):
            covered |= closed[(x - {a}) | {b}]
        yield covered


def main():
    x, y, closed = neighborhoods(4)
    first = closed[x] | closed[y]
    print('rank four', first.bit_count(),
          min((first | hits).bit_count() for z, hits in closed.items()
              if z not in (x, y)))
    x, y, closed = neighborhoods(5)
    p, q = list(stars(x, y, closed)), list(stars(y, x, closed))
    scores = [(a | b).bit_count() for a, b in product(p, q)]
    print('rank five', len(scores), min(scores), scores.count(min(scores)))


if __name__ == '__main__':
    main()

"""Local coefficients in Interlace-Winding.md, in units of 1/41580."""
from itertools import combinations, product


def coefficient(edges):
    """Return the size of a smallest set missed by the shadow, and score."""
    points = set(range(7))
    shadow = []
    score = 0  # scaled here by 83160
    for triple in combinations(range(7), 3):
        degree = sum(pair in edges for pair in combinations(triple, 2))
        if degree % 2:
            shadow.append(points.difference(triple))
            score += 18
        elif degree == 2:
            score += 4
    for four in combinations(range(7), 4):
        for i in (1, 2, 3):
            side = {four[0], four[i]}
            degree = sum((min(a, b), max(a, b)) in edges
                         for a in side for b in set(four) - side)
            score += 12 if degree % 2 else degree
    size = next(i for i in range(1, 6)
                if any(all(not set(xs) <= face for face in shadow)
                       for xs in combinations(range(7), i)))
    assert score % 2 == 0
    return size, score // 2


def main():
    best = {}
    for left in (1, 2, 3):
        pairs = list(product(range(left), range(left, 6)))
        for mask in range(1, 1 << len(pairs)):
            edges = {pair for i, pair in enumerate(pairs) if mask & (1 << i)}
            size, score = coefficient(edges)
            best[size] = max(score, best.get(size, 0))
    print(sorted(best.items()))
    assert best == {1: 405, 2: 491, 3: 558}


if __name__ == '__main__':
    main()

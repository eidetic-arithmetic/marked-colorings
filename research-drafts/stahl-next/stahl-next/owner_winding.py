"""Finite checks for Owner-Winding.md. Run with python3 -B owner_winding.py."""

from fractions import Fraction
from itertools import combinations, product


# Order the four bit pairs cyclically. Bits here denote signs.
CIRCLE = [(1, 1), (-1, 1), (-1, -1), (1, -1)]


def turn(a, b, other):
    d = (b-a) % 4
    if d == 2:
        return 2*CIRCLE[a][0]*other
    return -1 if d == 3 else d


def check_angles():
    total = wind = 0
    for points in product(range(4), repeat=4):
        edges = list(zip(points, points[1:]+points[:1]))
        moves = [{k for k in (0, 1) if CIRCLE[a][k] != CIRCLE[b][k]}
                 for a, b in edges]
        for horizontal, vertical, first, second in product((-1, 1), repeat=4):
            # -1 means the partner bit is the other square direction.
            signs = (first, second, first*horizontal, second*vertical)
            angles = [turn(a, b, s) for (a, b), s in zip(edges, signs)]
            for (a, b), s, w in zip(edges, signs, angles):
                assert turn(b, a, s) == -w
                assert turn((a+2) % 4, (b+2) % 4, -s) == w
            total += 1
            assert sum(angles) % 4 == 0
            if not sum(angles):
                continue
            wind += 1
            both = [i for i in range(4) if len(moves[i]) == 2]
            if not both:
                assert len(set(angles)) == 1 and abs(angles[0]) == 1
                for i in range(4):
                    assert len(moves[i] | moves[i-1]) == 2
                    assert (points[i] - points[i-2]) % 4 == 2
            else:
                for i in both:
                    if not moves[i-1] and not moves[(i+1) % 4]:
                        assert i-2 in both or i+2 in both
                        assert (horizontal, vertical)[i % 2] == -1
    print("angle patterns, nonzero windings", total, wind)


def derivative(a, i):
    return [(x-a[k ^ (1 << i)])*Fraction(1, 2) for k, x in enumerate(a)]


def check_corner():
    for m in range(2, 7):
        for i, j in combinations(range(m), 2):
            for corner in range(4):
                a = []
                h = []
                for x in range(1 << m):
                    p, q = (x >> i) & 1, (x >> j) & 1
                    a.append((-1)**(p+q))
                    h.append(a[-1] if p+2*q == corner else 0)
                assert a == [4*t for t in derivative(derivative(h, i), j)]
                v = [((x+1)**3 + 13*x) % 37 - 17 for x in range(1 << m)]
                g = [abs(t) for t in derivative(v, j)]
                assert all(g[x] == g[x ^ (1 << j)] for x in range(1 << m))
                assert (sum(abs(t)*u for t, u in zip(derivative(h, j), g))
                        <= sum(abs(t)*u for t, u in zip(h, g)))
    print("corner projection and extra derivative passed")


if __name__ == "__main__":
    check_angles()
    check_corner()

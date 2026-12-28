"""Exact covering on the six-point support, then check the lift hypotheses."""

from collections import Counter
from itertools import combinations, product


def check_base():
    rows = ["", "03", "13", "04", "14", "24", "34", "035", "125", "025"]
    weights = [0, 1, 1, 1, 1, 1, 1, 1, 2, 1]
    vertices = range(1, len(rows))
    edges = {str(i)+str(j) for i, j in combinations(vertices, 2)
             if not set(rows[i]) & set(rows[j])}
    # Units of one half.
    w = Counter("14 18 23 25 29 38 47 49 57 69 68 68".split())
    assert set(w) <= edges and sum(w.values()) == 12
    for i in vertices:
        assert sum(q for edge, q in w.items() if str(i) in edge) >= 2*weights[i]
    for bits in product([0, 1], repeat=9):
        J = {str(i) for i in vertices if bits[i-1]}
        score = sum(weights[int(i)] for i in J) - sum(q for e, q in w.items()
                                                    if set(e) <= J)
        assert score <= 4
    dual = "13456 12367 2458 2478 13679 4589 2789 5789".split()
    used = {e for e in edges if "8" in e}
    lower = 2*weights[8]
    for subset in dual:
        inside = {e for e in edges if set(e) <= set(subset)}
        assert not used & inside
        used |= inside
        increment = sum(weights[int(i)] for i in subset)-4
        assert increment == 1
        lower += increment
    assert lower == sum(w.values())
    print("subsets=512 W=6 H=2 extra=2")
    return {sum(1 << int(p) for p in rows[i]): weights[i] for i in vertices}


def lifts(rank):
    q = check_base()
    x, y = 1 << 2, 1 << 3
    for k in range(2, rank+1):
        n = 2*k+2
        full = (1 << n)-1
        assert all(v.bit_count() in (k, k+1) and (full ^ v) not in q for v in q)
        assert sum(q.values()) == 4*k+2
        assert all(sum(c for v, c in q.items() if (v >> i) & 1) == 2*k
                   for i in range(n))
        assert not any(v & x and v & y for v in q)
        uncovered = [v for v in q if not v & (x | y)]
        assert sum(q[v] for v in uncovered) == 2
        assert all(a & v != a for v in uncovered for a in q if a != v)
        assert all(a | b != full for a, b in combinations(uncovered, 2))
        X, Y = 1 << n, 1 << (n+1)
        new = Counter()
        for v, c in q.items():
            if v & x:
                new[v | X] += c
            elif v & y:
                new[v | Y] += c
            else:
                new[v | X] += c
                new[v | Y] += c
                new[full ^ v] += c
        x, y, q = X, Y, new
    print(f"lift hypotheses verified through k={rank}")


if __name__ == "__main__":
    lifts(100)

"""Optional check of the last row-cone cancellations in Sixteen.md."""
from collections import Counter
from itertools import combinations, permutations

P = frozenset(range(11))
ROWS = (frozenset((0, 1, 2, 10)), frozenset((3, 4, 5, 10)),
        frozenset((6, 7, 8, 9)))


def signs(a, b):
    # The starting points are private to the same row. Each is a tip
    # of both other rows. No other tip can matter above this face.
    for i, row in enumerate(ROWS, 1):
        if not b & row and len(a - row) <= 1:
            yield i
        if not a & row and len(b - row) <= 1:
            yield -i


def vertex(a, b):
    allowed = list(signs(a, b))
    assert len(a | b) >= 3 and all(-i not in allowed for i in allowed)
    return next(iter(allowed), None)


def projected_paths(x, y, d, f):
    """Paths from the clear (3,2) face to the ++ edge at (x,y)."""
    if vertex(d, f):
        return 0
    extra = (d - {x}) | (f - {y})
    n = 0
    for u, v, _ in permutations(extra):
        # Read the two cone apices in ascending order of face size.
        a = {x, u} & d
        b = {y, u} & f
        i = vertex(a, b)
        j = vertex(a | ({v} & d), b | ({v} & f))
        if {i, j} == {1, 2}:
            n += 1
    return n


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    counts = Counter()
    for x, y in permutations(ROWS[2], 2):
        for extra in combinations(P - {x, y}, 2):
            d = frozenset((x, *extra))
            for c, t in combinations(P - d - {y}, 2):
                e = frozenset((y, c, t))
                if vertex(d, e):
                    continue
                counts["clear"] += 1
                p = projected_paths(x, y, d, {y, c})
                q = projected_paths(x, y, d, {y, t})
                counts["odd_before_tip_test"] += (p + q) % 2
                if any({c, t} <= row for row in ROWS[:2]):
                    counts["tip_test"] += 1
                    counts["nontrivial"] += int(p + q > 0)
                    assert not (p + q) % 2, (x, y, d, e)
    print(dict(counts))


if __name__ == "__main__":
    check()

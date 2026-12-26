"""An incident-palette test on the five-cube. See Upper-25-Two-Columns.md."""
from itertools import combinations

from pysat.solvers import Solver

N = 17
DIRECTIONS = range(5)
VERTICES = range(32)


def upper(row, cap):
    for subset in combinations(row, cap + 1):
        yield [-x for x in subset]


def subset(a, b):
    for i, j in zip(a, b):
        yield [-i, j]


def clauses(case):
    start = {}

    def palette(key):
        first = start.setdefault(key, N * len(start) + 1)
        return range(first, first + N)

    edges = []
    for x in VERTICES:
        own = palette(("own", x))
        yield list(own)
        yield from subset(own, palette(x))
        for i, j in zip(own, palette(x ^ 31)):
            yield [-i, -j]

        # First occurrence in vertex palettes is nondecreasing in name.
        for k in range(1, N):
            yield [-palette(x)[k]] + [palette(y)[k-1] for y in range(x+1)]

        for i in DIRECTIONS:
            y = x ^ (1 << i)
            if y < x:
                continue
            shared = palette(("shared", x, y))
            yield list(shared)
            for z in (x, y):
                yield from subset(shared, palette(z))

            both = palette(("both", x, y))
            for z in (x, y):
                yield from subset(palette(z), both)
            yield from upper(both, 3)
            for u, v in edges:
                if (x ^ 31) in (u, v) or (y ^ 31) in (u, v):
                    other = palette(("both", u, v))
                    for triple in combinations(range(N), 3):
                        yield [-both[j] for j in triple] + [-other[j] for j in triple]
            edges.append((x, y))

        for i, j in combinations(DIRECTIONS, 2):
            if (x >> i) & 1 or (x >> j) & 1:
                continue
            face = palette(("square", x, i, j))
            for z in (x, x | (1 << i), x | (1 << j), x | (1 << i) | (1 << j)):
                yield from subset(palette(z), face)
            yield from upper(face, 3)

    if case == "vertex":
        for k in range(3):
            yield [palette(0)[k]]
    elif case == "edge":
        for x in VERTICES:
            yield from upper(palette(x), 2)
        for k in range(2):
            yield [palette(0)[k]]
            yield [palette(1)[k+1]]
    else:
        assert case == "small"
        for x, y in edges:
            yield from upper(palette(("both", x, y)), 2)


def verify(sequence):
    """Generate a refutation, checking additions in a separate solver."""
    with Solver(name="glucose4", with_proof=True) as solver, Solver(name="m22") as check:
        for count, clause in enumerate(sequence, 1):
            solver.add_clause(clause)
            check.add_clause(clause)
        if solver.solve():
            raise ValueError("satisfiable")
        steps = 0
        for line in solver.get_proof():
            if line.startswith("d"):
                continue
            clause = list(map(int, line.split()))
            assert clause.pop() == 0
            assert not check.propagate(assumptions=[-p for p in clause])[0]
            steps += 1
            if not clause or not check.add_clause(clause, no_return=False):
                return count, steps
    raise ValueError("incomplete refutation")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for case in ("vertex", "edge", "small"):
        print(case, *verify(clauses(case)), flush=True)

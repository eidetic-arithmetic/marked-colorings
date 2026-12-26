"""Five colors with one exceptional face. See Upper-25-Square.md."""
from itertools import combinations

from pysat.solvers import Solver

NAMES = range(5)
EDGES = [(x, x | 1 << i) for x in range(64) for i in range(6) if not x >> i & 1]
SQUARES = [(x, x + (1 << i), x + (1 << j), x + (1 << i) + (1 << j))
           for x in range(64) for i, j in combinations(range(6), 2)
           if not x >> i & 1 and not x >> j & 1]


def var(row, i):
    return 1 + 5*row+i


def edge(x, bit):
    return 64 + EDGES.index(tuple(sorted((x, x ^ (1 << bit)))))


def clauses(small):
    for h, (x, y) in enumerate(EDGES, 64):
        yield [var(h, i) for i in NAMES]
        for i in NAMES:
            yield [-var(h, i), var(x, i)]
            yield [-var(h, i), var(y, i)]
    for h, square in enumerate(SQUARES, 64+len(EDGES)):
        for i in NAMES:
            for x in square:
                yield [-var(x, i), var(h, i)]
        for hits in combinations(NAMES, 5 if square[0] >= 32 else 4):
            yield [-var(h, i) for i in hits]
    for i in NAMES:
        for x in range(32):
            yield [-var(x, i), -var(x ^ 63, i)]
    if small:
        for x in range(64):
            for hits in combinations(NAMES, 3):
                yield [-var(x, i) for i in hits]


def starts():
    for x in (0, 32):
        yield False, [var(edge(x, i), c) for i, c in ((5, 0), (0, 1), (1, 2))] + [
            var(edge(x ^ 63, 5), 3)]
    for x, j in ((0, 1), (32, 1), (0, 5)):
        boundary = (edge(x, 0), edge(x, j), edge(x+1, j), edge(x+(1 << j), 0))
        patterns = [(0, 1, 2, 0), (0, 1, 2, 2)]
        if j == 5:
            patterns.extend([(0, 1, 1, 2), (0, 0, 1, 2)])
        if x == 32:
            patterns.append((0, 1, 2, 3))
        for colors in patterns:
            yield True, [var(h, c) for h, c in zip(boundary, colors)]


def check(small, units):
    with Solver(name='g4', with_proof=True) as solver, Solver(name='m22') as verifier:
        for clause in list(clauses(small)) + [[v] for v in units]:
            solver.add_clause(clause)
            if not verifier.add_clause(clause, no_return=False):
                return 0
        if solver.solve():
            raise ValueError(("SAT", small, units))
        count = 0
        for line in solver.get_proof():
            if line.startswith('d'):
                continue
            clause = list(map(int, line.split()))[:-1]
            if verifier.propagate(assumptions=[-x for x in clause])[0]:
                raise ValueError(("failed addition", line))
            count += 1
            if not clause or not verifier.add_clause(clause, no_return=False):
                return count
    raise ValueError("incomplete proof")


if __name__ == '__main__':
    total = 0
    for small, assumptions in starts():
        number = check(small, assumptions)
        print(small, assumptions, number, flush=True)
        total += number
    print("Checked additions", total)

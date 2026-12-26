"""An antipodal path through dimension eight. Tested with python-sat 1.9.dev27."""
from itertools import combinations

from pysat.solvers import Solver


def clauses(m, names):
    size = 1 << m
    full = size - 1
    bits = [1 << i for i in range(m)]
    limit = (m + 1) // 2

    def var(*key):
        return names.setdefault(key, len(names) + 1)

    def sign(x):
        return var(x) if x < size // 2 else -var(full ^ x)

    def path(x, mask):
        return var(min(x, x ^ mask, full ^ x, full ^ x ^ mask), mask)

    yield [sign(0)]
    for x, y in zip(bits, bits[1:]):
        yield [sign(x), -sign(y)]

    for width in range(1, limit + 1):
        for positions in combinations(bits, width):
            mask = sum(positions)
            for x in range(size // 2):
                if x > min(x ^ mask, full ^ x ^ mask):
                    continue
                r = path(x, mask)
                y = x ^ mask
                yield [-r, sign(x), -sign(y)]
                yield [-r, -sign(x), sign(y)]
                if width == 1:
                    yield [r, -sign(x), -sign(y)]
                    yield [r, sign(x), sign(y)]
                    continue

                if width == 2:
                    u, v = positions
                    # Either some side is monochromatic or a diagonal works.
                    yield [r, path(x ^ u, mask),
                           path(x, u), path(x, v), path(y, u), path(y, v)]

                for step in range(1, min(2, width // 2) + 1):
                    for initial in combinations(positions, step):
                        first = sum(initial)
                        for start in (x, y):
                            yield [r, -path(start, first),
                                   -path(start ^ first, mask ^ first)]

                # Two routes from a common endpoint on disjoint directions.
                if width == limit or (width == limit - 1 and 2 * width == m - 1):
                    for omitted in bits:
                        if not omitted & mask:
                            for start in (x, y):
                                yield [-r, -path(start, full ^ mask ^ omitted)]


def check(m):
    names = {}
    with Solver(name="glucose4", with_proof=True) as solver, Solver(name="m22") as verifier:
        for total, clause in enumerate(clauses(m, names), 1):
            solver.add_clause(clause)
            verifier.add_clause(clause)
        if solver.solve():
            raise ValueError(("satisfying assignment", m))
        additions = 0
        for line in solver.get_proof():
            if line.startswith("d"):
                continue
            row = list(map(int, line.split()))
            if not row or row[-1] != 0:
                raise ValueError(("proof format", m, line))
            clause = row[:-1]
            if verifier.propagate(assumptions=[-x for x in clause])[0]:
                raise ValueError(("propagation failed", m, line))
            additions += 1
            if not clause or not verifier.add_clause(clause, no_return=False):
                print(m, len(names), total, additions, flush=True)
                return
        raise ValueError(("incomplete proof", m))


if __name__ == "__main__":
    print("dimension variables clauses checked-additions", flush=True)
    for dimension in (7, 8):
        check(dimension)

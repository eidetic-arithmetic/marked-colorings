"""Weighted columns at the split edges of the five-cube. See Lower-Split.md."""

from functools import cache
from itertools import combinations, permutations

from pysat.solvers import Solver


MARKS = 15 << 10
WEIGHTS = (2, 1, 1, 1)
NAMES = 3 + sum(WEIGHTS)


def choice(x):
    return sum(1 << (2*i + ((x >> i) & 1)) for i in range(5))


@cache
def subsets(x, t):
    return tuple(map(sum, combinations([1 << i for i in range(14) if x >> i & 1], t)))


def signs(code):
    first = tuple((code >> x) & 1 for x in range(16))
    return first + tuple(1-c for c in reversed(first))


def representatives():
    # Images of the first sixteen vertices under coordinate permutations.
    perms = [[sum(1 << p[j] for j in range(5) if x >> j & 1) for x in range(16)]
             for p in permutations(range(5))]
    seen = set()
    for code in range(1 << 16):
        if code not in seen:
            s = signs(code)
            for row in perms:
                for y in range(32):
                    seen.add(sum(s[x ^ y] << i for i, x in enumerate(row)))
            yield code
    assert len(seen) == 1 << 16


def sites(code):
    s = signs(code)
    result = set()
    for x in range(32):
        for i in range(5):
            y = x ^ (1 << i)
            if x < y and s[x] != s[y]:
                trace = choice(x) & choice(y)
                for j in range(1, 5):
                    for t in subsets(trace, j):
                        for b in subsets(MARKS, 5-j):
                            result.add(t | b)
    return result


@cache
def demand(site):
    return 1 + sum(v for i, v in enumerate(WEIGHTS) if site >> (10+i) & 1)


def clauses(code):
    yield from family_clauses(sites(code))


def family_clauses(family):
    # Two disjoint sites can be trimmed and their names put in consecutive slots.
    _, _, x, y = max((demand(x)+demand(y), max(demand(x), demand(y)), x, y)
                     for x in family for y in family if not x & y)
    fixed = sorted([x, y], key=lambda v: -demand(v))
    order = fixed + sorted(family-set(fixed), key=lambda v: (-demand(v), v))
    n = NAMES
    assert demand(x) + demand(y) <= n
    for i, a in enumerate(order):
        t = demand(a)
        if i < 2:
            start = 0 if i == 0 else demand(order[0])
            for c in range(1, n+1):
                yield [(i*n+c) * (1 if start < c <= start+t else -1)]
        else:
            for missed in combinations(range(1, n+1), n+1-t):
                yield [i*n+c for c in missed]
        for j, b in enumerate(order[:i]):
            if not a & b:
                for c in range(1, n+1):
                    yield [-i*n-c, -j*n-c]


def verify(code, generate=clauses):
    with Solver(name="glucose4", with_proof=True) as solver, Solver(name="m22") as verifier:
        for count, clause in enumerate(generate(code), 1):
            solver.add_clause(clause)
            verifier.add_clause(clause)
        if solver.solve():
            raise ValueError(("satisfying assignment", code))
        steps = 0
        for line in solver.get_proof():
            if line.startswith("d"):
                continue
            row = list(map(int, line.split()))
            if not row or row.pop() != 0:
                raise ValueError(("proof format", code, line))
            if verifier.propagate(assumptions=[-x for x in row])[0]:
                raise ValueError(("propagation failed", code, line))
            steps += 1
            if not row or not verifier.add_clause(row, no_return=False):
                return count, steps
        raise ValueError(("incomplete proof", code))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    reps = list(representatives())
    assert len(reps) == 83
    tests = checks = 0
    print("code clauses checked-additions", flush=True)
    for code in reps:
        count, steps = verify(code)
        print(code, count, steps, flush=True)
        tests += count
        checks += steps
    print("total", len(reps), tests, checks)

"""Singleton centers opposite a deficient four-set. See Five-Lift-Witness.md."""
from itertools import combinations, product

from pysat.solvers import Solver

Q = (1 << 10) - 1
D = 1 << 10
P = D | Q
V = 1 << 11
ROWS = [D | 7, D | 56, 960]
NAMES = range(4)


def points(s):
    while s:
        i = s & -s
        yield i
        s ^= i


def subsets(s, k):
    for c in combinations(points(s), k):
        yield sum(c)


def matchings(s):
    if not s:
        yield []
        return
    i = s & -s
    for j in points(s ^ i):
        for m in matchings(s ^ i ^ j):
            yield [i | j] + m


def admissible(a):
    return all(a & r != r for r in ROWS)


def weight(a):
    return int(bool(a & D))


def representatives(center_v):
    seen = set()
    for t in subsets(P, 3):
        for u in [V] if center_v else points(Q & ~t):
            a, b, c = [(int(bool(u & r)), (t & r).bit_count()) for r in ROWS]
            key = (weight(t), *sorted([a, b]), c)
            if key not in seen:
                seen.add(key)
                yield t, u


def clauses(center_v):
    indices = {}

    def bit(*key):
        return indices.setdefault(key, len(indices) + 1)

    def lower(bits, t, guard=()):
        for c in combinations(bits, len(bits) + 1 - t):
            yield list(c) + list(guard)

    sites = [s for s in subsets(P, 5) if admissible(s)]
    for i, s in enumerate(sites):
        colors = [bit("name", s, k) for k in NAMES]
        yield from lower(colors, 1 + weight(s))
        for a in sites[:i]:
            if not a & s:
                for k in NAMES:
                    yield [-colors[k], -bit("name", a, k)]
        for k in NAMES:
            witness = bit("essential", s, k)
            yield [-witness, colors[k]]
            yield from lower([-c for c in colors], 3 - weight(s), [-witness])
            for j in range(k):
                miss = bit("miss", s, k, j)
                yield [-miss, -colors[k]]
                yield [-miss, -colors[j]]

    # Relabel three names, using two disjoint low sites and a high site.
    a = 1 + 2 + 8 + 64 + 128
    b = Q ^ a
    c = (a ^ 1) | D
    assert {a, b, c} <= set(sites) and not b & (a | c)
    yield [bit("name", a, 0)]
    yield [bit("name", b, 1)]
    yield [bit("name", c, 2)]

    count = 0
    for y in points(P):
        for m in matchings(P ^ y):
            if not all(any(r & e == e for e in m) for r in ROWS):
                continue
            count += 1
            cube = [sum(c) for c in product(*(points(e) for e in m))]
            for k in NAMES:
                if y == D:
                    for j in range(k):
                        yield [bit("miss", s, k, j) for s in cube]
                else:
                    yield [bit("essential", s, k) for s in cube]
    assert count == 1917

    cases = list(representatives(center_v))
    assert len(cases) == (10 if center_v else 25)
    yield [bit("case", t, u) for t, u in cases]
    for t, u in cases:
        guard = [-bit("case", t, u)]
        for e in subsets(P & ~(t | u), 4):
            a = e | u
            if not admissible(a):
                continue
            colors = [bit("name", a, k) for k in NAMES]
            yield from lower(colors, 2 + weight(a) - int(center_v), guard)
    if center_v:
        for e in subsets(P, 4):
            for a in sites:
                if not e & a:
                    for k in NAMES:
                        yield [-bit("name", e | V, k), -bit("name", a, k)]


def verify(center_v):
    with Solver(name="glucose4", with_proof=True) as solver, Solver(name="m22") as verifier:
        for count, clause in enumerate(clauses(center_v), 1):
            solver.add_clause(clause)
            verifier.add_clause(clause)
        if solver.solve():
            raise ValueError(("satisfiable", center_v))
        steps = 0
        for line in solver.get_proof():
            if line.startswith("d"):
                continue
            row = list(map(int, line.split()))
            if not row or row.pop() != 0:
                raise ValueError("proof format")
            if verifier.propagate(assumptions=[-x for x in row])[0]:
                raise ValueError(("propagation failed", center_v, steps))
            steps += 1
            if not row or not verifier.add_clause(row, no_return=False):
                return count, steps
        raise ValueError("incomplete proof")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("center, cases, clauses, checked additions", flush=True)
    for center_v in [False, True]:
        print("v" if center_v else "Q", len(list(representatives(center_v))),
              *verify(center_v), flush=True)

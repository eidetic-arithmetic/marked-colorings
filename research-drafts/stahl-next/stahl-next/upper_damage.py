"""Damaged-side check in Upper-Erasure.md, with independent propagation checks."""

from itertools import combinations, permutations

from pysat.solvers import Solver
from rainbow_damage import check


def patterns():
    edges = [(i, j) for i in range(4) for j in range(13) if j not in (i, i+4)]
    seen = set()
    for e in combinations(edges, 3):
        if e in seen:
            continue
        for p in permutations(range(4)):
            for m in permutations(range(8, 13)):
                rel = p+tuple(x+4 for x in p)+m
                seen.add(tuple(sorted((p[i], rel[j]) for i, j in e)))
        yield e


def mixed_clauses(k):
    """Three matched outside points, no extra pairs, k points in the damaged trace."""
    q = 15+((1 << k)-1)*((1 << 13)-1)
    forbidden = [(1 << (13+i)) | (1 << j) for i in range(3) for j in (i, i+4)]

    def demand(a):
        return 1+(a & (31 << 8)).bit_count()

    masks = [sum(1 << x for x in t) for t in combinations(range(16), 5)]
    sites = [a for a in masks if not (a & 15 and a & 240) and demand(a) <= 4 and a & q != q
             and all(a & b != b for b in forbidden)]
    # Three fixed palettes, the first on a column of the undamaged side B.
    w = next(a for a in sites if demand(a) == 3 and not a & 255)
    i = next(i for i in range(8, 13) if not (w >> i & 1))
    x = 240+(1 << i)
    z = next(a for a in sites if not a & (w | x) and demand(a) == 3)
    fixed = [x, w, z]
    assert set(fixed) <= set(sites) and not x & w
    sites = fixed+sorted(set(sites)-set(fixed), key=lambda a: (-demand(a), a))
    for j, a in enumerate(sites):
        if j < 3:
            names = (range(1, 3), range(3, 6), range(6, 9))[j]
            assert len(names) == demand(a)
            for c in range(1, 10):
                yield [(9*j+c)*(1 if c in names else -1)]
        else:
            for choices in combinations(range(1, 10), 10-demand(a)):
                yield [9*j+c for c in choices]
        for h, b in enumerate(sites[:j]):
            if not a & b:
                for c in range(1, 10):
                    yield [-9*j-c, -9*h-c]


def mixed(k):
    with Solver(name="glucose4", with_proof=True) as s, Solver(name="m22") as v:
        for clause in mixed_clauses(k):
            s.add_clause(clause)
            v.add_clause(clause)
        if s.solve():
            raise ValueError(("SAT", k))
        for line in s.get_proof():
            if line.startswith("d"):
                continue
            clause = list(map(int, line.split()))
            if clause.pop() != 0:
                raise ValueError(line)
            if v.propagate(assumptions=[-x for x in clause])[0]:
                raise ValueError((k, line))
            if not clause or not v.add_clause(clause, no_return=False):
                return
        raise ValueError("incomplete proof")


if __name__ == "__main__":
    for k in range(1, 4):
        mixed(k)
    print("All three mixed traces verified", flush=True)
    rows = list(patterns())
    assert len(rows) == 180
    for e in rows:
        _, size = check(e)
        if size == "SAT":
            raise ValueError(e)
    print("All 180 damaged-side contradictions verified")

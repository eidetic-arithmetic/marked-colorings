"""Overlapping rows on ten points. See Five-Lift.md for the cube reduction."""
from itertools import combinations

from pysat.solvers import Solver

from lower16_split import choice, subsets


X = 15 << 10
CUBE = [choice(i) for i in range(32)]
TRACES = sorted({d for a in CUBE for j in range(1, 5) for d in subsets(a, j)})
SITES = sorted({d | b for d in TRACES for b in subsets(X, 5 - d.bit_count())})
assert len(SITES) == 970


def clauses(z, constant=False, *, double_column=False, triple_entry=False, projection=True):
    """Test ten positive entries or the relaxed eleven-point projection."""
    assert not constant or z == 4 and not triple_entry
    assert not triple_entry or z == 4 and not projection
    low_choice = 3 if z == 4 and not triple_entry else 1
    points_with_excess = {3: 1, 4: 1 if triple_entry else 5}[z]
    x = 1 << 10
    names = range(7 + int(double_column))
    indices = {}

    def bit(*key):
        return indices.setdefault(key, len(indices) + 1)

    def at_least(bits, t, guard=()):
        for c in combinations(bits, len(bits) + 1 - t):
            yield list(c) + list(guard)

    def extra(a):
        return (a & points_with_excess).bit_count() * (2 if triple_entry else 1)

    def demand(s):
        return 1 + (s & X).bit_count() + int(double_column and bool(s & x))

    def palette(a, k):
        return bit("palette", a, k)

    def use(s, k):
        return bit("use", s, k)

    for a in CUBE:
        opposite = 1023 ^ a
        yield from at_least([palette(a, k) for k in range(z)], 1 + extra(a))
        if a < opposite:
            for k in range(z):
                yield [-palette(a, k), -palette(opposite, k)]

    for d in TRACES:
        common = [bit("common", d, k) for k in range(z)]
        for k in range(z):
            for a in CUBE:
                if d & a == d:
                    yield [-common[k], palette(a, k)]
        tight = bit("tight", d)
        yield from at_least(common, 1 + extra(d), [tight])
        if d.bit_count() == 4:
            for j in range(1, 5):
                for e in subsets(d, j):
                    yield [-tight, bit("hit", e)]

    for i, s in enumerate(SITES):
        d = s & 1023
        guard = [-bit("hit", d), -bit("tight", d)]
        # Extra relaxation for the deletion test in Five-Lift-Eleven.md.
        # At z=3 the second endpoint of the first pair may need a witness.
        if projection and z == 3 and not (d & 3):
            guard += [bit("escape", d)]
            for a in CUBE:
                if a & 2 and not a & d:
                    for t in subsets(a, 4):
                        yield [-bit("escape", d), -bit("tight", t)]
        yield from at_least([use(s, k) for k in names], demand(s), guard)
        for t in SITES[:i]:
            if not s & t:
                for k in names:
                    yield [-use(s, k), -use(t, k)]

    if constant:
        # All choices avoiding both doubled points have the same label.
        for i in range(3, 32, 4):
            yield [palette(CUBE[i], z - 1)]
        # A choice with only the first doubled point uses that label.
        a, b = CUBE[2], CUBE[0]
        yield [palette(a, z - 1)]
        yield [palette(a, 0)]
    else:
        # Normalize a change in the last of the unweighted directions.
        a, b = CUBE[low_choice], CUBE[low_choice + 16]
        yield [palette(a, z - 1)]
        yield [palette(b, z - 2)]

    t = a & b
    opposite = 1023 ^ (a | b)
    assert t.bit_count() == opposite.bit_count() == 4
    # Choose an opposite pair of sites with demands 2 or 3 and 4. The trace
    # on the second side must retain all doubled points on that side.
    e = next(e for e in subsets(opposite, 2) if extra(e) == extra(opposite))
    s = t | x
    u = e | (X ^ x)
    assert s in SITES and u in SITES and not s & u
    for k in names:
        yield [use(s, k) * (1 if k < demand(s) else -1)]
        yield [use(u, k) * (1 if demand(s) <= k < demand(s) + demand(u) else -1)]


def verify(z, constant, **options):
    with Solver(name="glucose4", with_proof=True) as solver, Solver(name="m22") as verifier:
        for count, clause in enumerate(clauses(z, constant, **options), 1):
            solver.add_clause(clause)
            verifier.add_clause(clause)
        if solver.solve():
            raise ValueError(("satisfiable", z, constant))
        steps = 0
        for line in solver.get_proof():
            if line.startswith("d"):
                continue
            row = list(map(int, line.split()))
            if not row or row.pop() != 0:
                raise ValueError(("proof format", z, constant))
            if verifier.propagate(assumptions=[-x for x in row])[0]:
                raise ValueError(("propagation failed", z, constant, steps))
            steps += 1
            if not row or not verifier.add_clause(row, no_return=False):
                return count, steps
        raise ValueError(("incomplete proof", z, constant))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    from sys import argv

    cases = [(3, False), (4, False), (4, True)]
    print("empty-core colors, constant low layer, clauses, checked additions", flush=True)
    if argv[1:] == ["--upper"]:
        for case in cases:
            print(*case, "double column", *verify(*case, double_column=True, projection=False), flush=True)
        print(4, False, "triple entry", *verify(4, False, triple_entry=True, projection=False), flush=True)
    elif not argv[1:]:
        for case in cases:
            print(*case, *verify(*case), flush=True)
    else:
        raise SystemExit("Usage: Five-Lift.py [--upper]")

"""Safe names for two marks of weights h and 6-h. Requires python-sat."""
from itertools import combinations

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

from math import comb
from itertools import combinations_with_replacement


def capacities(p):
    # Off a single light. At most two names could be absent.
    n = p - 1
    for t in range(3):
        for ds in combinations_with_replacement(range(5), p-t):
            if sum(ds) < n*(5-t):
                continue
            capacity = sum(comb(n-d, 4-d) if d or n < 8 else comb(n-1, 3)
                           for d in ds)
            if capacity >= comb(n, 4):
                raise AssertionError((p, t, ds))
    if p == 8:
        link_bound(p)
        return
    for ds in combinations_with_replacement(range(5), p):
        if sum(ds) < 3*p:
            continue
        n = p - ds.count(1)
        capacity = sum(comb(n-d, 4-d) if d or n < 8 else comb(n-1, 3)
                       for d in ds if d != 1)
        if capacity >= comb(n, 4):
            raise AssertionError((p, ds))


def link_bound(n):
    letters, names = range(n), range(n)
    sites = list(map(frozenset, combinations(letters, 4)))
    ids = IDPool()
    clauses = []

    def use(i, c):
        return ids.id(("use", i, c))

    def absent(U, c):
        return ids.id(("off", U, c))

    def kernel(a, c):
        return absent((a,), c)

    def require(literals, count):
        clauses.extend(CardEnc.atleast(
            literals, count, vpool=ids, encoding=EncType.seqcounter
        ).clauses)

    for i, E in enumerate(sites):
        clauses.append([use(i, c) for c in names])
        for j in range(i):
            if not E & sites[j]:
                for c in names:
                    clauses.append([-use(i, c), -use(j, c)])
    for c in names:
        clauses.append([use(i, c) for i, E in enumerate(sites)])
    for k in (1, 2):
        for U in combinations(letters, k):
            for c in names:
                h = absent(U, c)
                off = [use(i, c) for i, E in enumerate(sites)
                       if not E.intersection(U)]
                clauses.extend([[-h, -v] for v in off])
                clauses.append([h] + off)
            require([absent(U, c) for c in names], 2 * k + 1)

    def descending(left, right):
        # A first strict difference must have 1 on the left.
        earlier = []
        for a, b in zip(left, right):
            clauses.append(earlier + [a, -b])
            h = ids.id()
            clauses.extend([[-h, a], [-h, -b]])
            earlier.append(h)

    for c in range(n - 1):
        descending([kernel(i, c) for i in letters],
                   [kernel(i, c + 1) for i in letters])
    for i in range(n - 1):
        descending([kernel(i, c) for c in names],
                   [kernel(i + 1, c) for c in names])
    with Solver(name="cadical195", bootstrap_with=clauses) as sat:
        if sat.solve() is not False:
            raise AssertionError(n)
        print(n, "UNSAT", sat.nof_vars(), "variables")


def subsets(X, size):
    return list(map(frozenset, combinations(sorted(X), size)))


def check(p, overlap, h):
    lights = set(range(p))
    z, w = p, p + 1
    marks = {z, w}
    ground = lights | marks
    names = range(p)
    sites = subsets(ground, 4)
    ids = IDPool()
    with Solver(name="cadical195") as solver:
        add = solver.add_clause

        def use(E, c):
            return ids.id((frozenset(E), c))

        def force(E, palette):
            for c in names:
                add([use(E, c) if c in palette else -use(E, c)])

        for E in sites:
            solver.append_formula(CardEnc.atleast(
                [use(E, c) for c in names], 1 + (h-1)*(z in E) + (5-h)*(w in E),
                vpool=ids, encoding=EncType.seqcounter).clauses)
            for F in subsets(ground - E, 4):
                if min(E) < min(F):
                    for c in names:
                        add([-use(E, c), -use(F, c)])

        # Fix one witness for the unsafe name 5 at the light 0.
        A, B = {0, 1, 2}, {3, 4, 5}
        for R in (A, B):
            for i in range(6, p):
                force(R | {i}, [i])
            for E in subsets(R | marks, 4):
                for c in range(6,p):
                    add([-use(E, c)])
            for E in subsets(lights - R, 4):
                for c in range(6):
                    add([-use(E, c)])
        X=set(range(h))
        Y=set(range(h-overlap,6-overlap))
        force(A|{z},X)
        force(A|{w},Y)
        force(B|{z},set(range(6))-Y)
        force(B|{w},set(range(6))-X)
        for E in subsets(A | marks, 4):
            add([-use(E, 5)])
        off = subsets(lights - {0}, 4)
        for E in off:
            add([-use(E, 5)])
        for x in sorted(marks):
            if x == w and h == 5:
                continue
            for c in names:
                add([use(E,c) for E in sites if x not in E])
        free=[ids.id() for c in names]
        for c,d in combinations(names,2):
            add([-free[c],-free[d]])
        # For every other witness use only necessary conditions.
        for c in names:
            choices = [free[c]]+[use(E, c) for E in off]
            for ij in subsets(lights - {0}, 2):
                S = ij | {0}
                witness = ids.id()
                choices.append(witness)
                for E in subsets(S | marks, 4):
                    add([-witness, -use(E, c)])
                for i in ij:
                    for d in names:
                        if d != c:
                            add([-witness, use(marks | {0, i}, d)]
                                + [use(E, d) for E in off])
                opposites = []
                for T in subsets(lights - S, 3):
                    other = ids.id()
                    opposites.append(other)
                    for x in marks:
                        add([-other, use(T | {x}, c)])
                    for E in subsets(lights - T, 4):
                        add([-other, -use(E, c)])
                add([-witness] + opposites)
            add(choices)
        sat = solver.solve()
        print(h,p, overlap, solver.nof_vars(), "SAT" if sat else "UNSAT", flush=True)

        if sat:
            raise AssertionError((h, p, overlap))


if __name__ == "__main__":
    for p in range(8, 11):
        capacities(p)
        for h in (3, 4, 5):
            for overlap in range(1, 7-h):
                check(p, overlap, h)

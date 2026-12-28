"""Safe names for two marks of weights 3,2. Requires python-sat."""
from itertools import combinations

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

from four_link import pair_bound


def subsets(X, size):
    return list(map(frozenset, combinations(sorted(X), size)))


def check(p, overlap):
    lights = set(range(p))
    z, w = p, p + 1
    marks = {z, w}
    ground = lights | marks
    names = range(p - 1)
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
                [use(E, c) for c in names], 1 + 2*(z in E) + (w in E),
                vpool=ids, encoding=EncType.seqcounter).clauses)
            for F in subsets(ground - E, 4):
                if min(E) < min(F):
                    for c in names:
                        add([-use(E, c), -use(F, c)])

        # Fix one witness for the unsafe name 4 at the light 0.
        A, B = {0, 1, 2}, {3, 4, 5}
        for R in (A, B):
            for i in range(6, p):
                force(R | {i}, [i - 1])
            for E in subsets(R | marks, 4):
                for c in range(5, p - 1):
                    add([-use(E, c)])
            for E in subsets(lights - R, 4):
                for c in range(5):
                    add([-use(E, c)])
        force(A | {z}, [0, 1, 2])
        force(A | {w}, [2, 3] if overlap == 1 else [1, 2])
        force(B | {z}, [0, 1, 4] if overlap == 1 else [0, 3, 4])
        force(B | {w}, [3, 4])
        for E in subsets(A | marks, 4):
            add([-use(E, 4)])
        off = subsets(lights - {0}, 4)
        for E in off:
            add([-use(E, 4)])

        # For every other witness use only necessary conditions.
        for c in names:
            choices = [use(E, c) for E in off]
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
        print(p, overlap, solver.nof_vars(), "SAT" if sat else "UNSAT", flush=True)
        if sat:
            raise AssertionError((p, overlap))


if __name__ == "__main__":
    for p in range(7, 11):
        pair_bound(p - 1)
        for overlap in (1, 2):
            check(p, overlap)

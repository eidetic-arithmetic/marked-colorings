"""Unsafe witnesses with two marks of total weight above six."""
from itertools import combinations_with_replacement
from math import comb
from four_two_six import CardEnc, EncType, IDPool, Solver, subsets, capacities


def kernel_checks(p, r):
    for off in [False, True]:
        n = p - int(off)
        for t in range(r):
            for ds in combinations_with_replacement(range(5), p+r-t):
                if sum(ds) < n*((5 if off else 3) + r - t):
                    continue
                capacity = sum(comb(n-d, 4-d) if d or n < 8 else comb(n-1, 3)
                               for d in ds)
                if capacity >= comb(n, 4):
                    raise AssertionError((p, r, off, t, ds))


def check(p, overlap, h, m):
    lights = set(range(p))
    z, w = p, p + 1
    marks = {z, w}
    ground = lights | marks
    names = range(m)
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
                [use(E, c) for c in names], 1 + (h-1)*(z in E) + (5+m-p-h)*(w in E),
                vpool=ids, encoding=EncType.seqcounter).clauses)
            for F in subsets(ground - E, 4):
                if min(E) < min(F):
                    for c in names:
                        add([-use(E, c), -use(F, c)])

        # Fix one witness for the unsafe name 5+m-p at the light 0.
        A, B = {0, 1, 2}, {3, 4, 5}
        for R in (A, B):
            for i in range(6, p):
                force(R | {i}, [i+m-p])
            for E in subsets(R | marks, 4):
                for c in range(6+m-p,m):
                    add([-use(E, c)])
            for E in subsets(lights - R, 4):
                for c in range(6+m-p):
                    add([-use(E, c)])
        X=set(range(h))
        Y=set(range(h-overlap,6+m-p-overlap))
        force(A|{z},X)
        force(A|{w},Y)
        force(B|{z},set(range(6+m-p))-Y)
        force(B|{w},set(range(6+m-p))-X)
        for E in subsets(A | marks, 4):
            add([-use(E, 5+m-p)])
        off = subsets(lights-{0},4)
        for E in off:
            add([-use(E, 5+m-p)])
        for x in sorted(marks):
            if x == w and h == 5+m-p:
                continue
            for c in names:
                add([use(E,c) for E in sites if x not in E])

        sat=solver.solve()
        print(h,p,overlap,m,'SAT' if sat else 'UNSAT',flush=True)
        return sat


if __name__ == "__main__":
    count = 0
    for p in (8, 9, 10):
        capacities(p)
        for m in range(p+1, 14):
            kernel_checks(p, m-p)
            for h in range((m-p+7)//2, 6+m-p):
                for j in range(1, 7+m-p-h):
                    if check(p, j, h, m):
                        raise AssertionError((p, j, h, m))
                    count += 1
    print(count, "unsafe witness tests")

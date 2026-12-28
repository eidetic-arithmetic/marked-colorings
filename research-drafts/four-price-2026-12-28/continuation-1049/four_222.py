"""Three positive deficiencies summing to six. Run with python-sat and CaDiCaL 1.9.5."""
from itertools import combinations
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def check(p, case, wt):
    h = [1]*p+list(map(int,wt))
    def penalty(e): return sum(h[i]-1 for i in e)
    pool = IDPool()
    H = {p, p+1, p+2}
    C = range(p)
    A = {0, 1, 2}
    B = {3, 4} if case == 'pair' else {3, 4, 5}
    q = 5 if case in ('pair', 'five') else 6
    E = [frozenset(e) for e in combinations(range(p+3), 4)]
    with Solver(name='cadical195') as solver:
        def bit(e, c):
            return pool.id((frozenset(e), c))

        def add(*lits):
            solver.add_clause(lits)

        def need(e, extra=()):
            # One additional name required if the optional literal is true.
            demand = 1 + penalty(e) + len(extra)
            lits = [bit(e, c) for c in C] + [-j for j in extra]
            solver.append_formula(CardEnc.atleast(lits, demand,
                                  vpool=pool, encoding=EncType.seqcounter).clauses)

        for e in E:
            if e-H <= A or e-H <= B:
                for c in range(q, p):
                    add(-bit(e, c))
            need(e)
            for f in E:
                if min(e) < min(f) and not e & f:
                    for c in C:
                        add(-bit(e, c), -bit(f, c))
        for x in sorted(H):
            if h[x] == 1:
                continue
            for c in C:
                add(*(bit(e, c) for e in E if x not in e))
        for c in range(4):
            add(bit(H | {0}, c))

        if case in ('m0','m1','m2','light'):
            for i in range(6, p):
                add(bit(A | {i}, i))
                add(bit(B | {i}, i))
            missed = 0 if case == 'light' else p+int(case[1])
            for e in E:
                if e-H <= A and missed in e:
                    solver.append_formula(CardEnc.atleast([bit(e, c) for c in C],
                        2+penalty(e), vpool=pool, encoding=EncType.seqcounter).clauses)

        if case == 'pair':
            for i in range(5, p):
                add(bit(A | {i}, i))
            for c in range(h[p]-1):
                add(bit(A | {p}, c))
            add(bit(A | {p}, h[p]-1), bit(A | {p}, 4))
            for x, y in combinations(H | B, 2):
                names = [pool.id(('name', c, x, y)) for c in range(q)]
                bad = [pool.id(('bad', i, x, y)) for i in ({x, y}&B)]
                for e in E:
                    if e <= A | {x, y}:
                        for c in range(q):
                            add(-bit(e, c), names[c])
                        for i in e & {x, y} & B:
                            need(e, [pool.id(('bad', i, x, y))])
                for group in combinations(names, 2+penalty({x,y})):
                    add(*bad, *[-j for j in group])

        sat = solver.solve()
        print(wt, p, case, solver.nof_vars(), 'SAT' if sat else 'UNSAT', flush=True)
        if sat:
            raise AssertionError((wt, p, case))



if __name__ == '__main__':
    for wt in ('222','321','411'):
        for p in range(6,10):
            for case in ('five','light','m0','m1','m2','pair'):
                check(p, case, wt)

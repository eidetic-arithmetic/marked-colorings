"""Nine-letter visibility after two losses. Requires python-sat."""

from itertools import combinations
from pysat.solvers import Solver
from pysat.formula import IDPool

N = frozenset(range(9))
C = range(3)
T, E = [list(map(frozenset, combinations(N, r))) for r in (3, 4)]


def check(overlap):
    s = Solver(name="cadical195")
    p = IDPool()
    v = p.id
    add = s.add_clause

    def x(a, i):
        return v((a, i))

    for a in E:
        add([x(a, i) for i in range(4)])
    for a, b in combinations(E, 2):
        if not a & b:
            for i in C:
                add([-x(a, i), -x(b, i)])
    for a in T:
        add([x(a, i) for i in range(5)] + [x(a, 5 + j) for j in N - a])
        for b in E:
            if a & b:
                continue
            for i in C:
                add([-x(a, i), -x(b, i)])
            for j in b:
                add([-x(a, 5 + j), x(b, 4)] + [x(b, i) for i in C])
                for r in combinations(C, 2):
                    add([-x(a, 5 + j), x(b, 3)] + [x(b, i) for i in r])
    for a, b in combinations(T, 2):
        if not a & b:
            for i in [3, 4]:
                add([-x(a, i), -x(b, i)])
    for a in E:
        add([-x(a, 4), x(a, 3)])
    for i, a in enumerate(E):
        for c in [1, 2]:
            add([-x(a, c)] + [x(b, c - 1) for b in E[: i + 1]])
    j = overlap
    a = E[0]
    b = frozenset(range(j)) | frozenset(range(4, 8 - j))
    for e in E:
        for l in [3, 4]:
            add([x(e, l) * (1 if (e == a) + (e == b) >= l - 2 else -1)])
    ok = s.solve()
    print(j, ok, s.accum_stats(), flush=True)
    if ok is not False:
        raise RuntimeError(j)


if __name__ == "__main__":
    for j in range(5):
        check(j)

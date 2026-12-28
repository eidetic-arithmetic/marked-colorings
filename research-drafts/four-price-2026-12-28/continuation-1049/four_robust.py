"""Four approximate deletions with up to eleven contaminated sites."""
from itertools import combinations, permutations
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

U = frozenset(range(8))
T = list(map(frozenset, combinations(U, 3)))
Q = list(map(frozenset, combinations(U, 4)))
N = {a: {b for b in T if a != b and a & b} for a in T}


def maximal(chosen, left, done):
    if not left and not done:
        yield chosen
        return
    pivot = max(left | done, key=lambda x: len(N[x] & left))
    for a in sorted(left - N[pivot], key=sorted):
        yield from maximal(chosen | {a}, left & N[a], done & N[a])
        left.remove(a)
        done.add(a)


def representatives():
    families = set(maximal(frozenset(), set(T), set()))
    print(len(families), "maximal families", flush=True)
    while families:
        Z = max(families, key=lambda z: (len(z), sorted(map(sorted, z))))
        yield Z
        for perm in permutations(U):
            families.discard(frozenset(frozenset(perm[i] for i in t) for t in Z))


def check(Z):
    pool = IDPool()
    hit = {t: pool.id(t) for t in T + Q}
    clauses = []
    for seq in permutations(U, 6):
        if seq[0] > seq[-1]:
            continue
        rows = [frozenset(seq[i:i+3]) for i in range(4)]
        if Z.intersection(rows):
            continue
        common = [hit[t] for t in rows]
        common += [hit[U-rows[i]-rows[i+1]] for i in range(3)]
        for c in U-rows[0]-rows[-1]:
            E = rows[0] | {c}
            clauses.append(common + [hit[E], hit[U-E]])
    costs = [hit[E] for E in Q] + [hit[t] for t in T if t not in Z]
    clauses += CardEnc.atmost(costs, 11, vpool=pool, encoding=EncType.seqcounter).clauses
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        if solver.solve():
            raise AssertionError(Z)
        return len(Z), len(clauses)


if __name__ == "__main__":
    from multiprocessing import Pool
    with Pool(4) as workers:
        for result in workers.imap(check, representatives()):
            print(*result, "UNSAT", flush=True)

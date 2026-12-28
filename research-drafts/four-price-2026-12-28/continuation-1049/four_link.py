"""Replay the two finite bounds for a single weight of four.

Requires python-sat. The second check allows several names on one site.
"""
from itertools import combinations, combinations_with_replacement
from math import comb

from pysat.card import CardEnc, EncType, IDPool
from pysat.solvers import Solver


def pair_bound(n):
    for t in (0, 1):
        for degrees in combinations_with_replacement(range(5), n - t):
            if sum(degrees) < n * (4 - t):
                continue
            capacity = sum(comb(n - d, 4 - d) if d or n < 8 else comb(n - 1, 3)
                           for d in degrees)
            if capacity >= comb(n, 4):
                raise AssertionError((n, t, degrees))


def link_bound(n):
    letters, names = range(n), range(n - 1)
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
        clauses.append([use(i, c) for i, E in enumerate(sites) if 0 in E])
    for k in (1, 2):
        for U in combinations(letters, k):
            for c in names:
                h = absent(U, c)
                off = [use(i, c) for i, E in enumerate(sites)
                       if not E.intersection(U)]
                clauses.extend([[-h, -v] for v in off])
                clauses.append([h] + off)
            require([absent(U, c) for c in names], 2 * k)

    def descending(left, right):
        # A first strict difference must have 1 on the left.
        earlier = []
        for a, b in zip(left, right):
            clauses.append(earlier + [a, -b])
            h = ids.id()
            clauses.extend([[-h, a], [-h, -b]])
            earlier.append(h)

    for c in range(n - 2):
        descending([kernel(i, c) for i in letters],
                   [kernel(i, c + 1) for i in letters])
    for i in range(1, n - 1):
        descending([kernel(i, c) for c in names],
                   [kernel(i + 1, c) for c in names])
    with Solver(name="cadical195", bootstrap_with=clauses) as sat:
        if sat.solve() is not False:
            raise AssertionError(n)
        print(n, "UNSAT", sat.nof_vars(), "variables")


if __name__ == "__main__":
    for size in range(6, 10):
        pair_bound(size)
        link_bound(size + 1)

"""Exact three-column test on residual incidence data. Python 3.10+.
Input JSON has weights h, and rows [four letters, residual names, omitted
charges] where the third field lists points once per omitted charge.
Points and names are numbered from zero. No arguments runs regression tests.
"""

from itertools import combinations
from collections import defaultdict
import json, sys

W = frozenset(range(12))
sites = list(map(frozenset, combinations(range(12), 4)))
triples = list(map(frozenset, combinations(range(12), 3)))


def require(condition):
    if not condition:
        raise ValueError("inconsistent incidence data")


def read(data):
    h = data["h"]
    require(len(h) == 12 and all(type(x) == int and 0 <= x <= 11 for x in h))
    m = sum(h) - 6
    require(0 <= m <= 14)
    C = frozenset(range(m))
    B = {}
    miss = {}
    tight = set()
    for pts, names, drops in data["rows"]:
        E = frozenset(pts)
        require(len(E) == len(pts) == 4 and E <= W and E not in B)
        B[E] = frozenset(names)
        miss[E] = frozenset(drops)
        require(len(B[E]) == len(names) and B[E] <= C and miss[E] <= E)
        o = len(names) + 3 - sum(h[i] for i in E)
        require(len(drops) <= o <= 3)
        if not o:
            tight.add(E)
    require(set(B) == set(sites))
    for c in C:
        support = [e for e in sites if c in B[e]]
        require(support and not W.intersection(*support))
        require(all(a & b for a, b in combinations(support, 2)))
    return h, C, B, miss, tight


def odd_cycle(vertices):
    seen = {}
    parent = {}
    for r in vertices:
        if r in seen:
            continue
        seen[r] = 0
        parent[r] = None
        stack = [r]
        while stack:
            a = stack.pop()
            for b in vertices:
                if a & b:
                    continue
                if b not in seen:
                    seen[b] = 1 - seen[a]
                    parent[b] = a
                    stack.append(b)
                elif seen[b] == seen[a]:

                    def path(x):
                        p = []
                        while x is not None:
                            p.append(x)
                            x = parent[x]
                        return p

                    p, q = path(a), path(b)
                    while len(p) > 1 and len(q) > 1 and p[-2] == q[-2]:
                        p.pop()
                        q.pop()
                    cycle = p + q[-2::-1] if len(q) > 1 else p
                    require(
                        len(cycle) % 2
                        and all(
                            not (x & y) for x, y in zip(cycle, cycle[1:] + cycle[:1])
                        )
                    )
                    return cycle


def solve(data):
    h, C, B, miss, tight = read(data)
    cache = {}
    for Z in triples:
        columns = sorted(Z)
        groups = defaultdict(list)
        for A in triples:
            if A & Z:
                continue
            E = [A | {i} for i in columns]
            if not all(e in tight for e in E):
                continue
            J = C.intersection(*(B[e] for e in E))
            T = tuple(B[e] - J for e in E)
            if any(len(t) != h[i] for t, i in zip(T, columns)):
                continue
            if any(t & u for t, u in combinations(T, 2)):
                continue
            S = W - Z - A
            if S not in cache:
                R = list(map(frozenset, combinations(S, 4)))
                cache[S] = (
                    S == frozenset().union(*(e - miss[e] for e in R)),
                    frozenset().union(*(B[e] for e in R)),
                )
            covered, colors = cache[S]
            if covered and C - J - frozenset().union(*T) <= colors:
                groups[T].append(A)
        for T, group in groups.items():
            cycle = odd_cycle(group)
            if cycle:
                return dict(
                    Z=columns,
                    T=[sorted(t) for t in T],
                    cycle=[sorted(a) for a in cycle],
                )
    return None


def blocks(reverse=False):
    # Three center names are charges, three leaf names are residual.
    h = [int(i % 4 != 0) for i in range(12)]
    rows = []
    for E in sites:
        i = next(
            i
            for i in (reversed(range(3)) if reverse else range(3))
            if len(E & set(range(4 * i, 4 * i + 4))) >= 2
        )
        # Charge every center on E. Need no residual when a center is chosen.
        rows.append([sorted(E), [] if 4 * i in E else [i], []])
    return dict(h=h, rows=rows)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        with open(sys.argv[1]) as f:
            print(json.dumps(solve(json.load(f))))
    else:
        for reverse in (False, True):
            a = solve(blocks(reverse))
            require(a is not None)
            print(a)
        # Canonical five centers and a free class on the remaining seven.
        data = dict(
            h=[0] * 5 + [1] * 7,
            rows=[[sorted(E), [0] if min(E) >= 5 else [], []] for E in sites],
        )
        a = solve(data)
        require(a is not None)
        print(a)
        require(len(a["cycle"]) >= 7)
        require(odd_cycle([frozenset({0}), frozenset({1})]) is None)

        # Every class is now nonstar. Include all simultaneous majorities
        # and allow the center name also on its three leaves.
        rows = []
        for E in sites:
            names = []
            for j in range(3):
                F = E & set(range(4 * j, 4 * j + 4))
                if len(F) >= 2:
                    if 4 * j in F or len(F) >= 3:
                        names.append(2 * j)
                    if len(F - {4 * j}) >= 2:
                        names.append(2 * j + 1)
            rows.append([sorted(E), names, sorted(E)[: len(names) - 1]])
        a = solve(dict(h=[1] * 12, rows=rows))
        require(a is not None and a["T"] == [[0], [2], [4]])
        print(a)

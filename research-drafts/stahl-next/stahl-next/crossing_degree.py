"""One unit mark. See crossing-degree.md for the two bounds on I_4."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
import sys

from four import forced
from neighborhood_price import triple_price
from pair_layers import graph_bound, triple
from retained_pairs import cap

# (type, ordinary type, number of edges to the mark). Type 5 is a triangle.
REGULAR = [(s, s, 0) for s in (0, 1, 2, 3, 5)] + [
    (1, 0, 1), (2, 0, 2), (3, 0, 3), (2, 1, 1), (3, 2, 1), (5, 1, 2)]
HM = (4, 0, 4)


@cache
def prices(u):
    result = []
    for p in range(0, 100, 4):
        table = [triple_price(u-1-d, p) + p*comb(d+1, 2) for d in range(u)]
        assert all(a+c >= 2*b for a, b, c in zip(table, table[1:], table[2:]))
        result.append((p, table))
    return result


def minimum(table, n, total):
    if not n:
        assert total == 0
        return 0
    d, r = divmod(total, n)
    return (n-r)*table[d] + (r*table[d+1] if r else 0)


@cache
def degree_bounds(u, e, c):
    """Pairs (sum of the c smallest degrees, lower bound on I_4)."""
    result = []
    for s in range(max(0, 2*e-(u-c)*(u-1)), 2*e*c//u+1):
        value = max(minimum(t, c, s) + minimum(t, u-c, 2*e-s) - p*u*e
                    for p, t in prices(u))
        result.append((s, (value+47)//48))
    return result


def profiles(m, j):
    u = m-1
    v = comb(u, 4)
    triples = comb(u, 3)
    counts = [0]*3
    for regular in combinations_with_replacement(REGULAR, m-6-j):
        row = regular + (HM,)*j
        if row.count((3, 0, 3)) + j > 2:
            continue
        g = [r for _, _, r in row if r]
        c = sum(g)
        if c > u:
            continue
        budget = sum(cap(m, t) for t, _, _ in row) - v - 2*triples + min(29, 43-m)
        if budget < 0:
            continue
        a = tuple(sorted((h for _, h, _ in row if h), reverse=True))
        e = sum(min(h, 3) for h in a)
        bill = sum(forced(u, h, min(h, 3)) for h in a)
        marked = sum(triple(u, h, r) for _, h, r in row)
        base = sum(i*k*l for i, k, l in combinations(g, 3))
        upper = v - bill + budget
        waste = max(base, marked-2*triples)
        if budget < waste or upper-waste < graph_bound(u, a):
            continue
        counts[0] += 1
        cross = sum(min(h, 3) for _, h, r in row if r)
        rate = max(0, min(u-2, 2*(c-max(g, default=0))) - 2)
        best = -1
        for s, low in degree_bounds(u, e, c):
            charge = max(waste, base + (rate*max(0, s-2*cross)+1)//2)
            if charge <= budget and low <= upper-charge:
                best = max(best, upper-charge)
        if best < 0:
            continue
        counts[1] += 1
        if best >= graph_bound(u, a):
            counts[2] += 1
            yield a, best
    print(m, "points, marked centers", j, "profile counts", counts)


def generate(m, output):
    required = {}
    for j in (0, 1):
        for a, limit in profiles(m, j):
            required[a] = max(required.get(a, -1), limit)
    print("Ordinary graphs to check", len(required))
    with output.open("w", encoding="ascii") as f:
        for a, limit in sorted(required.items()):
            print(m-1, ''.join(map(str, a)), limit, file=f)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    generate(14, Path(sys.argv[1]))

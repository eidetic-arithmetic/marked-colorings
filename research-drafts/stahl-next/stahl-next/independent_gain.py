"""Price the independent members of each color. See independent-gain.md."""
from functools import cache
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys

from crossing_degree import minimum, prices
from four import forced
from large_eleven import Links
from pair_layers import independent_leaves
from retained_pairs import cap


def triple_gap(r):
    """Cross-intersecting triples with at least three per side and no common points."""
    links = Links(r)
    target = 7*r-22
    largest = 0
    for a, b in links.closed((target+1)//2, True, require_empty=True):
        if a.bit_count() >= 3 and links.empty_intersection(a):
            largest = max(largest, a.bit_count() + b.bit_count())
    print(r, "points, maximum cross sum", largest)
    assert largest == target


def extra(m, t):
    return cap(m, t) - forced(m, t, min(3, t))


def charges(m, d):
    """Minimum loss of independent members from the four allowances."""
    g = m-8
    return (min(g, (3*sum(d)+1)//2), min(2*g, (3*sum(d[:6])+1)//2),
            min(g, sum(d[:4])), max(0, min(g, d[1], d[2]-1)))


@cache
def degrees(m, e, wedges, limit):
    """Eight smallest degrees, bounding the rest by the convex minimum."""
    grid = prices(m)

    def visit(d, s, partial):
        k = m-len(d)
        low = max((a + minimum(t, k, 2*e-s) + p*(wedges-m*e) + 47)//48
                  for a, (p, t) in zip(partial, grid))
        if low > limit:
            return
        if len(d) == 8:
            yield low, charges(m, d)
            return
        for v in range(d[-1] if d else 0, (2*e-s)//k + 1):
            if 2*e-s-v > (k-1)*(m-1):
                continue
            sums = [a+t[v] for a, (_, t) in zip(partial, grid)]
            yield from visit(d+(v,), s+v, sums)

    return tuple(visit((), 0, [0]*len(grid)))


def profiles(m):
    loss = min(29, 43-m)
    for row in combinations_with_replacement((0, 1, 2, 3, 5), m-7):
        if loss + sum(cap(m, t) for t in row) < comb(m, 4):
            continue
        edges = sum(min(t, 3) for t in row)
        wedges = sum(comb(t, 2) for t in row if t != 5)
        limit = loss + sum(extra(m, t) for t in row)
        best = -1
        for low, costs in degrees(m, edges, wedges, limit):
            upper = limit - sum(costs[t] for t in row if t != 5)
            if low <= upper:
                best = max(best, upper)
        if best >= 0:
            types = ''.join(str(t) for t in reversed(row) if t)
            yield types, best, limit


def main(path):
    for r in range(10, 14):
        triple_gap(r)
    rows = list(profiles(15))
    assert [s for s, _, _ in rows] == ['33333', '333333']
    for s, best, limit in rows:
        lower = independent_leaves(15, len(s))
        print(15, s, "at least", lower, "at most", best, "raw limit", limit)
        assert lower > limit
    rows = list(profiles(14))
    print(14, "points, graphs to test", len(rows))
    assert len(rows) == 66
    with path.open("w") as f:
        for s, best, limit in rows:
            assert s
            print(s, best, limit, file=f)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    main(Path(sys.argv[1]))

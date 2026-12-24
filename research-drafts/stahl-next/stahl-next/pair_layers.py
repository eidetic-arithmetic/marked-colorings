"""Lower bounds from retained pair transversals in each marked layer.
The extra graph bounds needed by the two-mark replay are checked separately.
"""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement as multisets, product
from math import comb
import sys

from four import forced, lower
from retained_pairs import cap


def roles(t, z):
    """Ordinary graph, degrees to each mark, edge xy, low-diversity roles."""
    if t == 5:  # triangle
        yield 5, 0, 0, 0, 0, 0, 0
        yield 1, 2, 0, 0, 0, 0, 0
        if z == 2:
            yield 1, 0, 2, 0, 0, 0, 0
            yield 0, 1, 1, 1, 0, 0, 0
        return
    if t != 4:  # ordinary center, or an empty graph
        for x in range(2):
            for y in range(z):
                if x+y <= t:
                    yield t-x-y, x, y, 0, int(t == 3), 0, 0
    if t:  # marked center, with or without the other marked point as a leaf
        for p in range(z):
            yield 0, t-p, 0, p, 0, int(t >= 3), 0
            if z == 2:
                yield 0, 0, t-p, p, 0, 0, int(t >= 3)


@cache
def graph_bound(u, types):
    stars = tuple(sorted(s for t in types for s in ((1, 2) if t == 5 else (t,))))
    return lower(u, stars)


def triple(u, a, g):
    if g:
        return comb(u, 3) - comb(u-g, 3)
    if a == 5:
        return 3*(u-3) + 1
    return comb(u-1, 2) - comb(u-1-a, 2)


@cache
def groups(m, z, t, count):
    u = m-z
    results = set()
    for block in multisets(sorted(set(roles(t, z))), count):
        ordinary, x, y = (sum(r[i] for r in block) for i in range(4, 7))
        if t == 4 and max(x, y) > 1:
            continue
        a = tuple(sorted(r[0] for r in block if r[0]))
        gx = tuple(sorted(r[1] for r in block if r[1]))
        gy = tuple(sorted(r[2] for r in block if r[2]))
        f = sum(forced(u, v, min(v, 3)) for v in a)
        fx = sum(triple(u, r[0], r[1]) for r in block)
        fy = fxy = 0
        if z == 2:
            fy = sum(triple(u, r[0], r[2]) for r in block)
            for v, g, h, p, *_ in block:
                if p:
                    fxy += comb(u, 2)
                elif g or h:
                    fxy += comb(u, 2) - comb(u-max(g, h), 2)
                else:
                    fxy += min(v, 3)
        assert f+fx+fy+fxy == count*forced(m, t, min(t, 3) if t == 5 else t)
        results.add((ordinary, x, y, a, gx, gy, f, fx, fy, fxy))
    return sorted(results)


@cache
def triple_excess(u, sizes):
    sizes = list(sizes)
    while sum(sizes) > u:
        sizes[0] -= 1
        if not sizes[0]:
            sizes.pop(0)
    return sum(a*b*c for a, b, c in combinations(sizes, 3))


def profiles(m, w, z, j):
    """Return the ordinary graph and its maximum number of independent sites."""
    assert 1 <= z <= w <= 2 and 0 <= j <= z
    u = m-z
    gross = comb(m, 4) + w*comb(m-1, 3)
    limit = 44-w-m
    for row in multisets((0, 1, 2, 3, 5), m-7+w-j):
        counts = Counter(row + (4,)*j)
        budget = limit - gross + sum(cap(m, t)*c for t, c in counts.items())
        if budget < 0:
            continue
        for parts in product(*(groups(m, z, t, c) for t, c in counts.items())):
            if sum(b[0] for b in parts) > u:
                continue
            if z == w and any(sum(b[i] for b in parts) > 2 for i in range(1, z+1)):
                continue
            a = tuple(sorted((v for b in parts for v in b[3]), reverse=True))
            f = sum(b[6] for b in parts)
            if f + graph_bound(u, a) - comb(u, 4) > budget:
                continue
            waste = max(0, sum(b[9] for b in parts) - 3*comb(u, 2))
            for i in range(z):
                charge = sum(b[7+i] for b in parts) - (1+w//z)*comb(u, 3)
                if z == w:
                    g = tuple(sorted(v for b in parts for v in b[4+i]))
                    charge = max(charge, triple_excess(u, g))
                waste += max(0, charge)
            bound = comb(u, 4) - f + budget - waste
            if waste <= budget and graph_bound(u, a) <= bound:
                yield a, bound, row, parts


def balanced(n, total, r):
    """Minimum sum of C(x_i, r) with n nonnegative parts."""
    if n == 0:
        return 0
    x, y = divmod(max(0, total), n)
    return (n-y)*comb(x, r) + y*comb(x+1, r)


def independent_leaves(m, k):
    """k stars, size <= 3 each, distinct centers, independent leaves."""
    u = m-k
    assert u >= 6
    best = comb(m, 4)
    for sizes in multisets(range(4), k):
        pairs = sorted((u-a-b for a, b in combinations(sizes, 2)), reverse=True)
        common = k*u - sum(sizes)
        for q in range(min(len(pairs), 3*k-sum(sizes))+1):
            lost = sum(pairs[:q])
            value = (comb(u, 4) + sum(comb(u-x, 3) for x in sizes)
                     + balanced(len(pairs)-q, balanced(u, common, 2)-lost, 2)
                     + max(0, balanced(u, common, 3)-(k-2)*lost)
                     + max(0, comb(k, 4)-q*comb(k-2, 2)))
            best = min(best, value)
    return best


def plain_profiles(m):
    for row in multisets((0, 1, 2, 3, 5), m-7):
        capacity = sum(cap(m, t) for t in row)
        if capacity + 43-m < comb(m, 4):
            continue
        a = tuple(v for v in reversed(row) if v)
        bound = 43-m + capacity - sum(forced(m, t, min(t, 3)) for t in row)
        if graph_bound(m, a) <= bound:
            yield a, bound


def unmarked():
    assert not list(plain_profiles(17))
    for a, limit in plain_profiles(16):
        assert set(a) <= {1, 3} and a.count(1) <= 1
        base = independent_leaves(16, a.count(3))
        bound = base - a.count(1)*comb(14, 2)
        print("unmarked", a, "need at most", limit, "have at least", bound)
        assert bound > limit


def marked(path):
    required = {}
    for w in (1, 2):
        for m in range(17-2*w, 19-w):
            for z in range(1, w+1):
                for j in range(z+1):
                    if w == 2 and m == 13 and j:
                        continue
                    count = 0
                    for a, bound, *_ in profiles(m, w, z, j):
                        assert (m, w, z) in ((14, 2, 2), (15, 1, 1))
                        required[m-z, a] = max(required.get((m-z, a), -1), bound)
                        count += 1
                    print("order", m, "weight", w, "support", z, "marked centers", j,
                          "left", count, flush=True)
    with open(path, "w") as out:
        for (u, a), limit in sorted(required.items()):
            print(u, ''.join(map(str, a)), limit, file=out)
    print("ordinary graphs to check", Counter(u for u, _ in required))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    unmarked()
    marked(sys.argv[1])

"""Cheap assignments on opposite grounds. See Upper-26.md."""

from functools import cache
from itertools import combinations
from math import comb as C

from deletion_prices import MIXED


# For one through three prescribed, disjoint matching edges.
FORCED = (MIXED[0, 0], MIXED[1, 0], (17, 11, 5), (12, 7, 2))


@cache
def robust(h, c, d, q, t, p, soft, fixed):
    """Check all sublists of at most eight surviving classes."""
    for i in range(p+1):
        for j in range(t+1):
            caps = FORCED[j] if fixed else MIXED[i, j]
            if q >= len(caps):
                return False
            for k in range(q+1):
                # k actual four-set lists. In the soft test, also an outlier
                # for each such list and up to four sites for each other list.
                used = q if soft else k
                sites = 4*q-3*k if soft else 0
                r = min(8-i-j-used, h+c+d)
                if sites+r+min(r, c+d)+min(r, d) > caps[k]:
                    return False
    return True


@cache
def trace_limits(need, h, c, d, q, soft):
    """Upper limits on t alone, on t given p>=1, and on t + triangles."""
    result = [need, need, need]  # need means no restriction
    for fixed in range(1+soft):
        for i, j in ([(0, j) for j in range(4)] if fixed else MIXED):
            for k in range(min(q, 5)+1):
                r = need-i-j-k
                if not 0 <= r <= h+c+d:
                    continue
                a = min(h, r)
                b = min(c, r-a)
                if robust(a, b, r-a-b, k, j, i, soft, fixed):
                    for pos in ([2] if fixed else range(i, 2)):
                        result[pos] = min(result[pos], j-1)
    return tuple(result)


def pair_limit(n, k, colors, h, c, d, q, t, soft):
    """Largest possible p from the raw ten- and eleven-point tests."""
    limit = colors-h-c-d-q-t
    for m, minimum in ((10, 126), (11, 85)):
        r, loss = n-m+k, 0
        for count, price in ((h, 1), (c, 2), (d, 3), (q, m-4+soft), (t, C(m-3, 2))):
            take = min(count, r)
            loss += take*price
            r -= take
        if loss+r*C(m-2, 3) < minimum:
            limit = min(limit, r-1)
    return limit


@cache
def counts(n, k, colors, hmax, soft):
    """The soft test is used on the full collection, with k equal to the mass."""
    assert n >= 22
    rows = []
    need = n-12+k
    maximum = colors-4*soft
    for h in range(min(hmax, maximum)+1):
        for c in range(maximum-h+1):
            for d in range(maximum-h-c+1):
                for q in range(maximum-h-c-d+1):
                    zero, some, flex = trace_limits(need, h, c, d, q, soft)
                    top = colors-h-c-d-q
                    if min(zero, flex) < 0:
                        break
                    if min(zero, flex) < need:
                        top = min(top, zero, flex)
                    for t in range(top+1):
                        p = pair_limit(n, k, colors, h, c, d, q, t, soft)
                        if p < 0:
                            break
                        if some < need and t > some:
                            p = 0
                        tri = min(p, flex-t) if flex < need else p
                        row = h, c, d, q, t, p
                        rows.append(row+(tri,) if soft else row)

    # Retain the endpoints of each line with two varying coordinates
    # whose sum is fixed. All required prices are linear on these lines.
    for i, j in combinations(range(6+soft), 2):
        ends = {}
        for row in rows:
            key = row[:i]+(row[i]+row[j],)+row[i+1:j]+row[j+1:]
            a, b = ends.get(key, (row, row))
            ends[key] = min(a, row), max(b, row)
        rows = {row for pair in ends.values() for row in pair}
    return tuple(sorted(rows))

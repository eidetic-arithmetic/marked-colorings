"""Price classes by the losses left on ten, eleven and twelve points."""
from functools import cache
from itertools import combinations
from math import comb as C


# (paired traces, triple traces) -> allowed individual losses by four-set count
MIXED = {
    (0, 0): (41, 36, 30, 25, 18, 13),
    (1, 0): (26, 21, 15, 9, 7, 2),
    (0, 1): (33, 28, 21, 15, 11, 7),
    (1, 1): (17, 12, 7, 2),
    (0, 2): (23, 16, 11, 7, 3),
    (0, 3): (11,),
}


@cache
def allowed_traces(need, h, c, d, q):
    """Maximum triple count, separately with zero or at least one pair."""
    # A prohibiting test uses at most need triples, so need means no cap.
    limits = [need, need]
    for (pairs, triples), costs in MIXED.items():
        for j, cost in enumerate(costs[:q+1]):
            r = need-pairs-triples-j
            if not 0 <= r <= h+c+d:
                continue
            # One per chosen class, one more past the first h, etc.
            if r+max(0, r-h)+max(0, r-h-c) <= cost:
                for i in range(pairs, 2):
                    limits[i] = min(limits[i], triples-1)
    return tuple(limits)


def pair_limit(n, k, b, h, c, d, q, t):
    """Upper limit on pairs from raw losses. Negative means impossible."""
    limit = b-h-c-d-q-t
    for m, minimum in ((10, 126), (11, 85)):
        r = n-m+k
        loss = 0
        for count, price in ((h, 1), (c, 2), (d, 3), (q, m-4), (t, C(m-3, 2))):
            take = min(count, r)
            loss += take*price
            r -= take
        if loss+r*C(m-2, 3) < minimum:
            limit = min(limit, r-1)
    return limit


@cache
def counts(n, k, b, hmax):
    """Maximize the final coordinate. Remove interior points of straight lines."""
    need = n-12+k
    rows = []
    for h in range(min(hmax, b)+1):
        for c in range(b-h+1):
            for d in range(b-h-c+1):
                for q in range(b-h-c-d+1):
                    zero, some = allowed_traces(need, h, c, d, q)
                    if zero < 0:
                        break
                    for t in range(min(b-h-c-d-q, zero if zero < need else b)+1):
                        p = pair_limit(n, k, b, h, c, d, q, t)
                        if p < 0:
                            break
                        if some < need and t > some:
                            p = 0
                        rows.append((h, c, d, q, t, p))
    for i, j in combinations(range(6), 2):
        # Fix the other coordinates and the sum of coordinates i and j.
        ends = {}
        for row in rows:
            key = row[:i]+(row[i]+row[j],)+row[i+1:j]+row[j+1:]
            a, z = ends.get(key, (row, row))
            ends[key] = min(a, row), max(z, row)
        rows = {row for pair in ends.values() for row in pair}
    return tuple(rows)


def maximum(n, k, b, hmax, prices):
    assert len(prices) == 6 and min(prices) >= 0
    if not any(prices):
        return 0
    a, f, g, u, v, w = prices
    return max(a*h+f*c+g*d+u*q+v*t+w*p
               for h, c, d, q, t, p in counts(n, k, b, hmax))

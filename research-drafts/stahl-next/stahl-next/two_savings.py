"""Exact checks for two-savings.md. Python standard library only."""
from itertools import combinations, combinations_with_replacement, product
from math import comb

from four import capacity, costs, forced, lower, pieces
from multiple_loss import possible
from three_loss import gap_check, regular_cap, subsets


def bounds():
    """Use only actual supports in the ordinary price. See Multiple-Loss.md."""
    rows = list(possible(8, 69))
    upper = {n: w for n, w, b, h in rows}
    assert upper == {10: 1, 11: 2, 12: 2, 13: 3, 14: 3, 15: 3, 16: 3, 17: 2, 18: 1}
    print("Upper weights", upper)
    checks = set()
    for n, w, b, h in rows:
        # At nine points, restricting even without regularity already fails.
        assert comb(9, 4) + w * comb(8, 3) - (1+w) * 53 > 69 + 3
        for m in range(10, n+1):
            o = n - m
            for j in range(w+1):
                if o+j < h:
                    continue
                k = b - o - j
                assert k == m-8+w-j
                K = regular_cap(m)
                H = comb(m-1, 3)-comb(m-5, 3)+1
                allowed = 69 + min(o, 3)
                if comb(m, 4)+w*comb(m-1, 3)-k*K-j*H > allowed:
                    continue
                u = w-j
                allowed += j
                if comb(m, 4)+u*comb(m-1, 3)-k*K > allowed:
                    continue
                assert 0 <= u <= 1 and m <= 17
                if allowed <= 69 + 9-k:
                    assert k <= 9 and (u == 0 or m >= 13)
                else:
                    checks.add((m, u, allowed+1))
    print("Additional regular-family targets", sorted(checks))
    for m, u, threshold in sorted(checks):
        records(m, u, threshold)


def records(m, marks, threshold=None):
    """The graph and size tests on the remaining regular colors."""
    b = m-8+marks
    v = comb(m, 4) + marks*comb(m-1, 3)
    u = m-marks  # zero or one unit
    if threshold is None:
        threshold = 70 + 9-b
    best = threshold
    types = (0, 1, 2, 3, 5)
    for ts in combinations_with_replacement(types, b):
        short = v - sum(capacity(m, t) for t in ts)
        if short >= best:
            continue
        extra = sum(costs(m)[t] for t in ts if t != 5)
        choices = []
        for t in types:
            options = {min(t, 3)}
            if marks and t:
                options.update({1} if t == 5 else {0, t-1})
            choices.append(combinations_with_replacement(sorted(options), ts.count(t)))
        for group in product(*choices):
            pairs = [a for row in group for a in row]
            edges = zip(ts, pairs)
            stars = tuple(x for t, a in edges for x in pieces(t, a))
            independent = lower(u, stars)
            paid = sum(forced(u, t, a) for t, a in zip(ts, pairs))
            excess = max(0, paid + independent - comb(u, 4))
            best = min(best, max(independent-extra, short+excess))
    assert best >= threshold, (m, marks, best, threshold)


def graph(t):
    """The edges of the new group on its own h vertices."""
    h = 3 if t == 5 else t+1
    return h, [x for x in subsets(h, 2) if t == 5 or x & 1]


def overlap(m, t):
    """Lower bounds indexed by the number of distinct previous edges.

    Label the vertices of a new star or triangle first. Enumerate the
    previous edges inside and across this cut. Outside edges have additive
    costs after these choices, so can be taken in order of increasing cost.
    """
    h, new = graph(t)
    q = m-h
    limit = 3*(m-9)
    best = [e*len(new) for e in range(limit+1)]
    assert best[-1] <= comb(m-2, 2)  # covers a repeated edge
    other = [p for p in subsets(h, 2) if p not in new]
    triples = [s for s in subsets(h, 3) if any(p & s == p for p in new)]

    def visit(rows, used, start):
        # Rows are nonempty neighborhoods in the h vertices.
        masks = [0]*(q-len(rows)) + rows
        extra = [sum(not (p & (u | v)) for p in new)
                 for u, v in combinations(masks, 2)]
        # For each outside pair, exactly len(new)-extra forced sets
        # are paid by crossing edges. An outside edge pays the rest.
        shared = len(new)*len(extra) - sum(extra)
        partial = shared + sum(bool(v & s) for v in rows for s in triples)
        if partial >= max(best):
            return  # further crossing edges never decrease this count
        extra.sort()
        for size in range(min(len(other), limit-used)+1):
            for inside in combinations(other, size):
                e = used+size
                count = shared + int(h == 4 and size > 0)
                for s in triples:
                    count += q if any(p & s == p for p in inside) else sum(
                        bool(v & s) for v in rows)
                best[e] = min(best[e], count)
                for a in extra[:limit-e]:
                    e += 1
                    count += a
                    best[e] = min(best[e], count)
        if len(rows) < q:
            for mask in range(start, 1 << h):
                cost = used + mask.bit_count()
                if cost <= limit:
                    visit(rows+[mask], cost, mask)

    visit([], 0, 1)
    return best


def meeting_groups():
    """The special first pair on thirteen points when all groups have size three."""
    m = 13
    result = []
    for t in (3, 5):
        h, new = graph(t)
        sites = [s for s in subsets(m, 4) if any(p & s == p for p in new)]
        for u in (3, 5):
            best = len(sites)
            for b in subsets(m, 3):
                for c in (subsets(m, 1) if u == 3 else [0]):
                    if c & b or not ((c | b) & ((1 << h)-1)):
                        continue
                    best = min(best, sum(bool(s & c and s & b) if c else
                                         (s & b).bit_count() >= 2 for s in sites))
            result.append(best)
    assert result == [14, 21, 21, 37], result


def small(m):
    k = m-8
    g = [3, 6, 10, 15][m-10]
    gap_check(m, g)
    caps = [13*m-69, capacity(m, 1), regular_cap(m)-g, regular_cap(m)]
    limit = 3*(k-1)
    table = [[0]*(limit+1)] + [overlap(m, t) for t in (1, 2, 3)]
    table[3] = list(map(min, table[3], overlap(m, 5)))
    for t in range(1, 4):
        for e in range(limit+1):
            assert 0 <= table[t][e]-table[t-1][e] <= e
            if e:
                assert 0 <= table[t][e]-table[t][e-1] <= t
    # Deleting duplicate pairs saves at least this much excess, before
    # applying the lower bound to the shortened sequence.
    assert comb(m-4, 2) >= limit + (5 if m == 13 else 0)
    best = comb(m, 4)
    for ts in combinations_with_replacement(range(4), k):
        edges = cost = 0
        for t in reversed(ts):
            cost += table[t][edges]
            edges += t
        if m == 13 and edges == 15:
            meeting_groups()
            cost += 5
        best = min(best, comb(m, 4) - sum(caps[t] for t in ts) + cost)
    print(m, "overlap table", table[1:], "minimum loss at least", best)
    assert best >= 70+9-k


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    bounds()
    for m in range(10, 18):
        for w in range(3):
            b = m-8+w
            if b > 9:
                continue
            deficit = comb(m, 4) + w*comb(m-1, 3) - b*regular_cap(m)
            if deficit >= 70+9-b:
                continue
            if not w and m <= 13:
                small(m)
            else:
                assert w <= 1 and m >= 13
                records(m, w)
            print(m, "points,", w, "units, required bound", 70+9-b, "verified")


if __name__ == '__main__':
    verify()

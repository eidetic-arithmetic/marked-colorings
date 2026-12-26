"""Finite regressions for the circle construction and its categorical square.

Run with python3 -B check_rational_denominator.py. No third-party modules.
The tests use ordinary integer sets and enumerate supports, not LP optima.
"""

from itertools import combinations
from math import gcd


def intervals(p, k):
    return [frozenset((i+j) % p for j in range(k)) for i in range(p)]


def square(p, k):
    arc = intervals(p, k)
    adj = [sum(1 << j for j in range(p) if not a & arc[j]) for a in arc]
    maximal = set()
    for subset in range(1 << p):
        if subset.bit_count() < k:
            continue
        if any(subset >> i & 1 and subset & adj[i] for i in range(p)):
            continue
        maximal.add(frozenset(i for i in range(p) if subset >> i & 1))
    assert maximal == set(arc)

    # One member of 'maximal' on each diagonal. Check all cross edges
    # against every preceding diagonal, without using the step rule.
    cells = [[sum(1 << (i*p+(i+a) % p) for i in s) for s in arc]
             for a in range(p)]
    bad = [[0]*p for _ in range(p)]
    for a in range(p):
        for j, s in enumerate(arc):
            for i in s:
                for u in range(p):
                    if adj[i] >> u & 1:
                        bad[a][j] |= adj[(i+a) % p] << (u*p)

    def extend(a, banned, used):
        if a == p:
            yield used
            return
        for c, mask in zip(cells[a], bad[a]):
            if not banned & c:
                yield from extend(a+1, banned | mask, used | c)

    supports = set(extend(0, 0, 0))
    by_row = {sum(1 << (i*p+j) for i in s for j in range(p)) for s in arc}
    by_col = {sum(1 << (i*p+j) for j in s for i in range(p)) for s in arc}
    assert supports == by_row | by_col
    assert len(supports) == 2*p

    for a in range(4):
        for b in range(4):
            def distance(i, j):
                return sum((a if s in by_row else b)
                           for s in supports if s >> i & 1 and not s >> j & 1)
            assert distance(0, 1) == b
            assert distance(p, p+k) == k*b
    return len(supports)


def transfer(p, k, t):
    exterior = set(range(3*t, p*t))
    arc = intervals(p, k)
    fixed = [a for a in arc if a.isdisjoint({0, 1, 2})]
    assert set().union(*fixed) == set(range(3, p))
    left = set(range((p-k+1)*t, p*t))
    right = set(range(3*t, (k+2)*t))
    assert not left & right
    if p == 2*k+1:
        assert exterior == left | right
    else:
        for part in [left, right]:
            other = exterior-part
            covered = set()
            for a in fixed:
                reading = {i*t+j for i in a for j in range(t)}
                if reading <= other:
                    covered.update(reading)
            assert covered == other

    active = set(range(3*t))
    lists = [set(c) for c in combinations(active, t)]
    for c in lists:
        for before in lists:
            d = set(sorted(active-c-before)[:t])
            assert len(d) == t
            e = active-c-d
            x, yr = left | c, right | e
            xl, y = left | d, right | c
            assert not xl & yr and not xl & (right | before)
            assert x & y == c
            # A row next to c and 'before' has exactly the allowed
            # active symbols plus all of the left part.
            assert set(range(p*t)) - y - (right | before) - (exterior-left) == (
                left | (active-c-before))
    # All intermediate signal readings, including unions and the two
    # endpoints. Reverse the two exterior orders in the reference.
    z = set(range(t))
    signals = [c for c in lists if not c & z]
    anchor = set(range(t, 2*t))

    def reading(c, j, reverse=False):
        line = sorted(left, reverse=reverse)+sorted(c)+sorted(right, reverse=reverse)
        return set(line[(k-1-j)*t:(2*k-1-j)*t])

    for j in range(k):
        ref = reading(z, k-1-j, True)
        for c in signals:
            assert not reading(c, j) & ref
            for w in signals:
                union = reading(c, j) | reading(w, j)
                assert len((left | anchor) & union) == j*t+len(anchor & (c | w))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    cases = total = 0
    for p in range(3, 14):
        for k in range(1, (p+1)//2):
            if gcd(p, k) == 1:
                total += square(p, k)
                for t in (1, 2):
                    transfer(p, k, t)
                cases += 1
    print(cases, "coprime prices,", total, "maximum supports, transfers at t = 1, 2")

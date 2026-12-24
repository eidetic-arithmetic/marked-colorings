"""Verify the trace and capacity bounds for a heavy mark in heavy.md."""
from itertools import combinations
from math import comb as C

from large_thirteen import shadow


def extensions(n, family):
    """One extension per orbit fixing each previous set."""
    cells = {}
    for v in range(n-1):
        cells.setdefault(tuple(v in s for s in family), []).append(v)
    blocks = list(cells.values())

    def visit(i, need, chosen):
        if need == 0:
            if chosen not in family and all(chosen & t for t in family):
                yield chosen
        elif i < len(blocks):
            block = blocks[i]
            for j in range(min(need, len(block)) + 1):
                yield from visit(i+1, need-j, chosen | set(block[:j]))
    yield from visit(0, 5, set())


def covers(m, edges):
    """Four-sets meeting all the edges. Also used with five-set edges."""
    return sum((-1)**j*C(m-len(set().union(*part)), 4)
               for j in range(len(edges)+1) for part in combinations(edges, j))


def prefixes(n):
    """If at least four exceptions occur then any four share a triple."""
    m = n-4
    charge = C(m, 4)-C(m, 2)

    def visit(family):
        g = len(family)
        lost = C(n-1, 4) - covers(n-1, family)
        if lost >= charge + m:
            return
        if g == 3:
            if lost < charge + g and len(set.intersection(*family)) < 3:
                assert n in (14, 15)
                if n == 14:
                    assert len(set.intersection(*family)) == 2
                assert lost-3 >= {14: 157, 15: 270}[n]
                # Two exceptions share a quadruple. The third gets its own.
                assert any(len(s & t) == 4 for s, t in combinations(family, 2))
        if g == 4:
            assert len(set.intersection(*family)) >= 3
            return
        for s in extensions(n, family):
            visit(family + [s])
    visit([set(range(5))])


def graph(m):
    """Cover number three above threshold only occurs at m=10 with three edges."""
    def visit(edges):
        cap = covers(m, edges)
        if cap + m <= C(m, 2):
            return
        pair = next(({a, b} for a in (0, 1) for b in (2, 3)
                     if all({a, b} & e for e in edges)), None)
        if pair is None:
            assert len(edges) == 3 and cap + 3 <= C(m, 2) + (2 if m == 10 else 0)
            # A fourth edge is needed even though no pair remains.
        # Up to two new vertices, placed immediately after the used ones.
        last = max(set.union(*edges))
        for a, b in combinations(range(min(m, last+3)), 2):
            e = {a, b}
            if e not in edges and (pair is None or not e & pair):
                visit(edges + [e])
    visit([{0, 1}, {2, 3}])


def capacity(n, h, w, tied, T):
    """Test the two incidence counts, with the mark at x of weight h."""
    m, q = n-4, w-h
    b = n-9+w
    A, B = C(n-1, 4), C(n-2, 3)
    K = A-C(m, 4)+C(m, 2)
    assert K <= T[3]
    if tied:
        assert 2*h <= w and 2+w-2*h <= 5
        Z = T[4]
    elif n == 14 or h <= 4+q:
        Z = T[3]
    elif n >= 16 and h <= 5+q:
        Z = max(K, T[2])
    elif n >= 17:
        Z = max(K, T[1])
    else:
        assert n in (15, 16) and h > n-11+q and q <= 5
        Z = K
    assert Z <= T[4]
    # HM classes have ordinary centers when at most five points are marked.
    limit = n-13 if n <= 28 and (tied or q <= 4) else b
    total = C(n, 5)+w*A
    link = (h+1)*A+q*B
    for u in range(limit+1):
        for r in range(b-u+1):
            j = b-u-r
            if j*Z + r*T[4] + u*T[5] < total:
                continue
            left = max(0, n-1-u-r)
            assert j*Z+r*(B+m)+u*(B+1) < link+C(left, 5), (n, h, w, tied, j, r, u)


def verify(caps, outside):
    count = 0
    for n in range(14, 37):
        T = caps(n)
        A = C(n-1, 4)
        m = n-4
        if n >= 15:
            assert all(shadow(g, n-6, 4)-g >= C(m, 4)-C(m, 2)
                       for g in range(m+1, C(m, 2)))
            prefixes(n)
            graph(m)
        assert C(n-3, 3) > m
        assert T == sorted(T)
        for w in range(7, 1+(A*(n-9)-C(n, 5))//(A-T[5])):
            b = n-9+w
            f = outside(b, 1)
            if (b-f)*T[5]+f*T[4] < C(n, 5)+w*A:
                continue
            assert w <= 16
            for h in range(7, w+1):
                if n == 14 and w-h < 2:
                    continue
                for tied in ([False, True] if 2*h <= w else [False]):
                    capacity(n, h, w, tied, T)
                    count += 1
    print('heavy mark exclusions', count)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import caps, outside
    verify(caps, outside)

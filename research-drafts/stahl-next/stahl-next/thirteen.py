"""Degree and shadow checks for the thirteen-point theorem. See thirteen.md."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb as C

from large_thirteen import shadow

K = cache(shadow)


def high_diversity():
    # Any f >= 384 with g >= 122 would have maximum degree at most 202.
    for g in range(122, 496):
        assert 495-K(g, 7, 4) <= 202 or K(g, 7, 4)-g > 111
    for f in range(384, 496):
        # Degree variance on 13 points, times 25*1287*13.
        lower = 13*330*(66*f*f-10*1287*f)
        upper = 25*1287*(13*202-5*f)*(5*f-13*(f-288))
        assert lower > upper


def two_point_shadow(g, d, b, r, k=7):
    # d,b degrees in the exceptions, r codegree.
    a, c, u = d-r, b-r, g-d-b+r
    return (max(K(r, k, 4), K(a, k-1, 4), K(c, k-1, 4), K(u, k-2, 4))
            + max(K(a, k-1, 3), K(u, k-2, 3))
            + max(K(c, k-1, 3), K(u, k-2, 3))
            + K(u, k-2, 2))


def force_points(g, limit, miss, need, points=12, slopes=((0, 0), (1, 5), (4, 5))):
    """At least need points occur in at least g-miss exceptions each."""
    D = g+limit
    k = points-5  # complement size on the ground off the center

    def lower(d):
        return K(g-d, k-1, 3)

    possible = [d for d in range(g+1)
                if max(K(d, k, 4), K(g-d, k-1, 4))+lower(d) <= D]
    high = [d for d in possible if d >= g-miss]
    low = [d for d in possible if d < g-miss]
    for t in range(need):
        for top in combinations_with_replacement(high, t):
            for d in low:  # largest of the other degrees
                total = 5*g-sum(top)-d
                if (points-1-t)*d < total:
                    continue
                n = points-1-t
                pairs = [(b, r) for b in low if total-(n-1)*d <= b <= d
                         for r in range(max(0, d+b-g), b+1)
                         if two_point_shadow(g, d, b, r, k) <= D]
                # The remaining codegrees sum to at most 4d. See size-375.md.
                if not pairs or n*min(r for b, r in pairs) > 4*d:
                    continue
                room = 4*D-sum(map(lower, top))-lower(d)
                assert any((points-1-t)*min(lower(b)-x*b-y*r for b, r in pairs)
                           > room-x*total-y*(4-t)*d
                           for x, y in slopes), (g, limit, top, d)


@cache
def masks(points, k):
    return [sum(1 << x for x in s) for s in combinations(range(points), k)]


@cache
def short_data(points, k):
    sets = masks(points, 5)
    forbid = {s: sum(1 << i for i, a in enumerate(masks(points, 4)) if not s & a)
              for s in sets}
    return sets, forbid, {s: [a for a in masks(points, k) if s & a == a] for s in sets}


def small(g, limit, k, miss, points=12, also=None):
    """A k-set misses at most miss exceptions, or the optional cover works."""
    bound = g+limit
    sets, forbid, inside = short_data(points, k)
    nodes = 0

    def visit(family, lost, pool):
        nonlocal nodes
        nodes += 1
        if len(family)+len(pool) < g:
            return
        if len(family) == g:
            counts = Counter(a for s in family for a in inside[s])
            assert max(counts.values()) >= g-miss or (also and also(family)), (g, limit, family)
            return
        if len(family) >= 3:
            # A core working on all remaining candidates also works on any subset.
            if also and also(family+pool):
                return
            cores = inside[family[0]]
            if also:
                cores = {a for s in family[:miss+1] for a in inside[s]}
            for a in cores:
                if sum(s & a != a for s in family+pool) <= miss:
                    return
        cells = [sum(1 << i for i, s in enumerate(family) if s >> v & 1)
                 for v in range(points)]
        seen = set()
        for s in pool:
            key = tuple(sorted(cells[v] for v in range(points) if s >> v & 1))
            if key in seen:
                continue
            seen.add(key)
            new = lost | forbid[s]
            size = new.bit_count()
            cap = min(bound, 2*size-lost.bit_count())
            tail = [x for x in pool if x != s and x & s
                    and (lost | forbid[x]).bit_count() <= size
                    and (new | forbid[x]).bit_count() <= cap]
            visit(family+[s], new, tail)

    visit([31], forbid[31], [s for s in sets if s != 31 and s & 31])
    return nodes


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    high_diversity()
    for limit, miss in [(106, 0), (111, 1)]:
        for g in range(17, 122):
            if K(g, 7, 4) > g+limit:
                continue
            if limit == 106:
                assert g <= 36 or g >= 104
            force_points(g, limit, miss, 3 if limit == 106 and g <= 36 else 2)
    for limit, start, k, miss in [(99, 6, 3, 1), (106, 9, 3, 3), (111, 9, 2, 2)]:
        count = sum(small(g, limit, k, miss) for g in range(start, 17))
        print(13, 'charge', limit, 'greedy prefixes', count)
    for w, z in [(4, 4), (5, 4), (5, 5), (6, 6), (7, 6), (7, 7)]:
        for j in range(5, 8):
            room = 693-(w+4-j)*(53 if z <= 5 else 34)-90*j
            if room < 0:
                continue
            if w > z:
                assert j == 5 and room < 4*10
            elif j == 5:
                assert room < 5*17 and room < 4*22
            else:
                assert room < 4*17


if __name__ == '__main__':
    verify()

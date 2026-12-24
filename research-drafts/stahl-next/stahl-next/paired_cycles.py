"""Avoid eighteen sites at thirteen points. See paired-cycles.md."""
from collections import Counter
from functools import cache
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from math import comb as C

from few_units import hm_bound, profiles, restriction, total
from link import types
from retained_fourteen import allowances


def cycles():
    # Vertex 12 is free. Each block is {2i, 2i+1}. Fix reversal.
    for p in permutations(range(6)):
        if p[0] < p[-1]:
            for bits in product(range(2), repeat=6):
                yield [2*i+(j ^ u) for i, j in zip(p, bits) for u in (0, 1)]+[12]


def partners(a):
    # Relative to a site taking the low endpoint of each of the first a pairs
    # and the free point if a=4, orbit representatives of retained sites.
    for same in range(a+1):
        for opposite in range(a+1-same):
            for extra in range(6-a+1):
                k = same+opposite+extra
                if k in (4, 5):
                    yield ({2*i for i in range(same)}
                           | {2*i+1 for i in range(same, same+opposite)}
                           | {2*i for i in range(a, a+extra)}
                           | ({12} if k == 4 else set()))


def overlaps():
    # Count cycles making both sites stable.
    counts = {}
    for a in (5, 4):
        first = set(range(0, 2*a, 2)) | ({12} if a == 4 else set())
        others = list(partners(a))
        assert first in others
        joined = Counter()
        for i, row in enumerate(cycles()):
            edges = [(row[j-1], x) for j, x in enumerate(row)]
            if any(x in first and y in first for x, y in edges):
                continue
            for j, s in enumerate(others):
                if all(x not in s or y not in s for x, y in edges):
                    joined[j] += 1
        assert i+1 == 23040
        counts[a] = joined[others.index(first)]
        for b in (4, 5):
            counts[a, b] = min(joined[j] for j, s in enumerate(others)
                               if 5-int(12 in s) == b and s != first)
    assert counts == {5: 6720, 4: 3360, (5, 5): 1440, (5, 4): 720,
                      (4, 5): 720, (4, 4): 192}
    assert 8*3360-6*720 < 23040 and 7*3360-6*192 < 23040
    return counts


def retain(n, k):
    return F(2**k*C(n//2, k), C(n, k))


def expectation():
    for k in (4, 5):
        weight = k-3
        assert weight*retain(12, k) == F(16, 33)
        for r in range(3):
            hit = r*(3-r)*retain(10, k-1)
            miss = C(3-r, 2)*retain(10, k)
            assert weight*(hit+miss)/3 <= F(16, 27)
    assert 18*F(16, 33) < 9 and 15*F(16, 27) < 9


@cache
def options(groups):
    if not groups:
        return {(0, 0, 0, 0)}
    g, t = groups[-1]
    args = options(groups[:-1])
    split = {(h+g, q, r, p) for h, q, r, p in args}
    if t >= 2:
        split |= {(h, q+(t == 4), r+(t == 3), p+(t == 2)) for h, q, r, p in args}
    if t == 3 and g == 4:
        split |= {(h, q+2, r, p) for h, q, r, p in args}
    if t == 3 and g >= 5:
        split |= {(h+1, q+1, r, p) for h, q, r, p in args}
    return split


def coverable(u, groups, j, forest):
    if any(forest(h+u, q, r, p) for h, q, r, p in options(groups)):
        return 'forest'
    h = u+sum(g for g, t in groups)
    if h <= (14 if j == 4 else 10):
        return 'random'
    if j == 4:
        if h <= 18:
            return 'eighteen'
        if any(t >= 3 and h-g <= 15 for g, t in groups):
            return 'triple'


def check_rows(caps, forest):
    rows = types(14, caps(14))
    # A four-edge tail may have two edges on each of two vertices.
    # Separate it from longer tails with just one edge off a vertex.
    high, other = [allowances((715-s, g, t) for (g, t, _), s in rows.items()
                              if (t < 4 or allow) and (t != 3 or g <= 4))
                   + allowances((715-s, g, t) for (g, t, _), s in rows.items()
                                if t == 3 and g >= 5) for allow in (False, True)]
    counts = Counter()
    for row in profiles(lambda d, i: d <= 1 and i+2*d <= 8):
        d, i, v, rest, j, slack = row
        if j != 4+(v is None) or restriction(v, rest, j) or hm_bound(d, i, v, rest):
            continue
        counts[j, 'rows'] += 1
        _, u, r, p = total(rest+((v,) if v else ()))
        if d+i == 6 and v and v.weight:
            u = int(v.hm > 0)
        for a in combinations_with_replacement(high, p):
            for b in combinations_with_replacement(other, r):
                if sum(l for l, g, t in a+b) > slack+123*p+103*r:
                    continue
                groups = tuple(sorted((g, t) for l, g, t in a+b))
                test = coverable(u, groups, j, forest)
                assert test, (row, u, groups)
                counts[j, test] += 1
    return sorted(counts.items())


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    print('thirteen, stable counts and minimum joint counts', overlaps())
    expectation()
    print('fourteen, ordinary cycle tests', check_rows(caps, forest))


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

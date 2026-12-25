"""The degree obstruction on eighteen points. See surplus-degrees.md."""
from collections import Counter
from itertools import combinations
from math import comb as C

from heavy import covers, extensions
from link import triangle
from thirteen import K


def triple(family):
    """Five-set witnesses whose complementary four-shadows total at most 938."""
    if C(17, 4)-covers(17, family) > 938:
        return
    if len(family) >= 3:
        assert len(set.intersection(*family)) >= 3
    if len(family) < 4:
        for site in extensions(18, family):
            triple(family+[site])


def two_vertices(edges):
    """At least 63 four-covers. If two vertices fail, only a matching of three."""
    price = covers(14, edges)
    if price < 63:
        return
    pair = next(({a, b} for a in (0, 1) for b in (2, 3)
                 if all({a, b} & e for e in edges)), None)
    if pair is None:
        assert len(edges) == 3 and price == 76
    last = max(set.union(*edges))
    for i, j in combinations(range(last+3), 2):
        e = {i, j}
        if e not in edges and (pair is None or not pair & e):
            two_vertices(edges+[e])


def near_triangle(caps):
    assert caps(18)[0] == 1298 < triangle(18)-3 == 1467
    assert C(17, 4)-1467 == 913
    lengths = [g for g in range(C(16, 4)//2+1)
               if K(g, 12, 4) <= min(913+g, C(16, 4)-g)]
    assert lengths == [*range(16), *range(22, 26), *range(88, 92), *range(452, 456)]
    for g in lengths:
        if g <= 25:
            continue
        bound, required = (13, 3) if g <= 91 else (91, 2)
        for d in range(bound+1, g):
            assert max(K(d, 12, 4), K(g-d, 11, 4))+K(g-d, 11, 3) > 913+g
        assert (required-1)*g+(18-required)*bound < 5*g
    assert 2*C(12, 4)-C(7, 4) > 938
    triple([set(range(5))])
    two_vertices([{0, 1}, {2, 3}])


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    near_triangle(caps)
    H, F, J = caps(18)[5], caps(18)[4], triangle(18)
    assert 4*H+11*F+4*J == C(18, 5)+10*C(17, 4)-2
    base = H-caps(17)[5], F-caps(17)[4], J-triangle(17)
    assert base == (395, 350, 287)
    assert F-2-350 == 1370 and C(16, 3)+2-350 == 212
    assert C(16, 3)-C(12, 3)+C(11, 2)+1-350 == 46
    assert C(17, 4)+10*C(16, 3)-4*395-11*350-4*287 == 1402
    assert C(17, 4)-C(15, 4)-287 == 2*364
    assert C(17, 4)-C(14, 4)-287 == 3*364
    assert C(16, 3)+C(14, 2)-287 == 364
    choices = Counter()
    for a in range(12):
        for q in range(12-a):
            for l in range(12-a-q):
                for b in range(13):
                    delta = 1370*a+212*q+46*l+364*b-1402
                    if -5 <= delta <= 3:
                        choices[a, q, l, b] += 1
    assert choices == {(0, 1, 10, 2): 1}
    print('eighteen, ordinary degree choices', list(choices))


if __name__ == '__main__':
    from five import caps
    verify(caps)

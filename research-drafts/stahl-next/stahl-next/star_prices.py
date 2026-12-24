"""Independent sets with prescribed groups of incident edges. See star-prices.md."""
from functools import cache
from math import comb as C


@cache
def lines(m, k):
    """Supporting lines through balanced disjoint unions of cliques."""
    points = []
    for j in range(k-1, m+1):
        a, r = divmod(m, j)
        e = j*C(a, 2)+r*a
        i = sum(C(r, t)*C(j-r, k-t)*(a+1)**t*a**(k-t) for t in range(k+1))
        points.append((e, i))
    return tuple((v-u, b-a, u*b-v*a) for a, u in points for b, v in points
                 if a < b and u >= v
                 and all((y-u)*(b-a) >= (v-u)*(x-a) for x, y in points))


@cache
def independent(m, e, k=5):
    if m < k:
        return 0
    return max([0]+[(s*e+h+d-1)//d for s, d, h in lines(m, k)])


@cache
def stars(m, e, a, b):
    """At least a disjoint groups of five edge copies and b groups of four."""
    assert a >= 0 and b >= 0 and 5*a+4*b <= e
    if a+b == 0 or m < 5:
        return independent(m, e)
    t = 5 if a else 4
    x, y = (a-1, b) if a else (a, b-1)

    def split(d):
        hit = d-t
        left = max(0, x-hit), max(0, y-max(0, hit-x))
        return stars(m-1, e-d, *left)+independent(m-1-d, e-d, 4)

    best = min(split(d) for d in range(t, e+1))
    if a:
        best = max(best, stars(m, e, a-1, b+1))
    if b:
        best = max(best, stars(m, e, a, b-1))
    return best


def floor(m, lo, hi, price, edge, five, four):
    """Price per independent set and per edge, discounts per group."""
    assert 0 <= lo <= hi and min(price, edge, five, four) >= 0
    bounds = []
    for e in range(lo, min(hi, 45)+1):
        for a in range(e//5+1):
            for b in range((e-5*a)//4+1):
                bounds.append(price*stars(m, e, a, b)+edge*e-five*a-four*b)
    if hi > 45:
        for e in (max(lo, 46), hi):
            bounds.append(edge*e-max(five*e//5, four*e//4))
    return min(bounds)

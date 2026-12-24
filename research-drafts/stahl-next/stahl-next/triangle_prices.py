"""Nonneighbor recursion with a priced triangle count. See thirtyfour.md."""
from functools import cache
from math import comb as C

from forty import balanced


@cache
def plain8(m, k, t):
    """Minimum of 8 I_k + 2t E by cloning."""
    return min(8*a[k]+2*t*(C(m, 2)-a[2]) for a in balanced(m))


@cache
def charged8(m, t):
    """Lower bound on 8(I_3 + T) + 2t E from the degree identity."""
    if m == 0:
        return 0
    return 8*C(m, 3)+m*min(8*C(d, 2)+(t-4*(m-2))*d for d in range(m))


@cache
def fourth(m, u, v):
    """Lower bound on I_4 + u E + v T, rounded down."""
    best = plain8(m, 4, 4*u)//8
    if m < 5 or not v:
        return best
    den = 4*(m-3)
    for t in range(min(4*(m-2), 16*v//3)+1):
        # x = t/4 per child edge. Charge at most one per child triangle.
        num = min(den, 16*v-3*t)
        bound = min(
            num*charged8(m-1-d, t)+(den-num)*plain8(m-1-d, 3, t)
            + den*(2*t*d*d+(16*u-m*t)*d)
            for d in range(m))
        best = max(best, m*bound//(32*den))
    return best


@cache
def fifth10(m, d, u, v):
    """Ten times the local lower bound at a vertex of degree d."""
    return 2*fourth(m-1-d, u, v)+u*d*(2*d-m)


def lower(m, scale, edge, shortage, triangle, mix):
    """Price independent five-sets, edges, degree deficits and triangles."""
    assert all(min(r) >= 0 for r in mix)
    assert sum(w for u, v, w in mix) == scale
    assert sum((3*u+(m-3)*v)*w for u, v, w in mix) <= 5*triangle
    return m*min(
        sum(w*fifth10(m, d, u, v) for u, v, w in mix)
        + 5*edge*d-10*shortage*max(0, 4-d)
        for d in range(m))//10


def charge(kind, t, k, e, triangle, close):
    """Two upper bounds on triangles, from wedges and from closing edges."""
    if kind == 'triangle':
        wedges = int(e == 3)
    elif t == 5 and k == 0:
        wedges = 0
    else:
        wedges = C(e, 2)
    if t == 5:
        return (triangle-close)*wedges
    factor = 4 if t < 4 else int(k > 0)
    return triangle*wedges+close*factor*e

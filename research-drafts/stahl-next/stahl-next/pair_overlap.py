"""Repeated hits, monochromatic pairs and triangles. See pair-overlap.md."""
from functools import cache
from math import comb as C

from paired_marks import independent, pairs_in_boxes, waste4


@cache
def none(m, r, e, cap):
    """Three payments needed. Keep the excess on triples with repeated hits."""
    raw = 3*C(m, 3)-r*C(m-1, 2)-(m-2)*e
    if r <= 4:
        return max(0, raw)
    best = 3*C(m, 3)
    for c in range((r+3)//4, r+1):
        s, j = m-c, r-c
        h = 6*s+cap
        extra = j*C(c-1, 2)+C(s, 2)*max(0, r-3*c)
        extra += s*(C(j, 2) if j <= c else j*(c-1)-C(c, 2))
        if raw+extra >= best:
            continue
        for t in range(min(e, h, s*(m-1))+1):
            cost = (c-2)*(e-t)+pairs_in_boxes(s, max(0, 2*t-h))
            best = min(best, raw+extra+cost)
        if best <= 0:
            return 0
    return best


@cache
def triangles(s, g):
    if s < 3:
        return 0
    d, j = divmod(2*g, s)
    return max(0, (s*d*d+j*(2*d+1)-s*g+2)//3)


@cache
def mixed(s, c, e, cap):
    """Two payments needed. Every triangle on the unhit vertices costs one."""
    if s < 2:
        return 0
    h = 6*s+cap
    best = 2*C(s, 3)+c*C(s, 2)
    for g in range(min(C(s, 2), e, h//2)+1):
        k = min(s*c, e-g, h-2*g)
        a = 2*C(s, 3)-(s-2)*g+triangles(s, g)
        b = c*(C(s, 2)-g)-(s-1)*k+pairs_in_boxes(c, k)
        best = min(best, max(0, a)+max(0, b))
    return best


@cache
def shortage(m, q, r, e, cap):
    if q == 0:
        return none(m, r, e, cap)
    if q == 1:
        raw = 2*C(m, 3)-r*C(m-1, 2)+C(r, 3)-(m-2)*e
        return max(raw, min(mixed(m-r+j, r-2*j, e, cap) for j in range(r//2+1)))
    if q == 2:
        s = m-r
        return independent(s, min(e, (6*s+cap)//2))
    assert q == 3
    return 0


@cache
def credit(m, q, r, e, cap, scale=10):
    """Return shortage, four times excess and the allowance for group overlap."""
    assert 0 <= scale <= m-3 and 0 <= r <= m
    need = shortage(m, q, r, e, cap)
    excess = waste4(m, q, r, e, need)
    limit = 3*r*scale//2
    if r == m:
        return need, excess, limit
    raw = (3-q)*C(m, 3)-r*C(m-1, 2)-(m-4)*e
    if q == 1:
        raw += C(r, 3)-max(0, scale+r-m)*(3*r//2)
    # The actual discount lies in [-2e, limit]. The two affine bounds
    # on the shortage cross at need-raw.
    need = max(need, raw-2*e)
    return need, excess, min(limit, need-raw)


def discount(z, kind, t, k, scale=10):
    """Sum of scale times within-group pairs less the edge correction."""
    u = t-k
    if kind == 'marked':
        return scale*(z-1-k)*C(u, 2)
    if kind == 'ordinary':
        return -C(z-k, 2)*(2*u-C(u, 2))
    assert kind == 'triangle'
    return scale*k*(z-k)*C(u, 2)-C(z-k, 2)*(2*C(u, 2)-2*(k == 0))

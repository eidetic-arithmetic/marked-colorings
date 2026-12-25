"""Lower bounds on unforced payments through two unit marks. See paired-marks.md."""
from functools import cache
from math import comb as C

from triangle_prices import plain8


def pairs_in_boxes(boxes, balls):
    """Minimum sum of binomial(k,2) at fixed sum of the k's."""
    if not boxes:
        assert not balls
        return 0
    q, r = divmod(balls, boxes)
    return boxes*C(q, 2)+r*q


@cache
def none(m, r, e, cap):
    """Three payments needed. Remove triples where all vertices are hit."""
    base = 3*C(m, 3)-r*C(m-1, 2)-(m-2)*e
    if r <= 4:
        return max(0, base)
    best = 3*C(m, 3)
    for c in range((r+3)//4, r+1):
        s = m-c
        h = 6*s+cap
        # t edges touch the s unhit vertices. At least 2t-h go across.
        fixed = base+(r-c)*C(c-1, 2)
        if fixed >= best:
            continue
        for t in range(min(e, h, s*(m-1))+1):
            best = min(best, fixed+(c-2)*(e-t)+pairs_in_boxes(s, max(0, 2*t-h)))
        if best <= 0:
            return 0
    return best


@cache
def mixed(s, c, e, cap):
    """Two payments needed, with s unhit and c hit at most once."""
    if s < 2:
        return 0
    h = 6*s+cap
    best = 2*C(s, 3)+c*C(s, 2)
    for g in range(min(C(s, 2), e, h//2)+1):
        k = min(s*c, e-g, h-2*g)
        a = 2*C(s, 3)-(s-2)*g
        b = c*(C(s, 2)-g)-(s-1)*k+pairs_in_boxes(c, k)
        best = min(best, max(0, a)+max(0, b))
    return best


@cache
def independent(s, e):
    if s < 3:
        return 0
    return max(plain8(s, 3, 4*p)//8-p*e for p in range(s-1))


@cache
def shortage(m, q, r, e, cap):
    """The argument r may be truncated at m, where every bound is zero."""
    if q == 0:
        return none(m, r, e, cap)
    if q == 1:
        raw = 2*C(m, 3)-r*C(m-1, 2)+C(r, 3)-(m-2)*e
        return max(raw, min(mixed(m-r+b, r-2*b, e, cap) for b in range(r//2+1)))
    if q == 2:
        s = m-r
        return independent(s, min(e, (6*s+cap)//2))
    assert q == 3
    return 0


def waste4(m, q, r, e, need):
    return max(0, 4*(need+(q-3)*C(m, 3)+e*(m-4))+r*(C(m, 3)-C(m-4, 3)))


def minimum(m, lo, hi, cap, y, prices):
    """Multiply all pair prices by four until the final division."""
    qprice, rprice, edge, extra, high, low = prices
    if not any(prices):
        return 0
    best = None
    for q in range(4):
        for r in range(m+1):
            cost = q*qprice+r*rprice+high*max(0, r-20)+low*max(0, 8-r)
            least = 0 if r == m else max(0, lo-4*r)
            for e in range(least, hi+1):
                if best is not None and 4*(cost+e*edge) >= best:
                    break
                need = shortage(m, q, r, e, min(cap, 2*hi))
                bill = 4*(cost+e*edge+extra*need)+y*waste4(m, q, r, e, need)
                if best is None or bill < best:
                    best = bill
    return best//4


def charge(z, kind, t, k, prices):
    """Pair counts summed over all pairs of marks, all of weight one."""
    qprice, rprice, edge, _, _, low = prices
    u = t-k
    hit = C(z, 2)-C(z-k, 2)
    if kind == 'ordinary':
        return hit*rprice+C(z-k, 2)*u*edge
    if kind == 'marked':
        return k*qprice+(z-1-k)*u*rprice+(low*k*u+1)//2
    assert kind == 'triangle'
    return (C(k, 2)*qprice+(hit-C(k, 2))*u*rprice+C(z-k, 2)*C(u, 2)*edge
            +low*(k == 2))

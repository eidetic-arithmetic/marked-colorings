"""Layer bounds with a shared limit on triangles. See Upper-26.md."""

from functools import cache, lru_cache
from math import comb as C

from laminar import L
from pair_overlap import triangles
from paired_marks import independent, pairs_in_boxes
from upper_layers import credit, hit, pack, residual, thinned, tri


@cache
def unhit(s, e, limit):
    """Independent triples on s points with at most e edges and limit triangles."""
    if s < 3:
        return 0
    top = min(e, C(s, 2))
    while triangles(s, top) > limit:
        top -= 1
    return max(independent(s, top),
               min(C(s, 3)-(s-2)*g+pairs_in_boxes(s, 2*g)-limit for g in range(top+1)))


@cache
def saturated(m, h, b, bonus):
    """The original endpoint bound plus the bonus for lost same-color wedges."""
    u = m-h-sum(b)
    assert u >= 6
    c = m-u
    w = (m-4)*h-C(h+1, 2)+C(sum(b), 2)-sum(C(j, 2) for j in b)
    rates = []
    for l in range(1, 6):
        for t in range(1, min(l, c)+1):
            missed = pack(u, b, hit, l-t, t)
            lost = C(l, 2)-C(l-t, 2)
            rates.append((hit(m, l)-missed-l*w+bonus*lost)//t)
        for t in range(min(l, c-1)+1):
            missed = hit(u+b[-1], l-t+min(t, b[-1]-1)) if b else 0
            rates.append((hit(m, l)-missed-l*w+bonus*C(l, 2))//(l+t))
    for t in range(1, min(3, c)+1):
        missed = pack(u, b, tri, 3-t, t)
        rates.append((tri(m, 3)-missed-3*w+2*bonus)//(2*t))
    return w, max(0, min(rates, default=0))


@cache
def alternatives(m, c, same, bonus):
    """If same > 0, two groups of that size coincide."""
    total = sum(j*a for j, a in enumerate(c, 1))
    largest = max((j for j, a in enumerate(c, 1) if a), default=0)
    pay = sum(a*L(m+1, j) for j, a in enumerate(c, 1))-2*C(m, 4)
    smaller = thinned(m, c) if total > m-6 else 0
    if same:
        assert c[same-1] >= 2
        c = tuple(a-2*(j == same) for j, a in enumerate(c, 1))
        hs = [same] if total <= m+same else ()
    else:
        hs = range(max(0, total-m), min(4, total//2, total-largest)+1)
    choices = []
    for h in hs:
        u, v = m-total+h, total-2*h
        local = set()
        for b in residual(c, 2*(h-same)):
            base = pay+2*C(u, 4)+sum(C(u+j, 4)-C(u, 4) for j in b)
            w, rate = saturated(m, h, b, bonus) if u >= 6 else (smaller, 0)
            local.add((base, w, rate))
        for a, w, l in local:
            if not any(x <= a and y <= w and z <= l and (x, y, z) != (a, w, l)
                       for x, y, z in local):
                choices.append((u, v, a, w, l))
    return tuple(choices)


@lru_cache(100000)
def incident(u, v, e, rate, bonus, limit):
    """Minimize over g. The result is indexed by exposed endpoint count."""
    losses = []
    for g in range(e+1):
        if g > C(u, 2) or triangles(u, g) > limit:
            losses.append(10**8)
            continue
        raw = g*max(0, u-2)-C(u, 3)+unhit(u, g, limit)
        losses.append(max(min(bonus, v)*raw, v*raw-2*g*max(0, v-bonus)))
    assert losses[0] == 0 and all(i <= j for i, j in zip(losses, losses[1:]))
    least = [e*rate]
    for g in range(1, e+1):
        least.append(min(least[-1], losses[g]+(e-g)*rate))
    return tuple(reversed(least))+tuple(rate*x for x in range(e+1, 2*e+1))


@cache
def change(m, u, e, g, bonus):
    """Minimum color payments off U, less the full bonuses."""
    if not e:
        return 0
    return min(hit(m, l)-hit(u, k)-bonus*(2*l-C(l, 2))
               +(min(0, m-(u if k == 3 else 4)-bonus) if l == 3 else 0)
               +change(m, u, e-l, g-k, bonus)
               for l in range(1, min(5, e)+1)
               for k in range(max(0, g+l-e), min(g, l)+1))


@lru_cache(50000)
def triples(u, v, g, limit):
    costs = [unhit(i, g, limit) for i in range(u+1)]
    assert all(costs[i] <= costs[i+1] for i in range(u))
    assert all(2*costs[i] <= costs[i-1]+costs[i+1] for i in range(1, u))
    out = [0]
    for s in range(1, u*v+1):
        a, b = divmod(s, v)
        out.append((v-b)*costs[a]+(b*costs[a+1] if b else 0))
    return tuple(reversed(out))


@lru_cache(50000)
def off_unhit(m, u, v, e, bonus, limit):
    out = [10**8]*(2*e+1)
    for g in range(min(e, C(u, 2))+1):
        if triangles(u, g) > limit:
            break
        h = e-g
        cost = 2*C(u, 4)+change(m, u, e, g, bonus)
        missing = triples(u, v, g, limit)
        for x in range(h, 2*h+1):
            out[x] = min(out[x], cost+missing[min(u*v, 2*h-x)])
    for x in range(2*e-1, -1, -1):
        out[x] = min(out[x], out[x+1])
    return tuple(out)


@lru_cache(200000)
def mixed(s, c, e, high, limit):
    """Two bounds on the shortage with one fixed color."""
    if s < 2:
        return 0, 0
    h = 4*s+high
    best = extra = 2*C(s, 3)+c*C(s, 2)
    for g in range(min(C(s, 2), e, h//2)+1):
        tt = triangles(s, g)
        if tt > limit:
            continue
        k = min(s*c, e-g, h-2*g)
        a = 2*C(s, 3)-(s-2)*g+tt
        b = c*(C(s, 2)-g)-(s-1)*k+pairs_in_boxes(c, k)
        best = min(best, max(0, a)+max(0, b))
        extra = min(extra, max(0, 2*C(s, 3)-(s-4)*g)+max(0, b))
    return best, extra


@lru_cache(400000)
def pair_credit(m, q, r, e, high, limit):
    """Basic bound, credit breakpoint, and the increment from induced color counts."""
    need, disc = credit(m, q, r, e, high)
    if r == m:
        return need, disc, 0
    raw = est = (3-q)*C(m, 3)-r*C(m-1, 2)-(m-4)*e
    if q == 1:
        basic, extra = map(min, zip(*(mixed(m-r+j, r-2*j, e, high, limit)
                                     for j in range(r//2+1))))
        need = max(need, basic)
        raw = max(raw+C(r, 3), extra)
        est += C(r, 3)-max(0, 10+r-m)*(3*r//2)
    if q == 2:
        need = max(need, unhit(m-r, min(e, (4*(m-r)+high)//2), limit))
    return need, min(need-est, 15*r), min(0, need-raw)

"""One- and two-mark counts for Upper-Layers.md. Only integer arithmetic."""

from functools import cache, lru_cache
from math import comb as C

from laminar import L
from paired_marks import independent, pairs_in_boxes
from pair_overlap import triangles


def hit(s, j):
    """Four-sets containing the center and at least one of j leaves."""
    return C(s-1, 3) - C(s-1-j, 3)


def tri(s, j):
    """Four-sets meeting a set of j <= 3 points in at least two."""
    return C(j, 2)*C(s-2, 2) - 2*(s-3)*(j == 3)


def pack(u, b, f, p, t):
    """Maximize the unsaturated count. p vertices outside all groups, t inside."""
    # An inside vertex on a double hit can be moved onto a free single hit
    # or, when those are exhausted, to a free outside vertex.
    extra = max(0, t-sum(b))
    p += extra
    t -= extra
    initial = f(u, p)
    layers = {0: initial}
    for j in b:
        layers = {
            i: max(value + f(u+j, p+i-a) - initial for a, value in layers.items()
                   if 0 <= i-a <= j)
            for i in range(min(t, max(layers)+j)+1)
        }
    return layers[t]


@cache
def saturated(m, h, b):
    """Base per edge, then extra per incident endpoint on the hit set."""
    u = m-h-sum(b)
    assert u >= 6
    c = m-u
    w = (m-4)*h - C(h+1, 2) + C(sum(b), 2) - sum(C(j, 2) for j in b)
    rates = []
    for l in range(1, 6):
        # Outside center, t leaves inside.
        for t in range(1, min(l, c)+1):
            missed = pack(u, b, hit, l-t, t)
            rates.append((hit(m, l)-missed-l*w)//t)
        # Inside center, t leaves inside. Only one single-hit group can help.
        for t in range(min(l, c-1)+1):
            missed = hit(u+b[-1], l-t+min(t, b[-1]-1)) if b else 0
            rates.append((hit(m, l)-missed-l*w)//(l+t))
    for t in range(1, min(3, c)+1):
        missed = pack(u, b, tri, 3-t, t)
        rates.append((tri(m, 3)-missed-3*w)//(2*t))
    return w, max(0, min(rates, default=0))


@cache
def residual(c, n):
    """All possible group sizes on the single hits after removing n entries."""
    if not n:
        return frozenset([tuple(j for j, a in enumerate(c, 1) for _ in range(a))])
    ans = set()
    for i, a in enumerate(c):
        if a:
            d = list(c)
            d[i] -= 1
            if i:
                d[i-1] += 1
            ans.update(residual(tuple(d), n-1))
    return frozenset(ans)


@cache
def thinned(m, c):
    """The order-28 bound on a list thinned to total at most m-6."""
    a = [j for j, n in enumerate(c, 1) for _ in range(n)]
    while sum(a) > m-6:
        a[a.index(max(a))] -= 1
    a.sort(reverse=True)
    r = sum(a)
    def edge(h):
        ans = (m-4)*h-C(h+1, 2)
        left = r-2*h
        for size in a:
            k = min(left, size)
            left -= k
            ans += k*left
        return ans
    return min(edge(h) for h in range(1+r//2))


@cache
def alternatives(m, c, same):
    """Undominated group bills for h double hits, allowing a prescribed repeat."""
    total = sum(j*a for j, a in enumerate(c, 1))
    largest = max((j for j, a in enumerate(c, 1) if a), default=0)
    pay = sum(a*L(m+1, j) for j, a in enumerate(c, 1))-2*C(m, 4)
    smaller = thinned(m, c) if total > m-6 else 0
    if same:
        assert c[0] >= 2
        c = (c[0]-2, *c[1:])
        hs = [1] if total <= m+1 else ()
    else:
        hs = range(max(0, total-m), min(4, total//2, total-largest)+1)
    choices = []
    for h in hs:
        u, v = m-total+h, total-2*h
        local = set()
        for b in residual(c, 2*(h-same)):
            base = pay + 2*C(u, 4) + sum(C(u+j, 4)-C(u, 4) for j in b)
            w, rate = saturated(m, h, b) if u >= 6 else (smaller, 0)
            local.add((base, w, rate))
        for a, w, l in local:
            if not any(x <= a and y <= w and z <= l and (x, y, z) != (a, w, l)
                       for x, y, z in local):
                choices.append((u, v, a, w, l))
    return tuple(choices)


@lru_cache(100000)
def incident(u, v, e, rate, bonus):
    """Lower bounds before subtracting 2*e*bonus, indexed by exposure."""
    losses = []
    for g in range(e+1):
        raw = g*max(0, u-2) - C(u, 3) + independent(u, g)
        losses.append(max(min(bonus, v)*raw, v*raw-2*g*max(0, v-bonus)))
    assert losses[0] == 0 and all(i <= j for i, j in zip(losses, losses[1:]))
    # Minimize losses[g]+rate*max(x,e-g), 0 <= g <= e.
    # Above g=e-x, moving left to that boundary cannot increase the cost.
    least = [e*rate]
    for g in range(1, e+1):
        least.append(min(least[-1], losses[g]+(e-g)*rate))
    return tuple(reversed(least)) + tuple(rate*x for x in range(e+1, 2*e+1))


def unit(m, c, same, s, lo, hi, high, low, bonus):
    """Waste after dropping the fixed per-color bonus, or None if impossible."""
    best = None
    e = max(0, lo-s)
    for u, v, a, w, l in alternatives(m, c, same):
        xi = min(2*e, max(0, 2*(m-u)-low-2*s, 2*e-4*u-high))
        cost = a+min(e*(w-2*bonus), (hi-s)*(w-2*bonus))
        cost += incident(u, v, e, l, bonus)[xi]
        if not bonus and lo <= 65 and u >= 6:
            reduced = min(2*e, max(0, 2*(m-u)-low-2*s-2*(hi-lo), 2*e-4*u-high))
            pay = sum(n*L(m+1, j) for j, n in enumerate(c, 1))-2*C(m, 4)
            cost = max(cost, pay+off_unhit(m, u, v, e)[reduced])
        if best is None or cost < best:
            best = cost
    return best


def groups(m):
    """All actual group lists have at most m+4 entries, counted with multiplicity."""
    for a in range(m+5):
        for b in range((m+4-a)//2+1):
            for d in range((m+4-a-2*b)//3+1):
                for f in range((m+4-a-2*b-3*d)//4+1):
                    yield a, b, d, f


def credit(m, q, r, e, high):
    """Shortage on triples, and the discount breakpoint. Degree threshold four."""
    need = shortage(m, q, r, e, high)
    if r == m:
        assert need == 0
        return need, 15*r
    raw = (3-q)*C(m, 3)-r*C(m-1, 2)-(m-4)*e
    if q == 1:
        raw += C(r, 3)-max(0, 10+r-m)*(3*r//2)
    need = max(need, raw-2*e)
    return need, min(15*r, need-raw)


@cache
def shortage(m, q, r, e, high):
    if q == 0:
        raw = 3*C(m, 3)-r*C(m-1, 2)-(m-2)*e
        if r <= 4:
            return max(0, raw)
        best = 3*C(m, 3)
        for c in range((r+3)//4, r+1):
            s, j = m-c, r-c
            h = 4*s+high
            extra = j*C(c-1, 2) + C(s, 2)*max(0, r-3*c)
            extra += s*(C(j, 2) if j <= c else j*(c-1)-C(c, 2))
            if raw+extra >= best:
                continue
            for t in range(min(e, h, s*(m-1))+1):
                cost = (c-2)*(e-t)+pairs_in_boxes(s, max(0, 2*t-h))
                best = min(best, raw+extra+cost)
            if best <= 0:
                return 0
        return best
    if q == 1:
        raw = 2*C(m, 3)-r*C(m-1, 2)+C(r, 3)-(m-2)*e
        return max(raw, min(mixed(m-r+j, r-2*j, e, high) for j in range(r//2+1)))
    if q == 2:
        s = m-r
        return independent(s, min(e, (4*s+high)//2))
    assert q == 3
    return 0


@cache
def mixed(s, c, e, high):
    if s < 2:
        return 0
    h = 4*s+high
    best = 2*C(s, 3)+c*C(s, 2)
    for g in range(min(C(s, 2), e, h//2)+1):
        k = min(s*c, e-g, h-2*g)
        a = 2*C(s, 3)-(s-2)*g+triangles(s, g)
        b = c*(C(s, 2)-g)-(s-1)*k+pairs_in_boxes(c, k)
        best = min(best, max(0, a)+max(0, b))
    return best


@cache
def change(m, u, e, g):
    """Fewest color payments off U, with e edges in all, g of them inside U."""
    if not e:
        return 0
    # A triangle, with 0, 1 or 3 surviving edges, costs at least the
    # three-leaf star with the same number of surviving edges.
    return min(hit(m, l)-hit(u, k)+change(m, u, e-l, g-k)
               for l in range(1, min(5, e)+1)
               for k in range(max(0, g+l-e), min(g, l)+1))


@cache
def triples(u, v, g):
    """v unhit triple counts, minimized for each sum of deleted vertices."""
    costs = [independent(i, g) for i in range(u+1)]
    assert all(costs[i] <= costs[i+1] for i in range(u))
    assert all(2*costs[i] <= costs[i-1]+costs[i+1] for i in range(1, u))
    out = [0]
    for s in range(1, u*v+1):
        a, b = divmod(s, v)
        out.append((v-b)*costs[a] + (b*costs[a+1] if b else 0))
    return tuple(reversed(out))


@cache
def off_unhit(m, u, v, e):
    """Minimum by number of exposed endpoints, after subtracting group payments."""
    out = [10**8]*(2*e+1)
    for g in range(min(e, C(u, 2))+1):
        h = e-g
        cost = 2*C(u, 4)+change(m, u, e, g)
        missing = triples(u, v, g)
        for x in range(h, 2*h+1):
            out[x] = min(out[x], cost+missing[min(u*v, 2*h-x)])
    for x in range(2*e-1, -1, -1):
        out[x] = min(out[x], out[x+1])
    return tuple(out)

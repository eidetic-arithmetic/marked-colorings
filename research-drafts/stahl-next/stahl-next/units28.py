"""Pair prices and the rebates at individual marks. See thirty.md."""
from functools import cache
from math import comb as C

from colored_edges import reserve
from laminar import L, dot, unit_profiles
from paired_marks import charge
from pair_overlap import credit, discount
from thirtyfive import aligned
from thirtysix import incident


def special(z, d, case):
    """Number of units in the subset on which pairs have an additional price."""
    if d:
        return 0
    if case in (2, 3):
        return z-1
    if case in (7, 8):
        return z-2
    return 0


def paired(m, z, d, case, lo, hi, cap, row, tails=(), simple=False, gaps=0):
    """Minimum pair cost, separately inside the marked subset and elsewhere."""
    if not gaps and not any(row[39:44]+row[50:58]):
        return 0
    assert not d
    q0, r0, edge, price, high, _ = row[39:45]
    h9, h11, low, rate, two, three, add, above = row[50:58]
    assert price >= rate and r0 >= 15*rate
    x = min(cap, 2*hi)
    count = C(special(z, d, case), 2)
    assert count or not (add or above)
    assert z <= 9 or not (two or three)
    best = inside = None
    for q in range(2 if simple else 4):
        fixed = q*q0-gaps*(q==0)-two*max(0, q-1)-three*max(0, q-2)
        for r in range(m+1):
            amount = fixed+r*r0+low*max(0, 9-r)
            amount += sum(w*max(0,r-2*j) for j,w in enumerate(tails,1))
            amount += high*max(0, r-20)+h9*max(0, r-18)+h11*max(0, r-22)
            extra = 4*(add*q+above*max(0, r-(18 if case == 3 else 20)))
            least = 0 if r == m else max(0, lo-4*r)
            for e in range(least, hi+1):
                base = 4*(amount+edge*e)
                if (best is not None and base-60*r*rate >= best
                        and (not count or base-60*r*rate+extra >= inside)):
                    break
                need, waste, bound = credit(m, q, r, e, x)
                bill = base+4*(price*need-rate*bound)+row[2]*waste
                if best is None or bill < best:
                    best = bill
                if count and (inside is None or bill+extra < inside):
                    inside = bill+extra
    total = (C(z, 2)-count)*best+count*(inside or 0)
    if two or three:
        total -= 4*(two*(5*(z-5)-(z == 7))+three*(2 if z == 7 else 10*(z-5)))
    return total//4


def class_price(z, d, case, kind, t, k, row):
    """Aggregate pair and group charges for one class."""
    if d:
        return 0
    q, r, edge, price, high, _ = row[39:45]
    low, rate, two, three, add, _ = row[52:58]
    total = charge(z, kind, t, k, (q, r, edge, price, high, low))
    total -= rate*discount(z, kind, t, k)
    if kind == 'marked' and t == 5:
        total -= 5*two+(1 if z == 7 else 5)*three
    if kind == 'marked' and t == 4 and 0 < k < 4 and case in (3, 7, 8):
        total -= row[47+3-k]
    if not add:
        return total
    if kind == 'marked':
        if t == 5 or (case == 3 and t > k) or (case in (7, 8) and t == 4):
            return total
        total += k*add
    if kind == 'triangle' and not (case == 3 and k == 2):
        total += C(k, 2)*add
    return total


@cache
def saturated(m,c):
    a = sorted([i for i,n in enumerate(c,1) for _ in range(n)],reverse=True)
    if sum(a)>m: return 0
    while sum(a)>m-6:
        a[0]-=1
        a.sort(reverse=True)
    r=sum(a)
    def bound(d):
        left=r-2*d
        ans=(m-4)*d-C(d+1,2)
        for size in a:
            k=min(left,size)
            left-=k
            ans+=k*left
        return ans
    return min(map(bound,range(r//2+1)))

@cache
def lists(m):
    """Only group sizes up to four occur at a unit."""
    out = []
    for c, excess in unit_profiles(m):
        if c[4]:
            continue
        r = sum(i*v for i, v in enumerate(c, 1))
        out.append((c, r, excess, saturated(m, c), *incident(m, c)))
    return out


def unit_total(m, z, d, case, lo, row, weights, limit, tails=()):
    units = z-d
    y, price, levy, pay = row[1], row[7], row[8], row[23]
    p, group = row[12:17], row[47:50]
    h9, h10, h11, low, above = row[50], row[43], row[51], row[52], row[57]
    selected = special(z, d, case)
    slope = (units-1)*(h9+h10+h11+sum(tails))+max(0, selected-1)*above
    assert all(p[j-1]+(group[j-1] if j < 4 else 0)+j*slope <= y*L(m+1, j)
               for j in range(1, 5))
    credit_at = [sum(w*reserve(m, r, h, b, a) for h, b, a, w in weights)
                 for r in range(m)]
    regular = large = 0
    for c, r, excess, w, bonus, repeat in lists(m):
        raw = dot(p, c)
        raw += (units-1)*sum(w*max(0,r-j) for j,w in enumerate(tails,1))
        raw += (units-1)*(h9*max(0, r-9)+h10*max(0, r-10)+h11*max(0, r-11))
        raw += ((units-1)*low*max(0, 9-r-4*c[3])+1)//2
        if r < m:
            raw -= credit_at[r]
        bound = 4*c[0]+c[1]
        hinge = row[-1] if r<=m else 0
        kink = 2*c[0]+c[1]
        top = None
        for s in {0, kink, bound, min(lo, bound), min(bound, 2*r)}:
            ends = max(0, 4*r-2*s)
            extra = min(y*repeat, min(price, y*bonus)*ends)
            value = raw-hinge*max(0,s-kink)-s*levy-y*(excess+w*max(0, lo-s))-extra
            if top is None or value > top:
                top = value
        if pay:
            if r > m:
                top = max(top, raw+limit*pay-y*excess)
            else:
                refund = max((y*w-levy)*s-hinge*max(0,s-kink) for s in (0,min(lo,kink),min(lo,bound)))
                for h in range(1, min(limit, c[0]//2)+1):
                    top = max(top, raw+h*pay+refund-y*(aligned(m, c, h)+w*lo))
        inside = above*max(0, selected-1)*max(0, r-10)
        if not c[3]:
            regular = max(regular, top+inside)
        top += dot(c[:3], group)
        large = max(large, top)
    if not d and case == 3:
        # Only the omitted mark can have a four-leaf class.
        return large+(units-1)*regular
    count = 1 if case == 2 else z-4 if d <= 1 else units
    return count*large+(units-count)*regular

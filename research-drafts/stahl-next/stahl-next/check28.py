"""Order 28 exclusion. Read ORDER28.md for the reductions and row format."""
from collections import defaultdict
from math import comb as C
from pathlib import Path

import cross_four
import cross_mixed
import deletion_prices
import units28 as overlap_prices
from laminar import L, choose, dot
from retained_five import verify as verify_restriction
from thirty import BOUNDS, CENTERS, terms
from thirtyfive import ODD, majority
from thirtyone import graph, triangle_charge
from thirtysix import S, labelled
from thirtythree import pure_limit
from thirtytwo import (MINIMA, OFFSET, allowed, cost2, forest_check, ordinary_rest,
                       removal2, traces)


OFFSETS = OFFSET+(6, 7, 8, 5, 5, 7)
JOINT = (3, 9, 10, 11)  # The quadruple price also counts inactive classes.


def extra(z,d,case,branch):
    if z==7:
        assert branch in (1,2)
        return (80,3,15) if branch==1 else (80,4,17)
    assert branch==0
    if z==6 and not d:
        if case in (3,4,5,6):return 86,int(case==3),15
        if case==7:return 92,1,15
    return 80,0,15

def discounts(n, z, d, case, b, row, branch):
    """The three order-29 discounts plus a fourth, branch-dependent one."""
    h = z-5 if z in CENTERS and d <= 1 else z+d
    if case >= 3:
        h = 0
    caps = (0, 2 if case else z+d, z+d)
    start,k,lim=extra(z,d,case,branch)
    return deletion_prices.maximum(n,k,b,lim-int(n==27 and z==7),row[start:start+6])+sum(deletion_prices.maximum(n, k, b, n-13+(h if i else 0),
                                       row[58+6*i:64+6*i])
               for i, k in enumerate(caps))


def deduction(kind, t, k, role, row, branch):
    """The six roles are one, two, three losses and traces of size 4, 3, 2."""
    if role is None:
        return 0
    ordinary = ((kind == 'ordinary' and (t, k) != (1, 1))
                or (kind == 'triangle' and k < 3))
    selected = ordinary or t>=4
    add = row[80+role]*(ordinary or (t>=4 and (branch==2 or k==0)))
    add += row[86+role]*selected
    add += row[92+role]//(2 if kind=="marked" else 1)*selected
    return (add+row[58+role]*ordinary + row[64+role]*(ordinary or t >= 4)
            + row[70+role])


def possibilities(kind, t, k, case, d, present):
    """Pairs (role, guaranteed lower bound on original exception count)."""
    if kind == 'triangle':
        return [(5, 0)]
    if not t:
        return [(None, 0)]
    if t == 5:
        return [(0, 1)]
    if t == 4:
        return [(3, 3)] if present else [(1, 2), (3, 3)]
    if t == 1:
        return [(1, 2), (None, 3)]
    long_list = (7-t, 4)
    if not d and case in (4, 5, 6) and (kind, t, k) == ('marked', 3, 3):
        return [long_list]
    return [(1, 2), (2, 3), long_list]


def unforced(n, t, g):
    """Beyond the pairs, on any n retained points containing the center and leaves."""
    if t == 4:
        return n-5
    if t == 1:
        assert n-2 >= 12
        return cross_four.hits(n-2, 4)+3
    return cross_mixed.bound(n-1-t, 5-t, g)


def skipped(m, d, kind, g, groups, size, e, price, p, allowance, hit=0):
    if not price and not hit:
        return 0
    if kind == 'ordinary':
        count = C(m-1, 3)-C(m-1-e, 3)
    else:
        count = e*C(m-2, 2)-2*(m-3)*(e == 3)
    j = g-groups
    assert 0 <= j <= d
    cost = (d-j)*count*price
    if j:
        cost += j*min(price*L(m+1, size)+hit, count*price+p[size-1]+allowance)
    return cost


def bills(n, caps, z, d, case, cl, row, maximum, removals, color, available, branch, zero=0, hit=0, ex=0, bonus=0, overlap=0, core=0, stray=0, pairmax=0, limits=()):
    m = n-z
    y, p, q = row[:6], row[12:17], row[17:20]
    edge, _, levy, hm, left, right = row[6:12]
    first, second, split, pay, single, triangle, _ = row[20:27]
    pure_price, mate, t0, s0, inactive, short, quad = row[27:34]
    path, centers = row[34:36]
    divisor = 4 if z == 6 else 4*z//3
    twice = (n,z,d,case)==(27,6,0,5)
    for item in labelled(n, z, caps(n), 4 if case >= 3 else 5, case == 2):
        kind, t, k, f, rest, _, is_hm, pure, e, g, size = item
        if not allowed(kind, t, k, 3 if case == 7 else case, d):
            continue
        if case >= 3 and (kind, t, k) == ('marked', 4, 4):
            continue
        if n==28 and z == 6 and d <= 1 and kind=="marked" and t==4 and k in (0,3):
            continue
        if not d and z==6 and case in (4,5,6) and kind=="marked" and t==4: continue
        a, b, c, h = traces(kind, t, k)
        value = dot(y, f)-hm*is_hm+e*(edge+left-right+levy*g)
        if kind == "ordinary" and t == 0: value += zero
        if limits:
            mode, cut, four, tree = limits
            if mode==2 and kind=="marked" and not k and t>=3: value -= cut
            if mode==9 and kind=="ordinary" and t>=4: value -= cut
            if kind=="marked" and t==k==4: value -= four+2*tree
            if kind=="marked" and t==k==3: value -= tree
        if pure: value += ex
        if case==2 and kind=="marked" and is_hm: value -= bonus
        if kind == "ordinary": value += row[-1]*k*max(0,e-2)
        if kind == "ordinary" and e >= 2: value -= row[74+e]
        value += triangle_charge(d, kind, t, k, e, triangle, row[36:39])
        value += overlap_prices.class_price(z, d, case, kind, t, k, row)
        if kind == 'marked' and is_hm:
            if branch==1: continue
            value += row[98]-centers
        if (kind, t, k) == ('ordinary', 5, 3):
            value -= path//divisor
        if case == 5 and (kind, t, k) == ('marked', 4, 1):
            value -= single
        groups = g if kind == 'marked' and t >= 4 and d == 1 else max(0, g-d)
        if groups:
            value -= groups*p[size-1]
        allowance = color+e*available if e else 0
        value += (z-d-groups)*allowance
        value -= skipped(m, d, kind, g, groups, size, e, row[44], p, allowance, (hit+overlap) if kind=="ordinary" and t==5 and k<5 else 0)
        if h:
            for role, level in possibilities(kind, t, k, case, d, False):
                cap = n-5 if level == 3 else rest
                yield (value+cap*maximum-inactive-quad*(cl in JOINT)-path
                       - deduction(kind, t, k, role, row, branch))
            if cl == 2:
                continue
        value -= inactive*(a or (cl <= 1 and (c or h)) or (cl == 0 and b))
        value -= short*c+quad*(h or (cl in JOINT and a))+pure_price*pure+path*a
        value += (sum(w*cost2(kind, t, k, a2, r, cap) for a2, r, cap, w in removals)+1)//2
        for role, level in possibilities(kind, t, k, case, d, h):
            cap = rest
            ordinary = ordinary_rest(m, caps, kind, t, k)
            if level >= 3:
                cap = min(cap, unforced(n, t, level))
                if kind == 'ordinary':
                    ordinary = min(ordinary, unforced(m+k, t, level))
            total = value+min(cap, ordinary)*S+max(0, cap-ordinary)*maximum
            total -= deduction(kind, t, k, role, row, branch)
            if case == 3 and not d and (kind, t, k) == ('marked', 3, 3) and level < 4:
                total -= 3*row[56]
            if kind != 'ordinary' or not is_hm:
                if twice or core or stray or pairmax or limits:
                    block_pair = (kind=='marked' and k) or (kind=='triangle' and k==3)
                    if (limits or pairmax) and block_pair and kind=='marked' and t<=3 and level==2:
                        continue
                    if twice and kind=='marked' and t==k and k>=2 and level<4:
                        continue
                    if not t or (kind in ('marked','triangle') and t==k):
                        # A core class has no ordinary members. For t=0, undo
                        # the removal allowance and count this inactive color.
                        principal = value + core - deduction(kind,t,k,role,row,branch)
                        if not t:
                            principal -= inactive + path + quad*(cl in JOINT)
                            principal -= (sum(w*cost2(kind,t,k,a2,r,cap0)
                                              for a2,r,cap0,w in removals)+1)//2
                        if twice and kind=='marked' and t==3:
                            cap = min(cap,253)
                        cheap = max(0,cap+sum(f[3:])-2421)
                        if not (twice and kind=='marked' and level<3):
                            yield principal + cap*S - cheap*(S-y[2]-(row[42] if not d else 0)) - k*pairmax
                    if twice and ((kind=='marked' and k>=2) or (kind=='triangle' and k==3)):
                        continue
                    if (kind=='marked' and k) or (kind=='triangle' and k==3):
                        total -= stray
                yield total
                continue
            yield total+(mate+t0-first-overlap)*pure-sum(v*majority(z, k, j) for j, v in zip(ODD, q))
            if pure:
                if case != 7:
                    yield total-mate-second-split+s0
                if case in (3, 5, 7, 8):
                    yield total-mate-second-(5-d)*pay-bonus


def margin(n, caps, z, d, case, cl, xmin, xmax, lo, hi, row, branch, tails=(), zero=0, hit=0, number=None, ex=0, bonus=0, overlap=0, core=0, stray=0, pairmax=0, limits=(), gaps=0):
    m, b, units = n-z, n-9+z+d, z-d
    y, q = row[:6], row[17:20]
    edge, price, _, hm, left, right = row[6:12]
    first, second, split, pay, single, triangle, unused = row[20:27]
    pure, _, t0, s0, inactive, short, quad = row[27:34]
    path, centers = row[34:36]
    alpha, beta = row[45:47]
    weights, removals, mix = terms(row[99:-1])
    count, separate, together, one = BOUNDS[case]
    ten = (n,z,d,case,cl,branch)==(27,10,0,0,5,0)
    nine = (n,z,d,case,cl,branch)==(27,9,0,0,5,0)
    twice = (n,z,d,case,cl,branch)==(27,6,0,5,0,0)
    assert not gaps or (twice and gaps>0)
    assert not tails or ((twice or nine or (n,z,d,case,branch)==(27,6,0,2,0)) and len(tails)==8 and min(tails)>=0)
    eight = (n,z,d,case,branch)==(27,8,1,0,0) and 0<=cl<=5
    seven = (n,z,d,case)==(27,7,1,0) and branch in (1,2) and 0<=cl<=5
    unit6 = (n,z,d,case,branch)==(27,6,0,2,0) and 0<=cl<=3
    assert not limits or (unit6 and len(limits)==4 and limits[0] in (2,9) and min(limits)>=0)
    assert not pairmax or (unit6 and pairmax>0)
    six = (n,z,d,branch)==(27,6,1,0) and case in (2,3,4,5,6) and 0<=cl<=5
    assert not (core or stray) or (twice and core>=0 and not stray) or ((six or unit6) and case==2 and 0<=cl<=3 and min(core,stray)>=0)
    assert not bonus or ((six or unit6) and bonus>0)
    assert not overlap or (six and overlap>0)
    assert not zero or six or nine or eight or seven
    assert (not hit and number is None) or ((seven or six) and hit>=0 and number in range(4))
    assert number!=3 or zero>=0
    assert not ex or seven
    assert (twice or unit6 or six or seven or eight or nine or ten or (n==28 and m>=18)) and 0 <= d <= min(4, z) and cl in range(len(OFFSETS))
    start,K,_=extra(z,d,case,branch)
    assert not any(row[80:start]+row[start+6:98])
    if z!=7 and (z!=6 or d or case==2): assert not any(row[80:98])
    assert not row[98] or unit6 or (six and case==2)
    assert not (branch==1 and row[35])
    assert min(row) >= 0 and max(y) <= S and not y[0] and not unused
    assert not row[44] or (d > 0 and row[44] <= y[1])
    assert max(row[36:39]) <= triangle
    assert not d or not any(row[39:44]+row[47:58])
    assert not any(row[47:50]) or (not d and case in (3, 7, 8))
    assert not centers or ten or (z in CENTERS and d <= 1)
    assert not any(row[20:25]) or count
    assert not pay or together
    assert not single or one
    assert not pure or case == 0 or (six and case==3)
    assert not inactive or cl != 5
    assert not short or cl in (2, 6, 7, 10)
    assert not quad or cl in JOINT or cl == 6
    high = units*sum(w*h for h, _, _, w in weights)
    color = sum(w*c for _, c, _, w in weights)
    available = sum(w*a for _, _, a, w in weights)
    maximum = max(y[1]+sum(w for _, _, _, w in weights), y[2]+row[42], *y[3:])
    assert maximum <= S
    demand = tuple(((1+i)*C(z, i)+d*choose(z-1, i-1))*C(m, 5-i)
                   for i in range(6))
    required = dot(y, demand)+left*lo-right*hi+alpha*xmin-beta*xmax
    required -= 3*d*C(m, 4)*row[44]
    pack = [0]
    for degree in range(1,m):
        pack.append(max([pack[-1]]+[pack[degree-i]+row[74+i] for i in range(2,min(5,degree)+1)]))
    from triangle_prices import fifth10
    graph(m, edge, units*price, high, triangle, mix, alpha, beta)
    required += m*min(
        sum(w*fifth10(m, j, u, v) for u, v, w in mix)
        +5*edge*j-10*units*price*max(0,4-j)-10*high*max(0,j-4)
        +10*(beta-alpha)*max(0,j-6)-10*pack[j] for j in range(m))//10
    required -= overlap_prices.unit_total(m, z, d, case, lo, row, weights, together, tails)
    required += overlap_prices.paired(m, z, d, case, lo, hi, xmax, row, tails, simple=unit6, gaps=gaps)
    required += (4 if twice else 6)*core+8*gaps-(0 if unit6 else stray)
    required += row[98]+(max(0,zero) if number is None else number*zero)-4*hit-5*overlap
    required += (6 if ex>0 else 5)*ex
    cap = b-3
    if unit6:
        cap=15
        if limits: required -= limits[0]*limits[1]+limits[2]+3*limits[3]
        required -= bonus+15*pairmax
    if twice: cap=13
    if ten: cap=19
    if nine: cap=17
    if eight: cap=16
    if seven: cap=12 if branch==1 else 15
    if six: cap=14 if case==2 else 13
    required -= hm*cap+(9 if ten else CENTERS.get(z,0))*centers
    if six:
        if case==2: required -= 2*bonus+max(0,bonus-hm)
        else: required -= bonus
    required -= 4*sum(a*C(z, j) for j, a in zip(ODD, q))
    required -= (first+second)*count+split*separate+single*one+pure*(5-OFFSETS[cl] if six and case==3 else pure_limit(z, d))
    minimum = (2, 1) if twice else (1, 1) if case in (3, 8) and not d else MINIMA.get(case, (0, 0))
    required += dot((t0, s0), minimum)
    slack = b-(m-8)
    required -= inactive*(slack-OFFSETS[cl])+path*slack
    required -= short*{6: 2, 10: 4}.get(cl, 3)
    required -= quad*(3 if cl == 6 else slack-5 if cl == 9 else slack-4)
    required -= discounts(n, z, d, case, b, row, branch)
    required += sum(w*removal2(m, a2, r, cap) for a2, r, cap, w in removals)//2
    return required-b*max(bills(n, caps, z, d, case, cl, row, maximum, removals, color, available, branch, zero, hit, ex, bonus, overlap, core, stray, pairmax, limits))


def cases():
 for z,d in [(6,0),(6,1),(7,0),(7,1),(8,0),(8,1),(9,0),(10,0)]:
  for c in ([2,3,4,5,6]+([] if d else [7]) if z==6 else [0]):
   for h in ([1,2] if z==7 else [0]):
    yield z,d,c,h
def coverage(rows):
 cover=defaultdict(lambda:defaultdict(int))
 for z,d,c,l,h,x,y,a,b,*row in rows:
  assert 0<=l<=5 and (z,d,c,h) in cases()
  end=5*(19+z+d)
  assert 0<=a<=b<=end and 0<=x<=y<=2*end
  for e in range(a,b+1):
   cover[z,d,c,h][l,e]|=(2**(y-x+1)-1)<<x
 missing={}
 for key in cases():
  z,d,c,h=key
  end=5*(19+z+d)
  for l in range(5):
   bad={}
   for e in range(end+1):
    rem=(2**(2*end+1)-1) ^ (cover[key][l,e]|cover[key][5,e])
    if rem:bad[e]=((rem&-rem).bit_length()-1,rem.bit_length()-1)
   if bad:missing[key,l]=bad
 return missing

def check(row):
    z,d,c,l,h,x,y,a,b,*prices = row
    from five import caps
    v = margin(28,caps,z,d,c,l,x,y,a,b,prices,h)
    assert v>0, (row[:9],v)
    return v,row[:9]

def verify(workers=1):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    from five import caps, forest
    verify_restriction(caps)
    cross_four.verify()
    cross_mixed.verify()
    forest_check(forest)
    rows = [tuple(map(int,line.split())) for line in
            Path(__file__).with_name("order28.txt").read_text().splitlines()]
    missing = coverage(rows)
    assert not missing, missing
    if workers==1:
        results = list(map(check,rows))
    else:
        from multiprocessing import Pool
        with Pool(workers) as pool:
            results = pool.map(check,rows,chunksize=40)
    print("28 verified rows",len(rows),"minimum margin",min(results))
    return {(28,z+d,z) for z,d,c,h in cases()}

if __name__=="__main__":
    import sys
    print(sorted(verify(int(sys.argv[1]) if len(sys.argv)>1 else 1)))

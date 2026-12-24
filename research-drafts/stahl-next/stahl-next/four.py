"""Five arbitrary incidence losses at all orders for four-subsets.
Uses the local type enumeration from stahl-four/verify_core.py with
a variable loss budget, small-order allowances and stronger rebates.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'stahl-four'))
from verify_matching import verify as matching
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
from verify_pair_prices import profiles, leaves

def costs(n):
    N = n-3
    return [13*n-69, 9*n-52, max(3*N+1, 4*N-9), n-4, 1]


def budget(b):
    return max(5, 12-b)


def outside(b):
    return b if b <= 7 else 5 if b <= 9 else 4 if b <= 13 else 3 if b <= 21 else 2



def choose(n, k):
    return comb(max(n, 0), k)


@cache
def envelope(m):
    # Each line is nonincreasing and below every disjoint union of cliques.
    # The partition lemma therefore makes it valid for every graph.
    rows = list(set(profiles(m)))
    lines = [(0, 0, 1)]
    for i, v in rows:
        for j, u in rows:
            if i >= j or u > v:
                continue
            a, b, c = v*j-u*i, v-u, j-i
            if all(c*w+b*k >= a for k, w in rows):
                lines.append((a,b,c))
    return lines


@cache
def lower(m, stars):
    k = sum(stars)
    price = max((a-b*k+c-1)//c for a,b,c in envelope(m))
    free = m-len(stars)
    if free < 0:
        return price
    centered = (choose(free,4) + sum(choose(free-x,3) for x in stars)
                + sum(choose(free-x-y,2) for x,y in combinations(stars,2)))
    return max(price, centered)


def capacity(n, t):
    i = 3 if t == 5 else t
    return leaves(n,i)+costs(n)[i]


def pieces(t, a):
    if t == 5 and a == 3:
        return (2,1)
    return (a,) if a else ()


def forced(m,t,a):
    return leaves(m,a) + (m-4 if t == 5 and a == 3 else 0)


def options(t, E, z):
    # Return (number of unmarked pairs, minimum crossing count).
    # At weight 1 all classes have at most one pair at the mark.
    if t == 5:
        yield 3, 0
        if E > 1:
            yield 1, 1
        if z >= 2:
            yield 0, 2 if E == 2 else 0
        return
    # Except for a single double mark, at weight > 1 no star of >=3 pairs has a marked center.
    low = max(0,t-z) if (E == 1 or t >= 3) and (E,z) != (2,1) else 0
    for a in range(low,t+1):
        if z == 1 and 0 < a < t-1:
            continue
        if E == 1:
            yield a, t-a
        elif E == z == 2:
            yield a, t-a-int(a == 0 and t > 0)
        else:
            yield a, 0


@cache
def choices(n, E, z, t, count):
    m = n-z
    out = []
    for group in combinations_with_replacement(options(t,E,z), count):
        stars = tuple(x for a,_ in group for x in pieces(t,a))
        gross = sum(capacity(n,t)-forced(m,t,a) for a,_ in group)
        extra = 0 if t == 5 else count*costs(n)[t]
        d = sum(x for _,x in group)
        if E == 2 and z == 1:
            strong = sum((2 <= t <= 4 and a == 0) or (t == 5 and a == 1) for a,_ in group)
        elif E == z == 2:
            strong = sum(t == 5 and a == 0 for a,_ in group)
        else:
            strong = 0
        if strong <= 1:
            out.append((stars,gross,extra,d,strong,tuple((t,a) for a,_ in group)))
    return out


def candidates(n, total, removed, z):
    E = total-len(removed)
    m = n-z
    b = n+E-7
    D = comb(n,4)+E*comb(n-1,3)-comb(m,4)
    initial = comb(n,4)+total*comb(n-1,3)
    b0 = n+total-7
    holes = budget(b0)+sum(1 if t == 4 else n-4 for t in removed)
    for types in combinations_with_replacement(range(6), b):
        if (types+removed).count(4) > n+total-7-outside(b0):
            continue
        if sum(capacity(n,t) for t in types+removed) < initial-budget(b0):
            continue
        groups = [choices(n,E,z,t,types.count(t)) for t in set(types)]
        for parts in product(*groups):
            if sum(i[4] for i in parts) > 1:
                continue
            v = sum(i[1] for i in parts)-D
            if v+holes < 0:
                continue
            d = sum(i[3] for i in parts)
            if E == 1:
                v -= comb(d,3)
            if E == z == 2:
                v -= comb(d//2,3)+comb((d+1)//2,3)
            if E == z == 3:
                # A star of type (3,0) or (4,1) with
                # unmarked center meets each of the three marks.
                v -= 3*comb(sum((i[5].count((3,0))+i[5].count((4,1))) for i in parts),3)
            stars = tuple(sorted(x for i in parts for x in i[0]))
            if min(v,sum(i[2] for i in parts))+holes >= lower(m,stars):
                yield tuple(sorted(x for i in parts for x in i[5]))


def refine(t,a):
    # First y is marked, then x,y. Choose x's role in the graph of pairs.
    # Output: new unmarked pair count, incidence at x and y to the
    # unmarked set, and whether every member necessarily meets {x,y}.
    if t == 5:
        assert a == 3
        yield 3,0,0,False
        yield 1,1,0,False
        return
    if not t:
        yield 0,0,0,False
        return
    assert t-a in (0,1)
    y_leaf = t-a
    yield a,0,y_leaf,False
    if a:
        yield a-1,1,y_leaf,False
    if t < 4:
        yield 0,int(a>0),0,bool(y_leaf)


def second_view(n, row):
    m = n-2
    D = comb(n,4)+2*comb(n-1,3)-comb(m,4)
    # Restore the star of three pairs centered at x. It has at least
    # two unmarked leaves and hence contributes to the crossing count.
    for roles in product(*(refine(t,a) for t,a in row)):
        stars = tuple(sorted(i for (t,_),(a,*_) in zip(row,roles) for i in pieces(t,a)))
        I = lower(m,stars)
        if budget(n-5)+costs(n)[3]+sum(costs(n)[t] for (t,_),r in zip(row,roles)
                           if t != 5 and not r[3]) < I:
            continue
        dx,dy = 1+sum(r[1] for r in roles), sum(r[2] for r in roles)
        gross = capacity(n,3)+sum(capacity(n,t)-forced(m,t,r[0])
                                  for (t,_),r in zip(row,roles))
        if gross+budget(n-5) >= D+I+comb(dx,3)+comb(dy,3):
            yield roles






def margin(n, E, z, weight, price):
    assert 13 <= n <= 31 and 1 <= z <= E <= 4
    assert 0 <= weight <= 100 and price >= 0
    m, b = n-z, n+E-7
    assert b <= 26
    c = outside(b)
    extras = [13*n-69, 9*n-52, 4*(n-3)-9, n-4, 1]
    cap = leaves(n, 4)+1-comb(n-6, 2)+1
    extras[2] = min(extras[2], cap-leaves(n, 2))
    assert cap == leaves(n, 3)+extras[3] == 3*comb(n-3, 2)+n-3
    bills = [max(100*extras[t]+weight*(leaves(n,t)-leaves(m,a))+price*a
                 for a in range(t+1)) for t in range(5)]
    budget = c*max(bills[:4]) + (b-c)*max(bills)
    demand = comb(n, 4)+E*comb(n-1, 3)-comb(m, 4)
    floor = min(100*free + price*edges for edges, free in profiles(m))
    return weight*demand + floor - budget


def verify():
    if not __debug__:
        raise RuntimeError("enable assertions")
    from cycle_five import verify as forests
    forests()
    matching(10, 5, 15)
    matching(11, 4, 10)
    # Newton expansion of the deficit at E=1 for n >= 33.
    def deficit(n):
        A = comb(n-1,3)
        return comb(n,4)+A-(n-6)*(A-comb(n-5,3)+1)-5
    d = [deficit(n) for n in range(33,38)]
    while d:
        assert d[0] > 0
        d = [y-x for x,y in zip(d,d[1:])]
    prices = {}
    for line in Path(__file__).resolve().parents[1].joinpath(
            'stahl-four','pair-prices.txt').read_text().splitlines():
        n,w,z,a,p,_ = map(int,line.split())
        prices[n,w,z] = a,p
    for n in range(10,33):
        A = comb(n-1,3)
        M = A-comb(n-5,3)+1
        g = comb(n-6,2)-1
        W = 1
        while (b := n+W-7)*M+budget(b) >= comb(n,4)+W*A:
            assert b <= 26
            h = budget(b)
            if b*M-outside(b)*g+h >= comb(n,4)+W*A:
                assert n >= 11 and W <= 3
                if all((n,W,z) in prices and margin(n,W,z,*prices[n,W,z]) > 100*h
                       for z in range(1,W+1)):
                    print(n,W,'priced')
                else:
                    assert W+h <= 8 or (W == 1 and n in (11,12))
                    views = 0
                    for r in range(W):
                        for lost in combinations_with_replacement((3,4),r):
                            for z in range(1,W-r+1):
                                for row in candidates(n,W,lost,z):
                                    if (W,lost,z) != (2,(3,),1):
                                        from pinned import price
                                        m = n-z
                                        f = m-sum(len(pieces(t,a)) for t,a in row)
                                        assert z == W-len(lost) == 1 and 0 < f < m
                                        edges = sum(a for t,a in row)
                                        bill = sum(capacity(n,t)-forced(m,t,a) for t,a in row)
                                        bill += h+sum(1 if t==4 else n-4 for t in lost)
                                        bill -= 2*comb(m,3)+comb(sum(t-a for t,a in row if t!=5),3)
                                        assert max(i-p*edges for p,i in price(m,f))>bill
                                        print(n,W,'pinned',row)
                                        continue
                                    assert (W,lost,z) == (2,(3,),1), (n,W,lost,z,row)
                                    views += 1
                                    assert next(second_view(n,row), None) is None
                    print(n,W,'counted, restorations',views,flush=True)
            W += 1
    print('All orders excluded.')


if __name__ == '__main__':
    verify()

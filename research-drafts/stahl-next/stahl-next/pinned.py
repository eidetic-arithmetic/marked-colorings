"""Independent four-sets with a prescribed independent subset."""
from functools import cache
from itertools import combinations_with_replacement
from math import comb
from four import costs, lower, pieces


@cache
def parts(n, cap):
    if not n:
        return [()]
    return [(i,)+p for i in range(1,min(cap,n)+1) for p in parts(n-i,i)]


def poly(p):
    a = [1,0,0,0,0]
    for v in p:
        a = [1]+[x+v*y for x,y in zip(a[1:],a)]
    return a


def hull(points):
    H = []
    for i,v in sorted(points):
        if H and H[-1][0] == i:
            continue
        while len(H)>1:
            (a,b),(c,d) = H[-2:]
            if (d-b)*(i-c) < (v-d)*(c-a):
                break
            H.pop()
        H.append((i,v))
    return H


def rows(n,f):
    for p in parts(n-f,n):
        a = poly(p)
        e = sum(comb(v,2) for v in p)
        sub = {()}
        for v in p:
            sub |= {q+(v,) for q in sub}
        H = {t:hull((sum(q),poly(q)[t]) for q in sub) for t in (1,2,3)}
        for x in range(f*(n-f)+1):
            total = comb(f,4)+a[4]
            for t in (1,2,3):
                if not a[t]:
                    continue
                z = f*sum(p)-x
                S = max(f*u+(v-u)*(z-f*i)//(j-i)
                        for (i,u),(j,v) in zip(H[t],H[t][1:]))
                q,r = divmod(S,a[t])
                total += a[t]*comb(q,4-t)+r*comb(q,3-t)
            yield e+x,total


@cache
def price(n,f):
    L = list(rows(n,f))
    return [(p,min(i+p*e for e,i in L)) for p in range(1,100)]


def survivors():
    for ts in combinations_with_replacement(range(6),12):
        v = sum(0 if t==5 else costs(19)[t] for t in ts)+26
        stars = tuple(x for t in ts for x in pieces(t,3 if t==5 else t))
        if lower(19,stars)>v:
            continue
        f = 19-len(stars)
        if f<1 or max(i-p*sum(stars) for p,i in price(19,f))<=v:
            yield ts


if __name__ == '__main__':
    cases = list(survivors())
    for ts in cases:
        print(''.join(map(str,ts)))
    assert len(cases)==9 and all(ts.count(4)>=8 for ts in cases)

"""Eliminate the nine order-19 profiles by endpoint deletion."""
from functools import cache
from itertools import combinations_with_replacement
from math import comb
from pinned import survivors, price, costs


@cache
def envelope(n,k,e):
    rows = []
    for j in range(1,n+1):
        a,r = divmod(n,j)
        rows.append((j*comb(a,2)+r*a,
                     sum(comb(r,i)*comb(j-r,k-i)*(a+1)**i*a**(k-i)
                         for i in range(k+1))))
    bounds = [0]
    for (h,i),(l,u) in zip(rows,rows[1:]):
        if l <= e <= h and i <= u:
            def line(x):
                return i*(x-l)+u*(h-x)
            if all(line(x) <= (h-l)*y for x,y in rows):
                bounds.append((line(e)+h-l-1)//(h-l))
    return max(bounds)


@cache
def deletion(n,f,e,degrees):
    base = max(envelope(n,4,e),max(i-p*e for p,i in price(n,f)))
    if not degrees or degrees[0] == 5:
        return base
    d = degrees[0]
    extra = int(n==19 and d>=2)
    return max(base,min(deletion(n-1,f,e-a,degrees[1:])
                        +envelope(n-1-a,3,e-a-extra)
                        for a in range(int(n==19),d+1)))


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    for ts in survivors():
        e = sum(3 if t==5 else t for t in ts)
        v = sum(costs(19)[t] for t in ts if t!=5)+26
        f = 19-sum((t>0)+(t==5) for t in ts)
        count = ts.count(1)
        if not count:
            assert all(envelope(18,4,e-d)+envelope(18-d,3,e-d)>v
                       for d in (0,1))
            margin = deletion(19,f,e,())+2*ts.count(0)-v
        else:
            margin = min(deletion(19,f+count-j,e,ds)-v
                         +sum(min(9*(d-1),35) for d in ds)
                         for j in range(1,count+1)
                         for ds in combinations_with_replacement(range(1,6),j))
        print(''.join(map(str,ts)), margin)
        assert margin>0


if __name__ == '__main__':
    verify()

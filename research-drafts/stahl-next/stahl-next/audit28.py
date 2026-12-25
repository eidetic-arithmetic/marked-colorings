"""Independently enumerate all integer s for rows using the new price."""
from pathlib import Path
from math import comb
from five import caps
from check28 import check, margin, terms, BOUNDS
from units28 import lists, reserve, aligned, unit_total, special
def direct(z,d,case,lo,row):
    m=28-z
    n=z-d
    weights=terms(row[99:-1])[0]
    sel=special(z,d,case)
    limit=BOUNDS[case][2]
    reserve_cost=[sum(w*reserve(m,r,h,b,a) for h,b,a,w in weights) for r in range(m)]
    regular=large=0
    for c,r,loss,w,bonus,repeat in lists(m):
        raw=sum(i*j for i,j in zip(c,row[12:17]))
        raw+=(n-1)*sum(max(0,r-t)*row[j] for t,j in [(9,50),(10,43),(11,51)])
        raw+=((n-1)*row[52]*max(0,9-r-4*c[3])+1)//2
        if r<m:raw-=reserve_cost[r]
        options=[(0,loss)]
        if row[23]:
            if r>m:options.append((limit,loss))
            else:options.extend((h,aligned(m,c,h)) for h in range(1,min(limit,c[0]//2)+1))
        best=None
        for s in range(4*c[0]+c[1]+1):
            excess_edges=max(0,s-2*c[0]-c[1]) if r<=m else 0
            fixed=raw-row[8]*s-row[1]*w*max(0,lo-s)-row[-1]*excess_edges
            for h,v in options:
                score=fixed+h*row[23]-row[1]*v
                if not h:score-=min(row[1]*repeat,min(row[7],row[1]*bonus)*max(0,4*r-2*s))
                if best is None or score>best:best=score
        if not c[3]:regular=max(regular,best+max(0,sel-1)*row[57]*max(0,r-10))
        large=max(large,best+sum(x*y for x,y in zip(c[:3],row[47:50])))
    k=1 if case==2 or (case==3 and not d) else z-4
    assert k*large+(n-k)*regular==unit_total(m,z,d,case,lo,row,weights,limit)
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    count=lost=0
    for line in Path(__file__).with_name('order28.txt').read_text().splitlines():
        z,d,c,l,h,x,y,a,b,*r=map(int,line.split())
        if not r[-1]:continue
        direct(z,d,c,a,r)
        count+=1
        gap=margin(28,caps,z,d,c,l,x,y,a,b,r[:-1]+[0],h)
        lost+=gap<=0
    print("Full s enumeration",count,"rows. Nonpositive with price zero and other prices fixed",lost)

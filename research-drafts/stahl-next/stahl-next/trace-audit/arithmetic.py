"""Exact profile comparisons and the order-16 threshold. No repository imports."""
from itertools import combinations, combinations_with_replacement
from functools import cache
from math import comb as C
if not __debug__: raise RuntimeError('Assertions required')

def five():
    bins=[0,0,210,294,322,329]
    for r in range(4,9):
        allowed=set()
        for t in combinations_with_replacement(range(2,6),r):
            if sum(t)-r<16 or sum(bins[i] for i in t)>1848: continue
            if r in (4,7):assert sum(t)-r==16
            allowed.add(t[-5:])
        print('core minima',r,sorted(s for s in allowed if not any(
            t!=s and all(x<=y for x,y in zip(t,s)) for t in allowed)))

def capacity():
    for W in (8,9):
        for j in range(4,W+8):
            caps=[]
            for U in range(4):
                m=16-U
                A=C(m-1,4)
                H=C(m-6,4)-1
                B=C(m-6,4)+C(m-7,3)-2
                J=[429,270,157,82][U]
                D=[348,215,123,63][U]
                delta=C(m-8,2)-1
                cost=[62,60,42,24][U]
                maximum=(m-9)*A-C(m,5)-j*J-(W-5)*H-(12-j-U)*B+U*(H+2)
                caps.append(maximum)
                for k in range(W-4):
                    u=k+U
                    for d in range(W+8-j-u):
                        a=W+7-j-u-d
                        slack=maximum-(W-5-k)*(B-H)-d*(D-B)
                        assert slack==(m-9)*A-C(m,5)-j*J-(k-U)*H-d*D-a*B+2*U
                        if slack<0:continue
                        eligible=j-slack//cost
                        if j==4:
                            if eligible<1:
                                units=min(a+2*d,(slack-4*cost)//delta)
                                assert u+2*(a+d)+units<=27
                                assert u+2*(a+d)+min(units,2*d)<=26
                        elif j==5 and W==8:
                            if eligible<2:
                                assert k>=2 and U<3
                                spare=slack-4*cost
                                assert spare<H+1 and d<=(0 if k==2 else 2)
                                if U==2: assert spare<(delta if k==2 else C(8,3)+1)
                        else:
                            assert j<=8 and eligible>={5:2,6:3,7:5,8:7}[j]
                            if j==8: assert U in (1,2)
            if j<=9:print('room',W,j,caps)
    # Duplicate surplus HM centers, deleting just one point.
    for W in (8,9):
        for j in range(4,W+8):
            for u in range(2,min(W-5+3,W+7-j)+1):
                assert 5*1001-C(15,5)-j*270-(u-3)*125-(W+7-j-u)*180+3<0

@cache
def K(g,k,s):
    if not g or s<0:return 0
    a=k
    while C(a+1,k)<=g:a+=1
    return C(a,s)+K(g-C(a,k),k-1,s-1)

def force(g,need):
    # Exclude exactly t universal points in the exception family.
    D=g+490
    lo=lambda a:K(g-a,9,3)
    values=[a for a in range(g) if lo(a)+max(K(a,10,4),K(g-a,9,4))<=D]
    slopes=[(0,0),(1,5),(4,5),(1,7),(1,1),(2,5),(3,1),(0,5),(0,1000),(1,100),(0,20),(10,50)]
    for t in range(need):
        n=14-t
        for a in values:
            S=(5-t)*g-a
            if n*a<S:continue
            V=[]
            for b in values:
                if b>a or b<S-(n-1)*a:continue
                for r in range(max(0,a+b-g),b+1):
                    u=g-a-b+r
                    shadow=max(K(r,10,4),K(a-r,9,4),K(b-r,9,4),K(u,8,4))
                    shadow+=max(K(a-r,9,3),K(u,8,3))+max(K(b-r,9,3),K(u,8,3))+K(u,8,2)
                    if shadow<=D:V.append((b,r))
            if not V: continue
            assert any(n*min(lo(b)-x*b-y*r for b,r in V)+x*S+y*(4-t)*a+lo(a)>4*D
                       for x,y in slopes),(g,t,a)

def short():
    # Independent prefix enumeration. Fix the first five-set by symmetry.
    def masks(k):return [sum(1<<i for i in c) for c in combinations(range(15),k)]
    four=masks(4)
    sites=masks(5)
    lost={s:sum(1<<i for i,F in enumerate(four) if not F&s) for s in sites}
    core={s:[a for a in masks3 if a&s==a] for masks3 in [masks(3)] for s in sites}
    def visit(L,blocked,rest,g):
        if len(L)+len(rest)<g:return 1
        if len(L)==g:
            assert any(sum((a&s)!=a for s in L)<=2 for s in L[:3] for a in core[s]),L
            return 1
        if any(sum((a&s)!=a for s in L+rest)<=2 for a in core[L[0]]):return 1
        cells=[tuple(bool(s>>i&1) for s in L) for i in range(15)]
        before=blocked.bit_count()
        costs={s:(lost[s]|blocked).bit_count()-before for s in rest}
        seen=set()
        nodes=1
        for s in rest:
            code=tuple(sorted(cells[i] for i in range(15) if s>>i&1))
            if code in seen:continue
            seen.add(code)
            nxt=blocked|lost[s]
            room=490+g-nxt.bit_count()
            if room<0:continue
            tail=[a for a in rest if a!=s and a&s and costs[a]<=costs[s]
                  and (lost[a]&~nxt).bit_count()<=room]
            nodes+=visit(L+[s],nxt,tail,g)
        return nodes
    print('prefix nodes', [visit([31],lost[31],[s for s in sites if s!=31 and s&31],g)
                            for g in range(4,26)])
def sizes():
    allowed=[]
    for g in range(26,937):
        D=1365-K(g,10,4)
        if any(D>=f-g and 16*D>=5*f and 16*1001*(490*f*f-28*f*4368)
               <=182*4368*(16*D-5*f)*(5*f-16*(f-731)) for f in range(875,937)):
            assert g<=66 or g>202
            force(g,3 if g<=66 else 2)
            allowed.append(g)
    print('high diversity intervals',[(min(v),max(v)) for v in
        [[x for x in allowed if x<=66],[x for x in allowed if x>66]]])
    short()
if __name__=='__main__':
    five()
    capacity()
    sizes()

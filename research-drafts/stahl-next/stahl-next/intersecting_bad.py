"""Core counts for the intersecting bad-pair lemma."""
from itertools import combinations
from math import comb as C

def rows(N):
    for r in (N-3,N-2):
        for cuts in combinations(range(r+5),5):
            a,b,c,d,e,f=[y-x-1 for x,y in zip((-1,)+cuts,cuts+(r+5,))]
            if b+2*c+3*d+4*e+5*f<(N-2)*(r-N+6):
                continue
            if d+e+f>=r-N+10:
                continue
            if r==N-3 and (e+f>=6 or (f>=4 and c+d+e+f>=6)):
                continue
            if any((a+b-N+M)*C(M-1,4)+c*C(M-2,3)+d*C(M-3,2)+e*(M-4)+f<C(M,5)
                   for M in range(max(N-b,10),N+1)):
                continue
            if a==0 and N-b>=5 and c*C(N-b-2,3)+d*C(N-b-3,2)+e*(N-b-4)+f<C(N-b,5):
                continue
            yield N,r,a,b,c,d,e,f

if __name__=='__main__':
    result=[x for N in range(11,21) for x in rows(N)]
    print(result)
    if result!=[(11,8,1,2,0,0,0,5)]:
        raise ValueError(result)

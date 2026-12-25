"""Exact cents for the four-name exclusion. Run with assertions enabled."""
from lower_six import prices
from math import comb as C

def check(m):
    w={16:82,17:84,18:87,19:88,20:90}.get(m,100)
    K=3*C(m+3,3)+C(m+3,2)
    T=100*prices(m)[3]-(100-w)*C(m,5)
    def O(a,b):
        return sum(p*C(b,i)*C(m-1-a,4-i) for i,p in enumerate([w,100,100]))
    def D(a,b):
        return C(m-a,4)+b*C(m-a,3)
    H=max(O(0,6)-O(a,1+a)+100 for a in range(6))
    U=L=G=0
    for a in range(6):
        for b in range(6):
            for x in range(min(a,b)+1):
                for y in range(6-max(a,b)):
                    if not 1<=x+y<=4:continue
                    i=a+b-x
                    if a+b+y>=4:
                        U=max(U,O(0,6)-O(a,1+a)-O(b,1+b)+O(i,a+b+y-4)+100*(m+2))
                    if a+b+y>=5:
                        v=D(0,5)-D(a,a)-D(b,b)+D(i,a+b+y-5)+m+2
                        G=max(G,v)
                        if x<4:L=max(L,v)
    for i in range(1,7):
        for a in range(4):
            if a>i or 3-a>6-i:continue
            v=D(0,5)+2*D(i,i-1)+m+2
            if a:v-=a*D(i-1,i-1)
            if a<3:v-=(3-a)*D(i,i)
            L=max(L,v)
    L=max(K,L)
    G=max(G,L)
    extra=max(0,5*C(m,3)-L)
    if G>L:
        assert m>=16 and 64*(m-12)>=G-L
    assert H>U and H>=100*G
    def gap(j,r):
        return T-(j-r)*H-r*U-100*((m-1-j)*L+4*(G-L)+extra)
    if m>=12:assert gap(m-12,0)>4600
    assert gap(m-11,2)>4600 and gap(m-10,4)>4600
    assert m-12+m+2<=30 and m-10+3*(m+1)<=73 and (m-9)*(m+2)<420
    print(m,w,H,U,L,G,extra,gap(m-12,0),gap(m-11,2),gap(m-10,4))

def shadow(b,k):
    v=0
    for i in range(k,0,-1):
        if not b:break
        h=i
        while C(h+1,i)<=b:h+=1
        b-=C(h,i)
        if i>=k-3:v+=C(h,i-k+3)
    return v
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    for m in range(11,21):check(m)
    assert max(b+3*(165-shadow(b,8)) for b in range(1,136))==328
    assert 825+8*725+675+30+46<7425
    assert 73+46<120 and 242+46<420
    assert 12*23+46<420 and 55+46<120
    assert 15018759-100*(10*8553+4*6518+6*6348)>4600
    assert 15018759-100*(8*8553+3*7848+4*6518+5*6348)>4600
    for m in (10,11):
        L=C(m,3)
        assert max(L-shadow(b,m-3)+2*b for b in range(1,L+1) if b<=L-shadow(b,m-3))=={10:108,11:135}[m]

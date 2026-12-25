"""Five units and a double at order 27. See Coexistence.md."""
from ten_ceiling import candidates, charges, caps, hm_room, hm_test
from paid_centers import long_gap
from triple_units import nonpair
from math import comb
from link import triangle

def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    ch,sl = charges(27,caps)
    for k in (0,1):
        count = 0
        for r,c in candidates(27,7,k):
            j,d,a,u,l,f = r[2:]
            if k!=l or f>2-k or u<13+k:
                continue
            U = u-k
            assert any(hm_room(r,c,ch,sl,i,min(i-1,k),repeated=True)<0
                       for i in range(2,U+1))
            if u<14+k:
                continue
            count += 1
            assert U==14
            for h in range(k+1):
                if not hm_test(r,c,ch,sl,(0,)*(h+1)):
                    continue
                room = hm_room(r,c,ch,sl,U,h)
                assert k==1 and j-c==4 and 0<=room<2*long_gap(13)
                assert room<4*(comb(12,4)-triangle(13)-nonpair(13))
                assert u+2*(d+a+c)+6*(room//long_gap(13))+3<42
        print('marked HM centers',k,'profiles',count)
if __name__=='__main__':
    verify()

"""At 27 with six units, a double and no marked HM center, u <= 12."""
from ten_ceiling import candidates, charges, caps, hm_room, hm_test
from paid_centers import long_gap
from triple_units import nonpair
from link import triangle
from math import comb

def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    charge,slack = charges(27,caps)
    count = 0
    for r,c in candidates(27,8,0):
        n,w,j,d,a,u,k,f = r
        if u<=12 or f>6 or not hm_test(r,c,charge,slack,(0,)):
            continue
        assert u==13 and f==6 and j-c==4
        room = hm_room(r,c,charge,slack,u,0)
        assert 0<=room<long_gap(14)
        assert room<4*(comb(13,4)-triangle(14)-nonpair(14))
        assert u+2*(a+d+c)+3<42
        count += 1
    print("no marked HM, final rows",count)

if __name__=='__main__':
    verify()

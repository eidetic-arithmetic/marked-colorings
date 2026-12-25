"""Two simultaneous lists. See Opposite-Repairs.md."""
from ten_ceiling import candidates, charges, caps, hm_room
from wide_fourteen import K, SLOPES, force_points
from itertools import combinations_with_replacement as combos, product
# (maximum size, common points, four-sets, individual sites)
large = [(1,5,0,1),(4,4,0,4),(8,4,1,0),(9,3,1,1)]
# for the four individual sites, cost 4 when size 2..4
limits = {'':[41,36,30,25,18,13,10,7], 'P':[26,21,15,9,7,2],
          'T':[33,28,21,15,11,7], 'PP':[17,12,7,2],
          'PT':[21,15,9,7], 'TT':[23,16,11,7,3]}
def options(kind):
    cap={'P':120,'T':38,'S':14,'L':17}[kind]
    bounds=[1,8,36,120,330]
    for i,b in enumerate(bounds):
        yield min(b,cap),5-i,kind
        if b>=cap:break

def works(t,q,h):
    return q<len(limits[t]) and h<=limits[t][q]

def test(pair, pencils=3):
 for count in range(4):
  for data in combos(large,count):
   if sum(x[0]>4 for x in data)>pencils:continue
   R,T,q,h=[sum(v) for v in zip(*data)] if data else (0,0,0,0)
   for (a,x,s),(b,y,t) in product(*map(options,pair)):
    if R+a+b<44:continue
    # At most two bonus incidences unless a retained quadruple can replace one.
    if 12*(count+2)-T-x-y>41:continue
    def variants(a,x,s):
        yield '',a,0
        if x>=4:yield '',0,1
        if s=='P':yield 'P',0,0
        if s=='T':yield 'T',2,0
    if not any(works(i+j,q+k+l,h+c+d) for i,c,k in variants(a,x,s)
               for j,d,l in variants(b,y,t)):
        raise AssertionError((pair,data,(a,x),(b,y)))

if not __debug__:
    raise RuntimeError("Assertions required")
for pair in ['PP','PT','TT','TS','SS']:
    test(pair)
test('PS',1)

for lower, first in [(897,15),(896,18)]:
    for g in range(first,937):
        if K(g,10,4)>1365-lower+g:
            continue
        D=1365-K(g,10,4)
        for f in range(lower,937):
            if 16*D < 5*f:
                continue
            if (16*1001*(490*f*f-28*f*4368) <=
                    182*4368*(16*D-5*f)*(5*f-16*(f-731))):
                assert g<=66 or g>202
                force_points(g,1365-lower,0,3 if g<=66 else 2,15,SLOPES)
                break

ch,sl=charges(16,caps)
for row,c in candidates(16,9,4):
    n,W,j,d,a,u,k,f=row
    if j!=5:continue
    U=u-k
    if U>=2:
        assert hm_room(row,c,ch,sl,2,1,repeated=True)<0
        companions=1 if U==3 and k==4 else 2
        assert hm_room(row,c,ch,sl,2,companions)<4*(558-516)
    elif U:
        assert hm_room(row,c,ch,sl,1,1)<4*(731-671)
    else:
        room=sl(16,j,d,a,u)
        if room<3*40:continue
        assert d==0 and room-3*40<54
        assert room-4*40<27
        assert room<4*41
print('Five small classes excluded at mass nine')

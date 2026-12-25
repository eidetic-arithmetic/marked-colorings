"""Nine units. See Coexistence.md."""
from ten_ceiling import candidates, charges, caps, hm_room, hm_test
from paid_centers import long_gap
from triple_units import nonpair
from link import triangle
from math import comb

def verify():
 if not __debug__: raise RuntimeError("Assertions required")
 for n in range(16,28):
  ch,sl=charges(n,caps)
  bad=[];count=0
  for r,c in candidates(n,9,4):
   _,_,j,d,a,u,k,f=r
   if u<n-9: continue
   U=u-k
   assert (u,k)==(n-9,4)
   if all(hm_room(r,c,ch,sl,i,min(i-1,4),repeated=True)>=0 for i in range(2,U+1)):
    bad.append(('rep',r,c));continue
   for penalties in [(0,), (0,0), (0,1,2)]:
    if not hm_test(r,c,ch,sl,penalties):continue
    h=len(penalties)-1
    room=hm_room(r,c,ch,sl,U,h,penalties[-1])
    assert j==4 and c==0 and h==1 and a+d==5 and room<=13 and (not d or room<9)
    # Four small classes require one more cheap class
    extra=max(0,j-3)
    forced=j-(room//(comb(12,4)-triangle(13)-nonpair(13))) if not c else c
    loss=u+2*(a+d)+6*(room//long_gap(13))+3*extra
    if forced<extra or loss>=42:bad.append((r,c,penalties,room,loss))
    count+=1
  assert not bad,bad
  print(n,count,len(bad),bad[:1])
if __name__=='__main__':verify()

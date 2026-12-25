"""Ten unit marks force u <= n-8. See Ten-Units.md."""
from marked_supply import allowances, types, charges, profiles, expensive, hm_test, hm_room
from five import caps
def candidates(n,W,K):
 table=[allowances(types(n,caps(n)), m) for m in range(9,13)]
 charge,slack=charges(n,caps)
 for j,d,a,u in profiles(n,W,caps,table,K):
  for k in range(max(0,u-n+13), min(u,K)+1):
   for f in range(min(a+1,W-k+1)):
    if not expensive(n,u,a,k,f):continue
    row=n,W,j,d,a,u,k,f
    for c in range(1 if n<18 else j+1):
     if not hm_test(row,c,charge,slack):continue
     yield row,c
def verify():
 if not __debug__: raise RuntimeError("Assertions required")
 for n in range(16,28):
  charge,slack=charges(n,caps)
  count=0
  for r,c in candidates(n,10,6):
   if r[5]<n-7:continue
   count+=1
   assert r[5:7]==(n-7,6)
   assert any(hm_room(r,c,charge,slack,i,min(i-1,6),repeated=True)<0 for i in range(2,n-12)),r
   assert all(not hm_test(r,c,charge,slack,tuple(range(i+1))) for i in range(4)),(r,c)
  print(n,count)
if __name__=='__main__':verify()

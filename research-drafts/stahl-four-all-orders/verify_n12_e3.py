"""Exact small arithmetic checks supporting the n12 weight-three proof."""
from itertools import combinations, product
from collections import Counter
from math import comb

V = [frozenset(s) for s in combinations(range(12),4)]
x=0; E=frozenset((1,2,3)); J=frozenset((0,4,5)); B=frozenset((1,2,3,4)); E2=frozenset((1,2))
F = {
 'HM':[s for s in V if s==B or (x in s and s&B)],
 'J2':[s for s in V if (E<=s and s&J) or J<=s or (x in s and s&E)],
 'G3':[s for s in V if E<=s or (x in s and s&E)],
 'G2':[s for s in V if E2<=s or (x in s and s&E2)],
}
expected = {
 'HM':Counter({130:1,46:4,30:7}),
 'J2':Counter({115:1,47:3,31:2,25:6}),
 'G3':Counter({109:1,53:3,25:8}),
 'G2':Counter({81:3,25:9}),
}
for name,f in F.items():
 degrees = [sum(i in s for s in f) for i in range(12)]
 assert Counter(degrees)==expected[name]
 if name!='HM':
  assert len(f)==117
  low=[i for i,d in enumerate(degrees) if d==25]
  for u,v in combinations(low,2):
   assert sum(u not in s and v not in s for s in f)==70
 else:
  assert len(f)==131
 print(name,dict(Counter(degrees)))
assert comb(12,4)+3*comb(11,3)==990
assert 3*131+5*117==978<990
assert 4*131+4*117==992
assert 165-35-15-5+3==113<115
assert 130+3*30+4*25==320>302
assert 2*130+2*30+4*25==420
assert 46-30>2 and 31-25>2
assert 4*70+4==284<comb(10,4)+comb(9,3)==294
for a in ((3,), (2,1), (1,1,1)):
 remaining=[]
 for h in product(range(5),repeat=len(a)):
  if sum(h)!=4:continue
  d=tuple(v-w for v,w in zip(h,a))
  if sum(v>0 for v in d)>1:remaining.append(h)
 if a!=(1,1,1):assert not remaining
 else:assert set(remaining)=={(2,2,0),(2,0,2),(0,2,2)}
 print('marks',a,'remaining centers',remaining)
assert 5*25<210
assert 4*55<330
assert 182>3*56+5
print('All n12 weight-three arithmetic and template checks passed.')

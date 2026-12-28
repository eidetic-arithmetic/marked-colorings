from four_nine import B,T,E,combinations,Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import sys
def weighted(ee):
 e=ee+[0]*(9-len(ee)); m=3+sum(e); pool=IDPool()
 C=range(m)
 def mass(a):return sum(e[i] for i in a)
 s=Solver(name="cadical195");add=s.add_clause
 def v(a,c):return pool.id((a,c))
 def at(xs,k,g=0):
  if k<=0:return
  if k==1:add(xs+([-g] if g else []))
  elif len(xs)<=8:
   for u in combinations(xs,len(xs)-k+1):add(list(u)+([-g] if g else []))
  else:
   for cl in CardEnc.atleast(xs,bound=k,vpool=pool,encoding=EncType.totalizer).clauses:add(cl+([-g] if g else []))
 for a in E:at([v(a,c) for c in C],1+mass(a))
 for a,b in combinations(E,2):
  if not a&b:
   for c in C:add([-v(a,c),-v(b,c)])
 for a,b in combinations(T,2):
  if not a&b:
   for c in (-1,-2):add([-v(a,c),-v(b,c)])
 for a in T:
  missing=[v(a,c) for c in C]
  aux=[pool.id((a,'d',j,l)) for j in B-a for l in range(1,min(m,1+mass(a))+1)]
  for j in B-a:
   for l in range(2,min(m,1+mass(a))+1):add([-pool.id((a,'d',j,l)),pool.id((a,'d',j,l-1))])
  # if any ordinary stars missing, >=1+mass(b)+sum omissions at b
  for b in E:
   if b&a:continue
   for c in C:add([-v(a,c),-v(b,c)])
   x=[v(b,c) for c in C]+[-pool.id((a,'d',j,l)) for j in b for l in range(1,2+mass(a))]
   at(x,1+mass(b)+4*(1+mass(a)))
  at(missing+aux+[v(a,-1)]*(1+mass(a))+[v(a,-2)]*(1+mass(a)),1+mass(a))
 # all residual nonstars
 for c in C:
  for j in B:add([v(b,c) for b in E if j not in b])
 # normalize first site and disjoint mate among first names by sorted occurrence via precedence
 for i,b in enumerate(E):
  for c in range(1,m):add([-v(b,c)]+[v(u,c-1) for u in E[:i+1]])
 print(e,s.nof_vars(),s.nof_clauses(),flush=True)
 if s.solve(): raise RuntimeError("satisfiable")
 print("UNSAT",s.accum_stats())
if __name__=="__main__":weighted([1])

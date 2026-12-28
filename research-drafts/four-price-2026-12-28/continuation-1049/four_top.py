from itertools import combinations
from pysat.card import CardEnc,IDPool
from pysat.solvers import Solver
import sys
p,a,b,q,x=map(int,sys.argv[1:6]); n=p+4
H=set(range(p+1,n));C=range(p+2)
U=set(range(n));pool=IDPool()
E=[frozenset(e) for e in combinations(U,4)]
s=Solver(name='cadical195')
def v(e,c):return pool.id((frozenset(e),c))
for e in E:
 s.append_formula(CardEnc.atleast([v(e,c) for c in C],1+len(e&H)+int(p in e),vpool=pool,encoding=1).clauses)
 for f in E:
  if min(f)>min(e) and not e&f:
   for c in C:s.add_clause([-v(e,c),-v(f,c)])
for c in C:
 for z in U:s.add_clause([v(e,c) for e in E if z not in e])
A=set(range(a));B=set(range(a,a+b))
if x==1:A.remove(a-1);A.add(p)
if x==2:B.remove(a+b-1);B.add(p)
for e in E:
 if e-H<=A or e-H<=B:
  for c in range(q,len(C)):s.add_clause([-v(e,c)])
R=sorted(A)+sorted(B)
if x:
 R.remove(p);R=[p]+R
for c in range(4+int(x>0)):s.add_clause([v(H|{R[0]},c)])
rows=[H|{i} for i in R]+[(H-{z})|{i,j} for i,j in combinations(R,2) for z in sorted(H)]
def lex(X,Y):
 old=[]
 for a,b in zip(X,Y):
  s.add_clause(old+[a,-b]);t=pool.id()
  s.add_clause([-t,a]);s.add_clause([-t,-b]);old.append(t)
charge=len(sys.argv)>6
for c in C:
 if c+1 in C and c+1 not in [4+int(x>0),q] and (not charge or c+1<q):
  lex([v(e,c)for e in rows],[v(e,c+1)for e in rows])
for S in ((B,) if charge else (A,B)):
 for i,j in zip(sorted(S-{p}),sorted(S-{p})[1:]):
  lex([v(H|{i},c)for c in C],[v(H|{j},c)for c in C])
if charge:
 assert (a,b,q,x)==(3,3,6,0)
 for i in range(6,p):
  for Rr in (A,B):s.add_clause([v(Rr|{i},i+2)])
 for Rr in (A,B):
  for c in (6,7):s.add_clause([v(Rr|{p},c)])
 j=int(sys.argv[6])
 for e in E:
  if e<=A|H and j in e:
   s.append_formula(CardEnc.atleast([v(e,c) for c in C],2+len(e&H)+int(p in e),vpool=pool,encoding=1).clauses)
if s.solve(): raise AssertionError(sys.argv)
print(sys.argv[1:], 'UNSAT', flush=True)

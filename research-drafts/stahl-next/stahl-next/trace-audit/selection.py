"""Finite part of the simultaneous selection theorem. Python 3.10+, no dependencies."""
import itertools as it
from functools import cache
from collections import Counter
if not __debug__: raise RuntimeError("Assertions required")

# Exact search for disjoint edges hitting each trace, including repeated rows.
def go(L,M=()):
    if not L: return True
    for e in it.combinations(L[0]-set(M),2):
        if go([x for x in L if not set(e)<=x],M+e): return True
    return False

def key(L):
    # Sort rows by the multiset of degrees on their vertices. Within ties
    # minimize over all orders. The sorted columns determine the hypergraph.
    U=set.union(*L)
    deg={i:sum(i in x for x in L) for i in U}
    groups={}
    for T in L: groups.setdefault(tuple(sorted(deg[x] for x in T)),[]).append(T)
    return min(tuple(sorted(sum(1<<j for j,T in enumerate(it.chain.from_iterable(blocks))
                       if i in T) for i in U))
               for blocks in it.product(*(it.permutations(groups[g]) for g in sorted(groups))))
def extend(L,n=16):
 cells={}
 for i in range(n):cells.setdefault(tuple(i in x for x in L),[]).append(i)
 for r in it.combinations(range(n),3):
  t=set(r)
  if all(all(x in t for x in c[:len(t.intersection(c))]) for c in cells.values()):yield L+[t]
def nxt(front):
 ls={}
 for L in front:
  for M in extend(L):
   if len(M)>=5 and any(go(list(B)+[M[-1]]) for B in it.combinations(L,4)):continue
   ls.setdefault(key(M),M)
 return list(ls.values())
def cases(n,b):
 for a in range(min(n,b)+1):
  for arr in it.combinations(range(n),a):
   for dbl in [None]+(list(arr) if a<b else []):
    d={x:1+(dbl==x) for x in arr}
    rem=b-sum(d.values())
    for twice in range(1+int(rem>=2 and dbl is None)):
     yield {**d,**{n+i:1+int(twice and i==0) for i in range(rem-twice)}}
def trycase(L,p,b,d,A):
 # A assigned fixed centers -1 if paid, >=0 if unpaid
 for s in range(1,16):
  active=[i for i in range(4) if s>>i&1]
  if len(active)<4-b: continue
  P=[i for i in active if p>>i&1]
  for C in it.product(*(L[i] for i in P)):
   X=set(C)|{A[i] for i in active if i not in P}
   if sum(d.get(x,0) for x in X)!=len(active)-(4-b):continue
   if any(C.count(x)+sum(a==x for i,a in A.items() if i in active)<=d[x] for x in X if x in d):continue
   if go([L[i]-X for i in active if len(L[i]-X)==3-(i in P)]):return True
 return False
@cache
def possible(key,p):
 L=[{i for i,x in enumerate(key) if x>>j&1} for j in range(5)]
 P=[i for i in range(5) if p>>i&1]
 if not P or go(L):return True
 for a in it.product(*(L[i] for i in P)):
  D=dict(zip(P,a))
  for mask in sorted(range(1,32),key=int.bit_count):
   if not mask&p:continue
   X={v for i,v in D.items() if mask>>i&1}
   S=[x-X for i,x in enumerate(L) if mask>>i&1 and len(x-X)==3-(i in P)]
   if len(S)>4 and all(go(list(B)) for B in it.combinations(S,4)):continue
   if not go(S):break
  else:return True
 return False
def subset(L,p):
 for B in it.combinations(range(len(L)),5):
  rows=[L[i] for i in B]
  m=sum((p>>i&1)<<j for j,i in enumerate(B))
  k=tuple(sorted(sum(1<<j for j,t in enumerate(rows) if x in t) for x in set.union(*rows)))
  if possible(k,m):return True
 return False
def test(L,p,b):
 n=len(set.union(*L))
 P=[x for i,x in enumerate(L) if p>>i&1]
 F=[x for i,x in enumerate(L) if not p>>i&1]
 q=5-b
 # candidate deletions of real points and selected fixed traces
 options=[]
 for qx in range(q+1):
  for xc in it.combinations(range(n+b),qx):
   X=set(xc)
   H=[x-X for x in P if x&X]
   for nf in range(len(F)+1):
    if nf+len(H)<q:continue
    for B in it.combinations(range(len(F)),nf):
     traces=[x for x in H if len(x)==2]+[F[j] for j in B if not F[j]&X]
     used=sum(len(x)==2 for x in H)
     drop=next((j for j in range(used+1) if any(go(list(keep)+traces[used:]) for keep in it.combinations(traces[:used],used-j))),used+1)
     if drop>used or drop+q>len(H)+nf:continue
     options.append((X,B,len(H)+nf-q-drop,q-qx))
 options.sort(key=lambda x:-x[2])
 tot=0
 for d in cases(n,b):
  opts=[o for o in options if sum(d.get(x,0) for x in o[0])<=o[2]]
  if any(not B for X,B,_,free in opts):continue
  for a in it.product([-1,*d.keys()],repeat=len(F)):
   tot+=1
   if not any(all(a[j]<0 or a[j] in X for j in B) and sum(a[j]<0 for j in B)<=free for X,B,_,free in opts):
    print('FAIL',L,p,b,d,a,flush=True);return False
 return True

def four(ls):
    bad=[L for L in ls if not go(L)]
    assert len(bad)==7 and max(len(set.union(*L)) for L in bad)==7
    counts=Counter()
    for L in bad:
        n=len(set.union(*L))
        for p in range(1,16):
            F=[i for i in range(4) if not p>>i&1]
            for b in range(4):
                for d in cases(n,b):
                    for a in it.product([-1,*d.keys()],repeat=len(F)):
                        counts['tested' if b else 'zero tested']+=1
                        if not trycase(L,p,b,d,dict(zip(F,a))):
                            counts['unresolved' if b else 'zero unresolved']+=1
                            assert p.bit_count()==1 and b<=2
    print('four triples',counts)
    assert counts['unresolved']==25 and counts['zero unresolved']==5

def verify():
    front=[[]]
    for i in range(1,8):
        front=nxt(front)
        print(i,len(front),flush=True)
        if i<=3: assert all(go(L) for L in front)
        if i==4:four(front)
    bad=[(l,p) for l in front for p in range(1,128) if not subset(l,p)]
    print('seven, after orientation',len(bad),flush=True)
    for b in (2,3,4):
        for l,p in bad: assert test(l,p,b)
        print('seven, verified debt',b,flush=True)

if __name__=='__main__': verify()

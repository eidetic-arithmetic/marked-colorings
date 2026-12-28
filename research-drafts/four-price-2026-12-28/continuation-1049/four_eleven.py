"""Enumerate the two exceptional families on eleven letters. Run with NumPy."""
from itertools import combinations
import numpy as np
Y=range(11)
P=list(combinations(Y,4))
M=np.array([[i in E for i in Y]for E in P],dtype='int8')
def shapes():
 for X in combinations(Y,3):
    yield tuple(1 if i in X else 0 for i in Y)
    for a in Y:
        if a in X:continue
        for n in [0,2,3]:
            for B in combinations(set(Y)-set(X)-{a},n):
                yield tuple(2 if i in X else 3 if i==a else 4 if i in B else 0 for i in Y)
def support(s):
 if max(s)==1:
    return M@np.array(s,dtype='int8')>=2
 X=M@np.array([int(i==2)for i in s],dtype='int8')
 A=M[:,s.index(3)]
 B=M@np.array([int(i==4)for i in s],dtype='int8')
 n=s.count(4)
 return ((A==1)&((X>=1)|((n!=0)&(B==n))))|((X==3)&((n==0)|(B==1)))
S=np.array(list(shapes()),dtype='int8')
L=np.array([support(tuple(s))for s in S],dtype='int8')
MASS=L.sum(axis=1)
print(len(S),np.unique(MASS))

A=M@M.T==0
def test(h,i,j):
 g=M@np.array(h,dtype='int8')-3-L[i]-L[j]
 D=sorted(np.repeat(np.arange(330),np.maximum(g,0)),key=lambda e:sum((g[A[e]]>=0)),reverse=True)
 def step(g,d):
    if np.maximum(g,0).sum()>11:return False
    if d==len(D):return True
    W=D[d]
    for i in np.flatnonzero(1-M[W]):
        if step(g+A[W]*M[:,i],d+1):return True
    return False
 return step(g,0)

def run(h):
 D=M@np.array(h,dtype='int8')-3
 seen=set()
 res=0
 checked=0
 for i,s in enumerate(S):
    key=tuple(sorted(zip(h,s)))
    if key in seen:continue
    seen.add(key)
    E=D-L[i]
    tot=np.maximum(E,0).sum()
    if tot>103:continue
    good=np.nonzero(E>0)[0]
    I=np.nonzero(L[:,good].sum(axis=1)>=tot-11)[0]
    found=set()
    for j in I:
        if MASS[i]+MASS[j]<179:continue
        x=tuple(sorted(zip(h,s,S[j])))
        if x in found:continue
        found.add(x)
        checked+=1
        e=E-L[j]
        defic=np.maximum(e,0).sum()
        if defic<=11:
            res+=1
            if test(h,i,j): raise AssertionError((h,i,j))
 print('done',h,len(seen),checked,res,flush=True)
from itertools import combinations
from math import comb
def trial(n,r,m):
 s=m-r
 def visit(g,v):
    if len(g)==n:
        if v:return
        run(g)
        return
    for w in range(-(-v//(n-len(g))),(g[-1] if len(g) else 16)+1):
        h=g+[w]
        if sum(max(0,sum(z)-3-r) for z in combinations(h,4))>s:break
        if len(g)==n-1 and w!=v:continue
        visit(h,v-w)
 visit([],6+r)
trial(11,2,13)

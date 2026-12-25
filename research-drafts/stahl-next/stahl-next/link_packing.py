from itertools import combinations
from random import Random
import sys
assert __debug__
V=range(int(sys.argv[1]))
T=set(range(9))
rng=Random(1649)
H=set(range(9,14))
E=[(H-{i}) | ({14} if i in H else set()) for i in V]
def eligible(A):
    return bool(A&H and A-H-T)
pool=[set(a) for a in combinations(V,4) if eligible(set(a))]
rng.shuffle(pool)
used=set()
cores=[]
for A in pool:
    faces=set(combinations(sorted(A),3))
    if not faces&used:
        used.update(faces)
        cores.append(A)
def triangles(a,b):
    L=[A for A in cores if a not in A and b not in A and A&E[a] and A&E[b] and (a not in T or any(E[x]&A for x in A-T))]
    for i in range(10):
        rng.shuffle(L)
        R=L.copy()
        out=[]
        while R:
            A=R.pop()
            B=next((B for B in R if not A&B),None)
            if B is None:continue
            C=next((C for C in R if not (A|B)&C),None)
            if C is None:continue
            R.remove(B);R.remove(C)
            out.append((A,B,C))
            if len(out)==27:return out
    raise ValueError((a,b,len(L),len(out)))
P={}
for A in cores:
    for v in set(V)-A:
        S=frozenset(A|{v})
        assert S not in P
        P[S]=(A&T)|{v}|({min(A-H-T)} if v in T else set())
for s in combinations(V,5):
    S=frozenset(s)
    if S&H and len(S-T)>=2 and S not in P:
        u=min(S-H-T or S&H)
        P[S]=(S&T)|{u}
for S,L in P.items():
    assert len(L)==1+len(S&T)
    for i in L:
        assert i in S and S&E[i]
for i in V:
    assert i not in E[i] and len(E[i])==5
    assert not set.intersection(E[i],*(set(S) for S,L in P.items() if i in L))
    # Greedy matching of 70 vertex-disjoint conflicts in a single name.
    R=[S-{i} for S,L in P.items() if i in L and len(S&H)<4]
    Random(101).shuffle(R)
    for _ in range(70):
        A=R.pop()
        while not any(not A&B for B in R):A=R.pop()
        R.remove(next(B for B in R if not A&B))
pairs=0
for a,b in combinations(V,2):
    if (a in T)!=(b in T):continue
    pairs+=1
    W=triangles(a,b)
    assert len({frozenset(A) for row in W for A in row})==81
    for row in W:
        assert len(set.union(*row))==12
        for A in row:
            assert len(A&H)+int(a in H or b in H)<4
            X,Y=P[frozenset(A|{a})],P[frozenset(A|{b})]
            assert X-Y=={a} and Y-X=={b}
print(len(V),len(P),len(cores),pairs)

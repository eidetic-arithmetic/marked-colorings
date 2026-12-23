"""Independent finite stress tests of the new center and partition bounds.

These are not substitutes for the accompanying general arguments.
No original project verifier is imported.
"""
from itertools import combinations, combinations_with_replacement
from math import comb
from random import Random

def C(n,k):
    return comb(max(0,n),k)

def center_bound(n, lengths):
    u = n-len(lengths)
    return C(u,4)+sum(C(u-l,3) for l in lengths)+sum(C(u-l-r,2) for l,r in combinations(lengths,2))

def independent(n, edges):
    return sum(not any(e<=S for e in edges) for S in map(frozenset, combinations(range(n),4)))

def star_options(n):
    for c in range(n):
        for mask in range(1,1<<(n-1)):
            yield tuple(frozenset((c,x)) for i,x in enumerate(y for y in range(n) if y!=c) if mask>>i&1)

def centers():
    cases=0
    for n in range(4,7):
        stars=list(star_options(n))
        for ss in combinations_with_replacement(stars,2):
            union=set().union(*ss)
            assert independent(n,union)>=center_bound(n,list(map(len,ss)))
            cases+=1
    rng=Random(20261223)
    for n in range(7,17):
        stars=list(star_options(n)) if n<=9 else None
        for _ in range(500):
            h=rng.randint(1,n)
            ss=[]
            for _ in range(h):
                c=rng.randrange(n)
                leaves=rng.sample([x for x in range(n) if x!=c],rng.randrange(1,n))
                ss.append(tuple(frozenset((c,x)) for x in leaves))
            assert independent(n,set().union(*ss))>=center_bound(n,list(map(len,ss)))
            cases+=1
    print("Center inequality stress tests:",cases)

def partitions(n, cap=None):
    if n==0:
        yield ()
    else:
        for k in range(1,min(n,cap or n)+1):
            for tail in partitions(n-k,k):
                yield (k,)+tail

def partition_rows(n):
    return [(sum(C(x,2) for x in p),sum(a*b*c*d for a,b,c,d in combinations(p,4))) for p in partitions(n)]

def partition_test():
    n=6
    rows=partition_rows(n)
    edges=list(map(frozenset,combinations(range(n),2)))
    masks=[sum(1<<i for i,e in enumerate(edges) if e<=s) for s in map(frozenset,combinations(range(n),4))]
    prices=[0,25,50,75,100,125,150,200,300,400,500,1000]
    floors=[min(100*i+p*k for k,i in rows) for p in prices]
    for g in range(1<<len(edges)):
        I=sum(not (g & mask) for mask in masks);k=g.bit_count()
        assert all(100*I+p*k>=floor for p,floor in zip(prices,floors))
    print("Partition envelope: all 32768 simple graphs on six vertices, 12 prices")

def forest_test():
    n=7
    edges=list(map(frozenset,combinations(range(n),2)))
    triples=list(map(frozenset,combinations(range(n),3)))
    # Independently enumerate every cycle on seven vertices with first vertex fixed.
    from itertools import permutations
    cycles=[]
    for tail in permutations(range(1,n)):
        c=(0,)+tail
        cycles.append(set(frozenset((c[i],c[i-1])) for i in range(n)))
    # A mask gives all cycles in which a designated pair is an edge or
    # a designated triple contains an edge.
    em=[sum(1<<i for i,c in enumerate(cycles) if e in c) for e in edges]
    tm=[sum(1<<i for i,c in enumerate(cycles) if any(e<=t for e in c)) for t in triples]
    count=0
    for p in range(3):
        for t in range(4-p):
            for es in combinations_with_replacement(em,p):
                for ts in combinations_with_replacement(tm,t):
                    mask=(1<<len(cycles))-1
                    for m in es+ts: mask &=m
                    assert mask
                    count+=1
    print("Cycle prescriptions: all",count,"configurations on seven vertices (≤3 prescriptions, ≤2 fixed pairs)")

if __name__=='__main__':
    centers();partition_test();forest_test()

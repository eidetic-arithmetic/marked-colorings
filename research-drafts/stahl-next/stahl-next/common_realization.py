"""Sparse moment decoder. Sites are numbered, words are frozensets of indices."""
from collections import Counter
from itertools import combinations, combinations_with_replacement

def subsets(A,k):
    for j in range(1,min(k,len(A))+1):
        yield from map(frozenset,combinations(A,j))

def moments(words,k):
    return Counter(T for w in words for T in subsets(w,k))

def decode(sites,M,k,budget):
    M=Counter(M)
    out=[]
    while M:
        if min(M.values())<0: raise ValueError('negative')
        live=set().union(*M)
        i=min(live,key=lambda x:M[frozenset([x])])
        d=M[frozenset([i])]
        if not 0<d<=budget: raise ValueError('single or budget')
        if d>=2**(k-1): break
        rows=[frozenset([i])]*d
        seen={i}
        for j in sorted(live-{i}):
            def candidates():
                for ids in combinations(range(d),M[frozenset([i,j])]):
                    R=[w|{j} if a in ids else w for a,w in enumerate(rows)]
                    if all(sum(T<=w for w in R)==M[T] for T in subsets(seen|{j},k)
                           if i in T and j in T):
                        yield R
            rows=next(candidates(),None)
            if rows is None: raise ValueError('no common split')
            seen.add(j)
        if any(not sites[a]&sites[b] for w in rows for a,b in combinations(w,2)):
            raise ValueError('disjoint')
        out+=rows
        budget-=d
        M.subtract(moments(rows,k))
        if M and min(M.values())<0: raise ValueError('negative')
        M=+M
    return out,M

def complete(sites,r,budget):
    # Search only on positive remaining sites. Quotient out unused labels.
    order=sorted((i for i in r if r[i]),key=lambda i:-r[i])
    used={}
    def search(p,h):
        if p==len(order): return dict(used)
        i=order[p]
        blocked=set().union(*(used[j] for j in used if not sites[i]&sites[j]))
        choices=set(range(h))-blocked
        for t in range(max(0,r[i]-len(choices)),min(r[i],budget-h)+1):
            for old in combinations(choices,r[i]-t):
                used[i]=set(old)|set(range(h,h+t))
                answer=search(p+1,h+t)
                if answer is not None: return answer
                del used[i]
        return None
    return search(0,0)

if __name__=='__main__':
    sites=[{0,i,i+4,i+8,i+12} for i in range(1,5)]
    pool=list(subsets(range(4),4))
    count=0
    for W in combinations_with_replacement(pool,4):
        R,L=decode(sites,moments(W,4),4,4)
        assert not L and Counter(R)==Counter(W)
        count+=1
    print('decoded',count)
    A,B=[[w for w in pool if len(w)%2==b] for b in (0,1)]
    assert moments(A,3)==moments(B,3) and moments(A,4)!=moments(B,4)
    # Complementary triples of six marks. Same demands, same number of each trace.
    C=[{1,2,3,7,8},{4,5,6,7,9}]
    D=[C[0],{4,5,6,9,10}]
    for S in (C,D):
        print('completion',min(b for b in range(9) if complete(S,{0:4,1:4},b)!=None))

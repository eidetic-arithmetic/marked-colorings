"""Direct finite checks of saturation, including transpositions and thinning."""
from itertools import combinations
from units28 import saturated

def families(choices,used=0,twice=0):
    yield ()
    for j,g in enumerate(choices):
        if g & twice:
            continue
        for rest in families(choices[j:],used|g,twice|(used&g)):
            yield (g,)+rest

def test(m,k):
    sites=[sum(1<<i for i in q) for q in combinations(range(m),4)]
    hits=[sum(1<<i for i,q in enumerate(sites) if q&g) for g in range(1<<k)]
    edges={(a,b):sum(1<<i for i,q in enumerate(sites)
                      if q>>a&1 and q>>b&1)
           for a in range(m) for b in range(m) if a!=b}
    shapes=set()
    for center in range(k+1):
        for t in range(1,6):
            for leaves in combinations([j for j in range(m) if j!=center],t):
                if [j for j in leaves if j>=k]!=list(range(k+(center==k),k+(center==k)+sum(j>=k for j in leaves))):
                    continue
                mask=0
                for j in leaves:mask|=edges[center,j]
                shapes.add((mask,t))
    for a,b,c in combinations(range(k+3),3):
        shapes.add((edges[a,b]|edges[b,c]|edges[a,c],3))
    count=0
    for groups in families(list(range(1,1<<k))):
        one=two=0
        for g in groups:
            two|=one&hits[g]
            one|=hits[g]
        sizes=[g.bit_count() for g in groups]
        bound=saturated(m,tuple(sizes.count(i) for i in range(1,6)))
        for mask,t in shapes:
            assert (mask&two).bit_count()>=t*bound
        count+=len(shapes)
    print(m,k,count)
    return count

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    print("comparisons",sum(test(m,4) for m in range(9,15)))

from triangle_radius import independent, priced, combinations, permutations
def check(v,m,j,D,minimum=0):
    I,J=independent(v,m)
    h=11-j
    if len(I)>=27+D*h:return True
    goal=27+D*min(h,2*(m-7-j)+3*j-sum(x.bit_count() for x in v))
    goal=max(goal,minimum)
    while True:
        K=[x for x in J if sum(x.isdisjoint(y) for y in J)>=D]
        if len(K)==len(J): break
        J=K
    owner={}
    def aug(x,seen):
        for a,y in enumerate(J):
            if a in seen or not x.isdisjoint(y):continue
            seen.add(a)
            if a not in owner or aug(owner[a],seen):
                owner[a]=x
                return True
    for x in I:
        aug(x,set())
        if len(owner)>=goal:return True
    raise AssertionError((v,m,j,len(I),goal,len(owner)))

def traces(m,j,full=False):
    # Add partial triangles, retaining the number of surviving vertices
    # even for a singleton trace. Permute only triangle indices.
    states={()}
    for t in range(j):
        renames=[[sum(1<<p[i] for i in range(t+1) if x>>i&1)
                  for x in range(2<<t)] for p in permutations(range(t+1))]
        new=set()
        for v in states:
            for size in ([3] if full else range(4)):
                lost=3*(t+1)-size-sum(x.bit_count() for x in v)
                if not full and priced(m,3*j-lost,27+8*(11-j)):continue
                for old in range(size+1):
                    if len(v)+size-old>m:continue
                    for ids in combinations(range(len(v)),old):
                        w=[x+((1<<t) if i in ids else 0) for i,x in enumerate(v)]
                        w.extend([1<<t]*(size-old))
                        new.add(min(tuple(sorted(p[x] for x in w)) for p in renames))
        states=new
    return states

def large():
 m=13
 sets=list(combinations(range(m),4))
 e={(x,y):sum(1<<i for i,s in enumerate(sets) if x in s and y in s) for x,y in combinations(range(m),2)}
 def cover(t):
    a,b,c=t
    return e[a,b]|e[a,c]|e[b,c]
 rows=[cover(t) for t in combinations(range(m),3)]
 best=715
 for v in traces(13,5,True):
    mask=0
    for i in range(5):
        mask|=cover([a for a,x in enumerate(v) if x>>i&1])
    best=min(best,715-max((mask|r).bit_count() for r in rows))
 assert best==87
 print("six triangles on thirteen points",best)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for m in range(8,19):
        for j in range(m-6):
            if priced(m,3*j,27+8*(11-j)):continue
            if (m,j)==(13,6):
                large()
                continue
            cases=traces(m,j)
            if (m,j)==(8,1):cases.remove((1,1,1))
            for v in cases:
                if (m,j,v)==(8,1,(1,1)):
                    check(v,m,j,7,44)
                else:
                    check(v,m,j,8)
            print(m,j,len(cases))

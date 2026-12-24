from triangle_radius import independent, priced, combinations, permutations
def check(v,m,j,D):
    I,J=independent(v,m)
    h=11-j
    if len(I)>=27+D*h:return True
    goal=27+D*min(h,2*(m-7-j)+3*j-sum(x.bit_count() for x in v))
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

def traces(m,j):
    # Add partial triangles, retaining the number of surviving vertices
    # even for a singleton trace. Permute only triangle indices.
    states={()}
    for t in range(j):
        renames=[[sum(1<<p[i] for i in range(t+1) if x>>i&1)
                  for x in range(2<<t)] for p in permutations(range(t+1))]
        new=set()
        for v in states:
            for size in range(4):
                lost=3*(t+1)-size-sum(x.bit_count() for x in v)
                if priced(m,3*j-lost,27+6*(11-j)):continue
                for old in range(size+1):
                    if len(v)+size-old>m:continue
                    for ids in combinations(range(len(v)),old):
                        w=[x+((1<<t) if i in ids else 0) for i,x in enumerate(v)]
                        w.extend([1<<t]*(size-old))
                        new.add(min(tuple(sorted(p[x] for x in w)) for p in renames))
        states=new
    return states

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for m in range(8,19):
        for j in range(m-6):
            if priced(m,3*j,27+6*(11-j)):continue
            cases=traces(m,j)
            for v in cases:check(v,m,j,6)
            print(m,j,len(cases))
    for g in range(12):
        assert 35-2*g+g*(g-1)//2-g*g//4>=27

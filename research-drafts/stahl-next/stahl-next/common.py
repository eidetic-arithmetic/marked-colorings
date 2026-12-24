"""Certificates for the common-triple theorem in six.md."""
from triangle_radius import independent, priced, combinations, permutations

def traces(m, j, threshold):
    states = {()}
    for t in range(j):
        renames = [[sum((1 << p[i] for i in range(t + 1) if x >> i & 1)) for x in range(2 << t)] for p in permutations(range(t + 1))]
        new = set()
        for v in states:
            for size in range(4):
                lost = 3 * (t + 1) - size - sum((x.bit_count() for x in v))
                if priced(m, 3 * j - lost, threshold):
                    continue
                for old in range(size + 1):
                    if len(v) + size - old > m:
                        continue
                    for ids in combinations(range(len(v)), old):
                        w = [x + (1 << t if i in ids else 0) for i, x in enumerate(v)]
                        w.extend([1 << t] * (size - old))
                        new.add(min((tuple(sorted((p[x] for x in w))) for p in renames)))
        states = new
    return states

def small(T, sets, J):
    bans = [sum((1 << i for i, y in enumerate(J) if x.isdisjoint(y))) for x in sets if T <= x]
    return max([0] + [len(t) - union(t).bit_count() for r in (1, 2, 3) for t in combinations(bans, r)])

def union(t):
    a = 0
    for b in t:
        a |= b
    return a

def score(v, m, j, h, bad, d):
    I, J = independent(v, m)
    I = [x for x in I if sum((a < len(v) for a in x)) >= d]
    J = [x for x in J if sum((a < len(v) for a in x)) >= d]
    good = h - bad
    A = P = 0
    for t in combinations(range(m), 3):
        T = set(t)
        a = sum((T <= x for x in I))
        A = max(a + good * (T in J), A)
        p = a + (good - 1) * (T in J) - sum((T.isdisjoint(x) for x in J))
        P = max(P, p, small(T, I, J))
    for t in combinations(range(m), 2):
        T = set(t)
        A = max(A, sum((T <= x for x in J)) if good else 0)
        P = max(P, small(T, J, J), sum((T <= x for x in J)) - sum((T.isdisjoint(x) for x in J)))
    unit = int(any(not any(x.isdisjoint(y) for y in J) for x in I+J))
    return (len(I) - bad * A - (h - bad) * P, len(I), bad, A, P, unit)


def verify():
    from math import comb
    limits = {15:2, 16:5, 17:8, 18:11}
    for n in range(15,37):
        for r in range(limits.get(n,n-6)):
            assert priced(n,3*(n-7)+r,27+(n-4)*(n-7-r)+r)
    def gap(n):
        return comb(n,4)-(n-7)*(comb(n-1,3)-comb(n-5,3)+1)-26
    row = list(map(gap,range(37,42)))
    while row:
        assert row[0]>0
        row=[b-a for a,b in zip(row,row[1:])]
    for n in range(9,19):
        r=limits.get(n,0)
        count=0
        for j in range(n-6-r):
            h=n-7-j
            for m in range(max(8,7+j),n+1):
                threshold=27+(m-3)*(h-r)+r
                if priced(m,3*j,threshold):continue
                for v in traces(m,j,threshold):
                    if (m,j,v)==(8,1,(1,1,1)):continue
                    if len(independent(v,m)[0])>=threshold:continue
                    bound=2*(m-7-j)+3*j-sum(x.bit_count() for x in v)
                    for b in range(min(h,bound)+1):
                        scores=[score(v,m,j,h,b,d) for d in range(3)]
                        for i in range(max(0,b-r),min(h-r,b)+1):
                            assert any(size-i*A-(h-r-i)*P-(b-i)-(r-b+i)*unit>=27
                                       for _,size,_,A,P,unit in scores),(n,m,j,v,b,i)
                            count+=1
        print(n,count)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    verify()

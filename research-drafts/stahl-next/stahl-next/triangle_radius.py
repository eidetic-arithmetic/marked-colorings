"""Exact finite checks for triangle-radius.md."""
from math import comb as C
from itertools import combinations, permutations
from functools import cache

@cache
def patterns(j):
    if not j:
        return {()}
    renames = [[sum(1 << p[i] for i in range(j) if x >> i & 1)
                for x in range(1 << j)] for p in permutations(range(j))]
    reps = set()
    for old in patterns(j-1):
        for l in range(4):
            for ids in combinations(range(len(old)), l):
                v = [x + ((1 << (j-1)) if i in ids else 0) for i,x in enumerate(old)]
                v += [1 << (j-1)] * (3-l)
                if len(v)<=12:
                    reps.add(min(tuple(sorted(p[x] for x in v)) for p in renames))
    return reps

def independent(v,m):
    v = v+(0,)*(m-len(v))
    def ind(X):
        return all(not v[a]&v[b] for a,b in combinations(X,2))
    I = [set(x) for x in combinations(range(m),4) if ind(x)]
    J = [set(x) for x in combinations(range(m),3) if ind(x)]
    return I,J


def certify(v,m):
    I,J = independent(v,m)
    # Remove isolated triples. Every remaining triple has at least three partners.
    degree = [sum(x.isdisjoint(y) for y in J) for x in J]
    assert all(d == 0 or d >= 3 for d in degree)
    J = [x for d,x in zip(degree,J) if d]
    owner = {}

    def augment(x, seen):
        for a,y in enumerate(J):
            if a in seen or not x.isdisjoint(y):
                continue
            seen.add(a)
            if a not in owner or augment(owner[a],seen):
                owner[a] = x
                return True
        return False

    for x in I:
        augment(x,set())
        if len(owner) == 27:
            assert len({tuple(sorted(t)) for t in owner.values()}) == 27
            assert all(J[a].isdisjoint(t) for a,t in owner.items())
            return
    raise AssertionError(v)


def priced(m,e,h):
    rows=[]
    for j in range(1,m+1):
        a,r=divmod(m,j)
        rows.append((j*C(a,2)+r*a,sum(C(r,i)*C(j-r,4-i)*(a+1)**i*a**(4-i) for i in range(5))))
    # require I + p*(edges-e) >= h
    from fractions import Fraction
    p=max([0]+[Fraction(h-i,k-e) for k,i in rows if k>e])
    return all(i+p*(k-e)>=h for k,i in rows)


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    def deficit(n):
        return C(n,4)-(n-7)*(C(n-1,3)-C(n-5,3)+1)-26
    row = [deficit(n) for n in range(37,42)]
    while row:
        assert row[0]>0
        row = [y-x for x,y in zip(row,row[1:])]
    for m in range(8,20):
        for j in range(m-7+int(m>=13)):
            assert priced(m,3*j,27+3*(12-j))
    for j in range(6):
        m = 7+j
        if m in (9,10):
            # One triangle truncated to a pair. Remove its private vertex.
            assert min(len(independent(v[:i]+v[i+1:],m)[0]) for v in patterns(j)
                       if len(v)<=m+1 for i,x in enumerate(v)
                       if x.bit_count()==1) >= 27+3*(12-j)
        if m in (11,12):
            assert priced(m,3*j-2,27+3*(12-j))
        cases = [v for v in patterns(j) if len(v)<=m]
        for v in cases:
            certify(v,m)
        print(j, 'triangles, patterns checked',len(cases))

if __name__ == '__main__':
    verify()

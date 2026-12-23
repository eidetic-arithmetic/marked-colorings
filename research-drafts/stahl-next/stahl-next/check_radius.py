"""Direct finite checks of the upper-bound constructions on special points."""
from itertools import combinations
from math import comb


def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def check(k, r, n):
    m = k+1 if r == 1 else (10 if r == 3 else 2*r+3)
    b = m-2*r-1
    traces = [set(T) for j in range(k+1) for T in combinations(range(m),j)]
    if r == 1:
        def accepts(i,T):
            later = set(range(i+1,m))
            return (i in T and bool(T & later)) or later <= T
    else:
        def accepts(i,T):
            return len(T & set(range(3*i,3*i+3))) >= 2
    for i in range(b):
        F = [T for T in traces if accepts(i,T)]
        assert all(T & S for T in F for S in F)
    def gap(T):
        return max(0,len(T)-r-sum(accepts(i,T) for i in range(b)))
    assert all(not gap(T) for T in traces if len(T) <= r)
    assert sum(gap(T) for T in traces if len(T)==r+1) == [0,3,9,27][r]
    value = sum(gap(T)*C(n-m,k-len(T)) for T in traces)
    if r == 1:
        assert value == (3*C(n-4,k-2)+4*C(n-4,k-3)+2*C(n-4,k-4)
                         -sum(C(n-i,k-i+1) for i in range(5,k+2)))
    if (k,r) == (4,2):
        assert value == 9*n-37


if __name__ == '__main__':
    for k in range(2,9):
        for r in range(1,min(k,4)):
            for n in [max(10,2*k+1), 3*k, 100]:
                check(k,r,n)
    print('Trace intersections and loss counts checked through rank eight.')

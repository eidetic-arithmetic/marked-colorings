"""Necessary congruences for a 43-site tenfold cover. No external packages."""
from itertools import combinations, combinations_with_replacement as multisets, product
from functools import cache

V = range(12)
edges = list(combinations(V, 2))

@cache
def feasible(u):
    # The row sums of the nonnegative second slacks are nine.
    return all(sum((x+y-89) % 4 for y in u) - (2*x-89) % 4 <= 9 for x in u)

def cycles(n, lower=2):
    if not n:
        yield ()
    for j in range(lower,n+1):
        for rest in cycles(n-j,j):
            yield (j,)+rest

def matrices(r):
    T = [[81+(2*(x+y)-38)%5 for x in r] for y in r]
    free = [(903-sum(T[i])+T[i][i])//5 for i in V]
    if min(free)<0:
        return
    active = [i for i in V if free[i]]
    if not active:
        yield T
        return
    assert len({r[i] for i in active})==1
    h = free[active[0]]
    assert (h,len(active)) in ((1,8),(2,10))
    for parts in ([(2,)*4] if h==1 else cycles(10)):
        R = [row[:] for row in T]
        start = 0
        for j in parts:
            block = active[start:start+j]
            start += j
            for a,b in list(zip(block,block[1:]+block[:1]))[:j if h==2 else 1]:
                R[a][b] += 5
                R[b][a] += 5
        yield R

def check():
    if not __debug__:
        raise RuntimeError("Run with assertions")
    rows = assignments = 0
    for r in multisets(range(5),12):
        if sum(r)%5:
            continue
        for T in matrices(r):
            rows += 1
            assert all(sum(T[i])-T[i][i]==903 for i in V)
            low = [(i,j) for i,j in edges if T[i][j]==81]
            for bits in product((0,1),repeat=12):
                d = [x+5*((x-y)%2) for x,y in zip(r,bits)]
                if sum(d)%10!=5:
                    continue
                assignments += 1
                def pair(a,b):
                    return (2*(d[a]+d[b])+43-T[a][b])//5
                for i,j in low:
                    n1 = d[i]+d[j]-2*pair(i,j)
                    u = tuple(sorted((n1+2*d[k]+pair(i,k)+pair(j,k))%4
                                     for k in V if k not in (i,j)))
                    if not feasible(u):
                        break
                else:
                    raise AssertionError((r,T,d))
    print(rows, 'matrices,', assignments, 'residue assignments, none survive')

if __name__=='__main__':
    check()

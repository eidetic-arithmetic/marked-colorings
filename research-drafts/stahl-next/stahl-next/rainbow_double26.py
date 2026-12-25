"""Joint rainbow palette test. Requires python-sat (tested with 1.9.dev27)."""
from itertools import combinations, permutations, product
from pysat.solvers import Solver

# Three outside points 0..2, side slots 0..3, 4..7, marks 8..12.
def cases(budget):
    edges = [(i,j) for i in range(3) for j in range(13) if j not in (i,i+4)]
    seen = set()
    for e in combinations(edges,budget):
        if e in seen:
            continue
        marks = sorted({j for i,j in e if j>=8})
        for p in permutations(range(3)):
            for swap in (0,4):
                slots = [((p+(3,))[j%4]+4*(j//4))^swap for j in range(8)]
                for m in permutations(range(8,13),len(marks)):
                    relabel = dict(enumerate(slots)) | dict(zip(marks,m))
                    seen.add(tuple(sorted((p[i],relabel[j]) for i,j in e)))
        yield e

def clauses(e):
    # Bit positions 0..12 as above, positions 13..15 outside.
    forbidden = [(1<<(13+i)) | (1<<j) for i,j in
                 list(e)+[(i,i+s) for i in range(3) for s in (0,4)]]
    masks = [sum(1<<x for x in t) for t in combinations(range(16),5)]
    marks = 31<<8
    def demand(a):
        return 1+(a&marks).bit_count()+((a>>12)&1)
    sites = [a for a in masks if not (a&15 and a&240) and (a&marks).bit_count()<=3
             and all(a&b != b for b in forbidden)]
    # Two outside points plus three marks, then the two opposite sides.
    w = next(a for a in sites if (a&marks).bit_count()==3 and not a&255)
    i,j = [x for x in range(8,13) if not w>>x&1]
    fixed = [15+(1<<i),240+(1<<j),w]
    sites = fixed+sorted(set(sites)-set(fixed),key=lambda a:(-demand(a),a))
    for i,a in enumerate(sites):
        if i<3:
            for c in range(1,11):
                yield [(10*i+c)*(1 if sum(map(demand,fixed[:i]))<c<=sum(map(demand,fixed[:i+1])) else -1)]
        else:
            for C in combinations(range(1,11),11-demand(a)):
                yield [10*i+c for c in C]
        for j,b in enumerate(sites[:i]):
            if not a&b:
                for c in range(1,11):
                    yield [-10*i-c,-10*j-c]

def check(e):
    with Solver(name='glucose4',with_proof=True) as s, Solver(name='m22') as v:
        for clause in clauses(e):
            s.add_clause(clause)
            v.add_clause(clause)
        if s.solve():
            return e,'SAT'
        proof=s.get_proof()
        for line in proof:
            if line.startswith('d'):
                continue
            clause=list(map(int,line.split()))[:-1]
            if v.propagate(assumptions=[-x for x in clause])[0]:
                raise ValueError((e,line))
            if not clause or not v.add_clause(clause,no_return=False):
                return e,len(proof)
        raise ValueError('incomplete proof')


from multiprocessing import Pool
def doublecases():
    for e in cases(2):
        yield e
        for m in sorted({j for i,j in e if j>=8}):
            yield tuple((i,12 if j==m else j) for i,j in e)
if __name__=='__main__':
    rows=list(doublecases())
    print(len(rows),flush=True)
    with Pool(3) as pool:
        for r in pool.imap_unordered(check,rows):
            if r[1]=="SAT": raise ValueError(r)
            print(r,flush=True)

from itertools import combinations, permutations
from pysat.solvers import Solver
def patterns():
    edges=[(i,j) for i in range(4) for j in range(13) if j not in (i,i+4)]
    seen=set()
    for e in combinations(edges,2):
        if e in seen:continue
        for p in permutations(range(4)):
            for m in permutations(range(8,13)):
                rel=p+tuple(x+4 for x in p)+m
                seen.add(tuple(sorted((p[i],rel[j]) for i,j in e)))
        yield e
def clauses(e):
    # Bit positions 0..12 as above, positions 13..16 outside.
    forbidden = [(1<<(13+i)) | (1<<j) for i,j in
                 list(e)+[(i,i+s) for i in range(4) for s in (0,4)]]
    masks = [sum(1<<x for x in t) for t in combinations(range(17),5)]
    marks = 31<<8
    def demand(a):
        return 1+(a&marks).bit_count()
    sites = [a for a in masks if not (a&15 and a&240) and demand(a)<=3 and a&15!=15
             and all(a&b != b for b in forbidden)]
    # Fix three disjoint sites of demands 2,3,3. Omit all X+i.
    w = next(a for a in sites if demand(a)==3 and not a&255)
    i,j,h = [x for x in range(8,13) if not w>>x&1]
    z = next(a for a in sites if not a&(w|240|(1<<i)) and demand(a)==3)
    fixed = [240+(1<<i),w,z]
    sites = fixed+sorted(set(sites)-set(fixed),key=lambda a:(-demand(a),a))
    for i,a in enumerate(sites):
        if i<3:
            for c in range(1,10):
                yield [(9*i+c)*(1 if c in (range(1,3),range(3,6),range(6,9))[i] else -1)]
        else:
            for C in combinations(range(1,10),10-demand(a)):
                yield [9*i+c for c in C]
        for j,b in enumerate(sites[:i]):
            if not a&b:
                for c in range(1,10):
                    yield [-9*i-c,-9*j-c]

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

if __name__=='__main__':
    from multiprocessing import Pool
    rows=list(patterns())
    print(len(rows),flush=True)
    with Pool(3) as pool:
        for r in pool.imap_unordered(check,rows):
            if r[1]=="SAT": raise ValueError(r)
            print(r,flush=True)

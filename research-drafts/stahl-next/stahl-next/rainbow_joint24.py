"""Remaining rows for the five-unit exclusion at order 24."""
from rainbow_joint25 import cases, check as triple_check
from itertools import combinations
from pysat.solvers import Solver

def clauses(e):
    # Bit positions 0..12 as above, positions 13..16 outside.
    forbidden = [(1<<(13+i)) | (1<<j) for i,j in
                 list(e)+[(i,i+s) for i in range(4) for s in (0,4)]]
    masks = [sum(1<<x for x in t) for t in combinations(range(17),5)]
    marks = 31<<8
    def demand(a):
        return 1+(a&marks).bit_count()
    sites = [a for a in masks if not (a&15 and a&240) and demand(a)<=3 
             and all(a&b != b for b in forbidden)]
    # Fix disjoint sites of demands 2,2,3.
    w = (7<<13)+(3<<11)
    fixed = [15+(1<<8),240+(1<<9),w]
    assert set(fixed)<=set(sites)
    sites = fixed+sorted(set(sites)-set(fixed),key=lambda a:(-demand(a),a))
    for i,a in enumerate(sites):
        if i<3:
            for c in range(1,10):
                yield [(9*i+c)*(1 if c in (range(1,3),range(3,5),range(5,8))[i] else -1)]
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


def triples():
    for e in cases(3):
        if len({i for i,j in e})>1 and e!=((0,8),(1,8),(2,8)):
            yield e

def fours():
    for a,b in [(0,1),(0,4),(0,5),(0,8),(0,9),(8,9),(9,10)]:
        yield ((0,8),(1,8),(2,8),(3,a),(3,b))

if __name__=="__main__":
    from multiprocessing import Pool
    import sys
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 1) as pool:
        for fn,rows,size in [(triple_check,list(triples()),123),(check,list(fours()),7)]:
            if len(rows)!=size:
                raise ValueError("coverage")
            for e,n in pool.imap_unordered(fn,rows):
                if n=="SAT":
                    raise ValueError(e)
                print(e,n,flush=True)

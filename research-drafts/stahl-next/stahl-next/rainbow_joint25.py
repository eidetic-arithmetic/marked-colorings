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
        return 1+(a&marks).bit_count()
    sites = [a for a in masks if not (a&15 and a&240) and demand(a)<=4
             and all(a&b != b for b in forbidden)]
    # Two outside points plus three marks, then the two opposite sides.
    w = next(a for a in sites if demand(a)==4 and not a&255)
    i,j = [x for x in range(8,13) if not w>>x&1]
    fixed = [15+(1<<i),240+(1<<j),w]
    sites = fixed+sorted(set(sites)-set(fixed),key=lambda a:(-demand(a),a))
    for i,a in enumerate(sites):
        if i<3:
            for c in range(1,10):
                yield [(9*i+c)*(1 if c in (range(1,3),range(3,5),range(5,9))[i] else -1)]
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

def canon(e):
    marks=sorted({j for i,j in e if j>=8})
    def codes():
        for p in permutations(range(3)):
            for swap in (0,4):
                slots=[((p+(3,))[j%4]+4*(j//4))^swap for j in range(8)]
                for m in permutations(range(8,8+len(marks))):
                    relabel=dict(enumerate(slots)) | dict(zip(marks,m))
                    yield tuple(sorted((p[i],relabel[j]) for i,j in e))
    return min(codes())
def options():
    reps={}
    for e in cases(3):
        if len(set(i for i,j in e))!=3:continue
        for j in range(13):
            if j in (3,7):continue
            opts=set()
            for h in range(4):
                def r(i):return 3 if i==h else h if i==3 else i
                opts.add(canon([(r(i),4*(y//4)+r(y%4) if y<8 else y) for i,y in e+((3,j),) if i!=h]))
            reps[frozenset(opts)]=1
    return set(reps)
def cover():
    todo=options()
    while todo:
        x=min(set.union(*map(set,todo)),key=lambda x:(-sum(x in z for z in todo),x))
        yield x
        todo={z for z in todo if x not in z}

if __name__=='__main__':
    from multiprocessing import Pool
    import sys
    common=((0,8),(1,8),(2,8))
    rows=list(cases(2))+[e for e in cover() if e!=common]
    if len(rows)!=47 or any(not (x & set(rows)) and x!={common} for x in options()):
        raise ValueError('coverage')
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 1) as pool:
        for e,count in pool.imap_unordered(check,rows):
            if count=='SAT':
                raise ValueError(e)
            print(e,count,flush=True)
    print('All 47 contradictions verified')

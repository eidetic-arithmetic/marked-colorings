"""A nine-letter test for actual list incidences after star extraction."""
from itertools import combinations
from pysat.solvers import Solver

B = frozenset(range(9))
T, E = [list(map(frozenset, combinations(B, r))) for r in (3, 4)]
def unweighted():
    # F(A,c) for c<3 says the residual name c occurs on the four-set A.
    # At triples, labels 0..2 mean a missing residual color, 3 and 4 are
    # the parts of the alleged bipartition. 5+j means a missing star at j.
    v = {(a,c): i+1 for i,(a,c) in enumerate(
        (a,c) for a in T+E for c in range(14 if len(a)==3 else 3))}
    with Solver(name="cadical195") as s:
        for a in T:
            s.add_clause([v[a,c] for c in range(5)] + [v[a,5+j] for j in B-a])
        for a in E:
            s.add_clause([v[a,c] for c in range(3)])
        for fam, colors in ((T,(3,4)),(E,range(3))):
            for a,b in combinations(fam,2):
                if not a&b:
                    for c in colors:
                        s.add_clause([-v[a,c],-v[b,c]])
        for a in T:
            for b in E:
                if a&b: continue
                for c in range(3):
                    s.add_clause([-v[a,c],-v[b,c]])
                for j in b:
                    for c,d in combinations(range(3),2):
                        s.add_clause([-v[a,5+j],v[b,c],v[b,d]])
        # A good triple can be moved to 012, with the two parts swapped
        # if necessary. If all triples are bad simply recolor 012 by 3.
        s.add_clause([v[T[0],3]])
        s.add_clause([v[E[0],0]])
        print("nine-letter ordinary variables",s.nof_vars(),"clauses",s.nof_clauses())
        if s.solve(): raise AssertionError("compatible ordinary labels")
        print("nine-letter ordinary UNSAT")
if __name__=="__main__":unweighted()

"""Replay the eight-letter window obstruction with PySAT."""
from itertools import combinations, permutations
from pysat.solvers import Cadical195

def check():
    ids = {A:i for i,A in enumerate(combinations(range(8),3),1)}
    windows = {tuple(sorted(ids[tuple(sorted(p[i:i+3]))] for i in range(4)))
               for p in permutations(range(8),6)}
    with Cadical195() as s:
        for A,B in combinations(ids,2):
            if set(A).isdisjoint(B):
                for offset in (0,56):
                    s.add_clause([-ids[A]-offset,-ids[B]-offset])
        for w in sorted(windows):
            s.add_clause([i+j for i in w for j in (0,56)])
        answer = s.solve()
        print(len(windows), 'windows, satisfiable:', answer)
        if answer is not False:
            raise RuntimeError(s.get_model())

if __name__ == '__main__':
    check()

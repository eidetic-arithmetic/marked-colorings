"""Bounded SAT experiment for one marked residual; no proof claim on timeout."""
from itertools import combinations
from pathlib import Path
import json
import sys
from pysat.solvers import Solver

n, palette = 11, 5
sets = [sum(1 << i for i in s) for s in combinations(range(n), 4)]
def var(i, c): return i * palette + c + 1
clauses = []
for i, s in enumerate(sets):
    vs = [var(i, c) for c in range(palette)]
    demand = 2 if s & 1 else 1
    clauses += [list(z) for z in combinations(vs, palette - demand + 1)]
    clauses += [[-v for v in z] for z in combinations(vs, demand + 1)]
for i, s in enumerate(sets):
    for j in range(i):
        if not s & sets[j]:
            clauses += [[-var(i,c), -var(j,c)] for c in range(palette)]
# Palette symmetry only: the first marked set has exactly colors 0 and 1;
# one chosen disjoint unmarked set has color 2.
clauses += [[var(0,0)], [var(0,1)]]
j = next(i for i,s in enumerate(sets) if not s & sets[0])
clauses += [[var(j,2)]]
budget = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
solver_name = sys.argv[2] if len(sys.argv)>2 else 'g4'
with Solver(name=solver_name, bootstrap_with=clauses, with_proof=True) as solver:
    solver.conf_budget(budget)
    answer = solver.solve_limited()
    print(json.dumps({'answer': answer, 'variables': 1650, 'clauses': len(clauses),
                      'statistics': solver.accum_stats()}), flush=True)
    if answer is False:
        proof = solver.get_proof()
        Path('residual-experiment.drup').write_text('\n'.join(proof)+'\n')
        with Path('residual-experiment.cnf').open('w') as f:
            f.write(f'p cnf 1650 {len(clauses)}\n')
            f.writelines(' '.join(map(str,c))+' 0\n' for c in clauses)
    if answer is True:
        positive = set(v for v in solver.get_model() if v > 0)
        lists = [[c for c in range(palette) if var(i,c) in positive] for i in range(len(sets))]
        assert all(len(lists[i]) == (2 if s & 1 else 1) for i,s in enumerate(sets))
        assert all(set(lists[i]).isdisjoint(lists[j]) for i,s in enumerate(sets)
                   for j in range(i) if not s & sets[j])
        Path('residual-model.json').write_text(json.dumps({'sets':sets,'lists':lists})+'\n')

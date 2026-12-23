#!/usr/bin/env python3
"""Optional regeneration of the two eleven-point pair-loss proof searches.

Requires python-sat. Outputs go to .build/regenerated-pair-loss; archived
certificates are not modified. Verification uses verify_pair_loss.py and
does not require a SAT solver.
"""
from itertools import combinations
from pathlib import Path
import gzip
import json
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent


def main():
    vertices = list(combinations(range(11), 4))
    out = HERE / '.build' / 'regenerated-pair-loss'
    out.mkdir(exist_ok=True, parents=True)

    def var(i, c):
        return 5 * i + c + 1

    for label, pair in [('inside', {0, 1}), ('outside', {1, 2})]:
        demands = [1 + int(0 in s) - int(pair.issubset(s)) for s in vertices]
        clauses = []
        for i, demand in enumerate(demands):
            vs = [var(i, c) for c in range(5)]
            clauses.extend(list(t) for t in combinations(vs, 6 - demand))
            clauses.extend([-v for v in t] for t in combinations(vs, demand + 1))
        for i, s in enumerate(vertices):
            for j, t in enumerate(vertices[:i]):
                if not set(s).intersection(t):
                    clauses.extend([-var(i, c), -var(j, c)] for c in range(5))
        a = next(i for i, d in enumerate(demands) if d == 2)
        c = next(i for i, d in enumerate(demands)
                 if d == 1 and not set(vertices[a]).intersection(vertices[i]))
        clauses.extend([[var(a, 0)], [var(a, 1)], [var(c, 2)]])
        with Solver(name='g4', bootstrap_with=clauses, with_proof=True) as solver:
            solver.conf_budget(100000)
            answer = solver.solve_limited()
            record = {'label': label, 'pair': sorted(pair), 'anchors': [a, c],
                      'answer': answer, 'statistics': solver.accum_stats()}
            print(json.dumps(record), flush=True)
            if answer is False:
                name = 'n11-e1-pair-core-' + label
                cnf = (f'p cnf 1650 {len(clauses)}\n' +
                       ''.join(' '.join(map(str, row)) + ' 0\n' for row in clauses)).encode()
                proof = ('\n'.join(solver.get_proof()) + '\n').encode()
                (out / (name + '.cnf.gz')).write_bytes(gzip.compress(cnf, mtime=0))
                (out / (name + '.drup.gz')).write_bytes(gzip.compress(proof, mtime=0))
                (out / (name + '.generation.json')).write_text(json.dumps(record, indent=2) + '\n')


if __name__ == '__main__':
    main()

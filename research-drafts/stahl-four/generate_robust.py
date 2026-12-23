#!/usr/bin/env python3
"""Optional search regeneration. Pass 1 for inside or 0 for outside.

Requires python-sat. Proof replay uses verify_robust.py and requires no solver.
Regenerated outputs go to .build/regenerated-robust; archived certificates are preserved.
"""
from pathlib import Path
from itertools import combinations
import sys,gzip,json
HERE=Path(__file__).resolve().parent
from residual_sat import instance,cnf_bytes
from pysat.solvers import Solver
inside=int(sys.argv[1]);sets,b,raw=instance(11,(1,));exc=sum(1<<i for i in ((0,4,5,6)if inside else(1,2,4,5)));idx=sets.index(exc);vs=[b*idx+c+1 for c in range(b)];vset=set(vs)
clauses=[c for c in raw if not(c and all(abs(v)in vset for v in c))]
demand=(2 if inside else 1)-1
clauses.extend(list(z)for z in combinations(vs,b-demand+1))
clauses.extend([-v for v in z]for z in combinations(vs,demand+1))
name='n11-e1-exception-'+('inside'if inside else'outside')
with Solver(name='g4',bootstrap_with=clauses,with_proof=True)as s:
 s.conf_budget(100000);answer=s.solve_limited();print(json.dumps({'name':name,'answer':answer,'stats':s.accum_stats()}),flush=True)
 if answer is False:
  out=HERE/'.build'/'regenerated-robust';out.mkdir(exist_ok=True,parents=True)
  (out/(name+'.cnf.gz')).write_bytes(gzip.compress(cnf_bytes(b*len(sets),clauses),mtime=0))
  (out/(name+'.drup.gz')).write_bytes(gzip.compress(('\n'.join(s.get_proof())+'\n').encode(),mtime=0))
  (out/(name+'.generation.json')).write_text(json.dumps({'exception':exc,'demand':demand,'stats':s.accum_stats()})+'\n')

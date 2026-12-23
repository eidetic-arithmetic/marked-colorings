"""Generate specialized marked-Kneser CNFs and optional proof-producing searches."""
from itertools import combinations
from pathlib import Path
from math import comb
import argparse
import gzip
import json
import hashlib

def instance(n, marks):
    marks = tuple(marks) + (0,) * (n-len(marks))
    assert len(marks) == n and min(marks) >= 0
    palette = n + sum(marks) - 7
    tuples = tuple(combinations(range(n), 4))
    sets = tuple(sum(1 << i for i in s) for s in tuples)
    index = {s:i for i,s in enumerate(sets)}
    def var(i,c): return palette*i+c+1
    clauses = []
    for i,s in enumerate(tuples):
        vs = [var(i,c) for c in range(palette)]
        demand = 1 + sum(marks[j] for j in s)
        if demand > palette:
            clauses.append([])
            continue
        clauses.extend(list(z) for z in combinations(vs,palette-demand+1))
        clauses.extend([-v for v in z] for z in combinations(vs,demand+1))
    for i,s in enumerate(sets):
        comp = [j for j in range(n) if not s >> j & 1]
        for t in combinations(comp,4):
            j = index[sum(1 << p for p in t)]
            if j < i:
                clauses.extend([-var(i,c),-var(j,c)] for c in range(palette))
    # All lists on this disjoint collection have disjoint palettes, so one
    # simultaneous palette permutation makes these prescribed lists exact.
    next_color = 0
    for start in range(0,n-3,4):
        s = tuple(range(start,start+4))
        i = index[sum(1<<p for p in s)]
        demand = 1 + sum(marks[j] for j in s)
        clauses.extend([var(i,c)] for c in range(next_color,next_color+demand))
        next_color += demand
    assert next_color <= palette
    return sets, palette, clauses

def cnf_bytes(nvars,clauses):
    return (f'p cnf {nvars} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)).encode()

def main():
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int)
    p.add_argument('marks',help='positive parts, comma separated')
    p.add_argument('--budget',type=int,default=10000)
    p.add_argument('--solver',default='g4')
    p.add_argument('--output',type=Path,default=Path('certificates'))
    a=p.parse_args()
    parts=tuple(map(int,a.marks.split(',')))
    sets,b,clauses=instance(a.n,parts)
    from pysat.solvers import Solver
    name=f'n{a.n}-e'+ '-'.join(map(str,parts))
    print(json.dumps({'instance':name,'vertices':len(sets),'colors':b,'clauses':len(clauses)}),flush=True)
    with Solver(name=a.solver,bootstrap_with=clauses,with_proof=True) as s:
        s.conf_budget(a.budget)
        answer=s.solve_limited()
        receipt={'instance':name,'n':a.n,'marks':parts,'colors':b,'answer':answer,
                 'variables':b*len(sets),'clauses':len(clauses),'statistics':s.accum_stats()}
        print(json.dumps(receipt),flush=True)
        if answer is False:
            a.output.mkdir(exist_ok=True,parents=True)
            cnf=cnf_bytes(b*len(sets),clauses)
            proof=('\n'.join(s.get_proof())+'\n').encode()
            receipt.update(cnf_sha256=hashlib.sha256(cnf).hexdigest(),
                           proof_sha256=hashlib.sha256(proof).hexdigest())
            for suffix,data in [('cnf.gz',cnf),('drup.gz',proof)]:
                (a.output/(name+'.'+suffix)).write_bytes(gzip.compress(data,mtime=0))
            (a.output/(name+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
        elif answer is True:
            positive=set(v for v in s.get_model() if v>0)
            lists=[[c for c in range(b) if b*i+c+1 in positive] for i in range(len(sets))]
            Path(name+'-MODEL.json').write_text(json.dumps({'sets':sets,'lists':lists})+'\n')

if __name__=='__main__': main()

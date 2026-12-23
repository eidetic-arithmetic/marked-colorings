#!/usr/bin/env python3
"""Independently reconstruct and replay the two one-exception certificates.

Requires only Python's standard library and a C++17 compiler; no SAT solver.
"""
from itertools import combinations
from pathlib import Path
import gzip
import hashlib
import json
import subprocess

HERE=Path(__file__).resolve().parent
ORBITS={'inside':((0,4,5,6),32984,11481),
        'outside':((1,2,4,5),32982,10987)}

def audit_formula(raw,orbit):
    exception,clause_count,_=ORBITS[orbit]
    vertices=list(combinations(range(11),4))
    idx=vertices.index(exception)
    def var(i,c): return 5*i+c+1
    def local(i,demand):
        vs=[var(i,c) for c in range(5)]
        clauses=[list(t) for t in combinations(vs,6-demand)]
        clauses.extend([-v for v in t] for t in combinations(vs,demand+1))
        # Independently verify the exact-cardinality meaning, including zero.
        for mask in range(32):
            valuation={vs[c]:bool(mask>>c&1) for c in range(5)}
            satisfied=all(any(valuation[abs(x)]==(x>0) for x in row)
                          for row in clauses)
            assert satisfied==(mask.bit_count()==demand)
        return clauses
    expected=[]
    for i,s in enumerate(vertices):
        if i!=idx:
            expected.extend(local(i,2 if 0 in s else 1))
    edges=0
    for i,s in enumerate(vertices):
        for j in range(i):
            if set(s).isdisjoint(vertices[j]):
                expected.extend([[-var(i,c),-var(j,c)] for c in range(5)])
                edges+=1
    first=vertices.index((0,1,2,3))
    second=vertices.index((4,5,6,7))
    assert idx not in (first,second)
    expected.extend([[var(first,0)],[var(first,1)],[var(second,2)]])
    demand=int(0 in exception)
    expected.extend(local(idx,demand))
    lines=raw.decode().splitlines()
    assert lines[0]==f'p cnf 1650 {clause_count}'
    actual=[]
    for line in lines[1:]:
        row=list(map(int,line.split()))
        assert row.pop()==0
        actual.append(row)
    assert len(actual)==clause_count and actual==expected and edges==5775
    return {'exception':exception,'exception_demand':demand,
            'variables':1650,'clauses':clause_count,'disjoint_pairs':edges,
            'input_audit':'independent exact clause-for-clause reconstruction',
            'local_cardinalities':'all 32 assignments checked for every local clause block'}

def main():
    build=HERE/'.build'; build.mkdir(exist_ok=True)
    source=HERE/'check_drup.cpp'; exe=build/'check_drup_robust'
    if not exe.exists() or exe.stat().st_mtime<source.stat().st_mtime:
        subprocess.run(['g++','-O3','-std=c++17',str(source),'-o',str(exe)],check=True)
    results={}
    for orbit,(_,_,additions) in ORBITS.items():
        name='n11-e1-exception-'+orbit
        receipt=json.loads((HERE/'certificates'/(name+'.json')).read_text())
        raw={}
        for suffix in ('cnf','drup'):
            data=gzip.decompress((HERE/'certificates'/(name+'.'+suffix+'.gz')).read_bytes())
            assert hashlib.sha256(data).hexdigest()==receipt[suffix+'_sha256']
            (build/(name+'.'+suffix)).write_bytes(data)
            raw[suffix]=data
        result=audit_formula(raw['cnf'],orbit)
        replay=subprocess.run([str(exe),str(build/(name+'.cnf')),str(build/(name+'.drup'))],
                              text=True,capture_output=True,check=True)
        assert f'{additions} RUP additions' in replay.stdout
        assert 'final empty clause' in replay.stdout
        result['proof_replay']=replay.stdout.strip()
        results[orbit]=result
        print('PASS:',name,replay.stdout.strip(),flush=True)
    report={'theorem':'No five-color cover of the one-mark n11 residual even after one demand unit is deleted at any vertex',
            'orbits':results}
    (HERE/'robust-certificates.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__': main()

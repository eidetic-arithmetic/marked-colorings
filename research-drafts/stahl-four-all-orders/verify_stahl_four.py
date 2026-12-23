#!/usr/bin/env python3
"""Exact standard-library certificates; not a solution of all coloring tests."""
from collections import Counter
from itertools import combinations, product
from math import comb
import json
import gzip
import hashlib
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent

def four_sets(n):
    return tuple(frozenset(s) for s in combinations(range(n), 4))

def families(n=11):
    sets = four_sets(n)
    x = 0
    core = frozenset((1, 2, 3))
    exception = frozenset((1, 2, 3, 4))
    pages = frozenset((0, 4, 5))
    tri = frozenset((0, 1, 2))
    return {
        'HM': [s for s in sets if s == exception or (x in s and s & exception)],
        'G2': [s for s in sets if len(s & tri) >= 2],
        'G3': [s for s in sets if core <= s or (x in s and s & core)],
        'J2': [s for s in sets if (core <= s and s & pages) or pages <= s or (x in s and s & core)],
    }

def degree_certificates():
    expected = {
        'HM': (101, {100: 1, 37: 4, 26: 6}),
        'G2': (92, {64: 3, 22: 8}),
        'G3': (92, {85: 1, 43: 3, 22: 7}),
        'J2': (92, {90: 1, 38: 3, 27: 2, 22: 5}),
    }
    result = {}
    for name, fs in families().items():
        assert all(a & b for a, b in combinations(fs, 2))
        assert not set.intersection(*(set(s) for s in fs))
        ds = Counter(sum(i in s for s in fs) for i in range(11))
        assert (len(fs), dict(ds)) == expected[name]
        result[name] = {'size': len(fs), 'degrees': dict(sorted(ds.items()))}
    h = (26, 37, 100)
    k = (22, 27, 38, 43, 64, 85, 90)
    targets = {}
    for mark in (0, 1):
        target = 192 + 84 * mark
        rows = [(a, b, tail) for a, b in product(h, repeat=2)
                for tail in product(k, repeat=4) if a + b + sum(tail) == target]
        assert rows and {(a, b) for a, b, _ in rows} == {(26, 26)}
        targets[str(mark)] = {'target': target, 'solutions': len(rows),
                              'possible_HM_degree_pairs': [[26, 26]]}
    return {'families': result, 'equality_case': targets}

def count_rows():
    rows = []
    for n in range(11, 33):
        a = comb(n - 1, 3)
        loss = comb(n - 5, 3) - 1
        hm = a - loss
        gap = comb(n - 6, 2) - 1
        u = ((3 * n - 28) * a) // (4 * loss)
        for e in range(1, u + 8 - n):
            b = n + e - 7
            required = comb(n, 4) + e * a
            slack = b * hm - required
            assert slack >= 0
            rows.append(dict(n=n, E=e, b=b, A=a, HM=hm, gap=gap,
                             demand=required, slack=slack,
                             non_HM_upper=min(b, slack // gap),
                             excluded_by_two_non_HM=slack < 2 * gap,
                             excluded_by_three_non_HM=slack < 3 * gap))
    assert max(r['E'] for r in rows) == 5
    assert len({r['n'] for r in rows}) == 22
    return rows

def reduced_frontier():
    rows=[]
    for n in range(11,33):
        a=comb(n-1,3); d=comb(n-5,3)-1; g=comb(n-6,2)-1
        u3=((3*n-28)*a-12*g)//(4*d)
        q=u3-n+8
        rows.append({'n':n,'U3':u3,'Q':q,'fold':4*q-3,'price':q*n-6,
                     'status':'proved all folds' if n==11 else
                     'excluded as first failure' if q<2 else 'remaining sufficient test'})
    assert [r['Q'] for r in rows]==[3,4,4,5,5,5,4,4,4,4,4,4,3,3,3,3,2,2,2,2,2,1]
    return rows

def audit_n11_formula(raw):
    """Independent tuple/set reconstruction, without generator bit masks."""
    vertices=list(combinations(range(11),4))
    def v(i,c): return 5*i+c+1
    expected=[]
    for i,s in enumerate(vertices):
        demand=2 if 0 in s else 1
        vs=[v(i,c) for c in range(5)]
        local=[list(t) for t in combinations(vs,6-demand)]
        local.extend([-z for z in t] for t in combinations(vs,demand+1))
        expected.extend(local)
        for mask in range(32):
            val={vs[c]:bool(mask>>c&1) for c in range(5)}
            satisfied=all(any(val[abs(x)]==(x>0) for x in clause) for clause in local)
            assert satisfied==(mask.bit_count()==demand)
    edges=0
    for i,s in enumerate(vertices):
        for j in range(i):
            if set(s).isdisjoint(vertices[j]):
                expected.extend([[-v(i,c),-v(j,c)] for c in range(5)])
                edges+=1
    expected.extend([[v(0,0)],[v(0,1)]])
    expected.append([v(vertices.index((4,5,6,7)),2)])
    lines=raw.decode().splitlines()
    assert lines[0]=='p cnf 1650 32988'
    actual=[]
    for line in lines[1:]:
        row=list(map(int,line.split())); assert row.pop()==0
        actual.append(row)
    assert edges==5775 and actual==expected
    return {'variables':1650,'clauses':len(actual),'disjoint_pairs':edges,
            'formula_reconstruction':'exact clause-for-clause match'}

def replay_n11():
    certdir=HERE/'certificates'
    receipt=json.loads((certdir/'n11-e1.json').read_text())
    build=HERE/'.build'; build.mkdir(exist_ok=True)
    raw={}
    for suffix in ('cnf','drup'):
        data=gzip.decompress((certdir/('n11-e1.'+suffix+'.gz')).read_bytes())
        assert hashlib.sha256(data).hexdigest()==receipt[suffix+'_sha256']
        (build/('n11-e1.'+suffix)).write_bytes(data); raw[suffix]=data
    formula=audit_n11_formula(raw['cnf'])
    source=HERE/'check_drup.cpp'; exe=build/'check_drup'
    if not exe.exists() or exe.stat().st_mtime<source.stat().st_mtime:
        subprocess.run(['g++','-O3','-std=c++17',str(source),'-o',str(exe)],check=True)
    result=subprocess.run([str(exe),str(build/'n11-e1.cnf'),str(build/'n11-e1.drup')],
                          check=True,text=True,capture_output=True)
    assert '8961 RUP additions' in result.stdout and 'final empty clause' in result.stdout
    bad=build/'invalid-proof.drup'; bad.write_text('4 0\n0\n')
    rejection=subprocess.run([str(exe),str(build/'n11-e1.cnf'),str(bad)],
                             text=True,capture_output=True)
    assert rejection.returncode==9 and 'RUP rejected' in rejection.stderr
    formula['proof_replay']=result.stdout.strip()
    formula['invalid_proof_control']='rejected at first addition'
    return formula

def tail_certificate():
    def p(n):
        return 4 * (n - 6) * (comb(n - 5, 3) - 1) - (3 * n - 28) * comb(n - 1, 3)
    values = [p(n) for n in range(33, 38)]
    differences = []
    while values:
        differences.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    assert differences == [1540, 3852, 832, 88, 4]
    assert all(x > 0 for x in differences)
    return {'start': 33, 'forward_differences': differences}

def main():
    result = {'status': 'KG(11,4) all folds proved; general frontier remains',
              'degrees': degree_certificates(), 'tail': tail_certificate(),
              'rows': count_rows(), 'reduced_frontier':reduced_frontier(),
              'n11_certificate':replay_n11()}
    (HERE / 'certificates.json').write_text(json.dumps(result, indent=2) + '\n')
    print('PASS: family sizes, intersections, degree spectra and equality obstruction')
    print('PASS: original frontier, residual counts and infinite-tail differences')
    print('PASS: independent CNF reconstruction and standalone RUP proof replay')
    print('PASS: invalid proof rejected; KG(11,4) residual certificate verified')
    print('Remaining: size-four tests at ground sizes 12 through 31.')

if __name__ == '__main__':
    main()

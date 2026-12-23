#!/usr/bin/env python3
"""Exact arithmetic/template checks for the all-weight one-incidence theorem.

Replay the Boolean base cases separately with verify_robust.py.
The induction and structural implications are proved in robust-all-weights.tex.
"""
from itertools import combinations, product
from collections import Counter
from math import comb
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent

def templates(n):
    vs=[frozenset(s) for s in combinations(range(n),4)]
    x=0; E=frozenset((1,2,3)); B=frozenset((1,2,3,4))
    J=frozenset((0,4,5)); T=frozenset((0,1,2))
    return {
        'HM':[s for s in vs if s==B or (x in s and s&B)],
        'G2':[s for s in vs if len(s&T)>=2],
        'G3':[s for s in vs if E<=s or (x in s and s&E)],
        'J2':[s for s in vs if (E<=s and s&J) or J<=s or (x in s and s&E)],
    }

def main():
    result={'family_data':{},'degree_tolerance':{}}
    for n in (10,11):
        fs=templates(n); data={}
        for name,f in fs.items():
            assert all(s&t for s,t in combinations(f,2))
            assert not set.intersection(*(set(s) for s in f))
            ds=Counter(sum(i in s for s in f) for i in range(n))
            data[name]={'size':len(f),'degrees':dict(sorted(ds.items()))}
        assert data['HM']['size']=={10:75,11:101}[n]
        assert all(data[name]['size']=={10:70,11:92}[n] for name in ('G2','G3','J2'))
        result['family_data'][str(n)]=data
    A=tuple(result['family_data']['11']['HM']['degrees'])
    K=tuple(sorted(set().union(*(result['family_data']['11'][name]['degrees']
                                for name in ('G2','G3','J2')))))
    assert set(A)=={26,37,100}
    assert set(K)=={22,27,38,43,64,85,90}
    for target in (191,192,275,276):
        rows=[(a,b,z) for a,b in product(A,repeat=2) for z in product(K,repeat=4)
              if a+b+sum(z)==target]
        pairs={(a,b) for a,b,_ in rows}
        expected=set() if target in (191,275) else {(26,26)}
        assert pairs==expected
        result['degree_tolerance'][str(target)]={
            'solutions':len(rows),'HM_pairs':[list(p) for p in sorted(pairs)]}
    # Exact capacity arithmetic used at the exceptional small weights.
    assert 126-1-2*56==13
    assert 210+84-1==293 and 2*75+2*70==290
    assert 330+2*120-1==569
    assert 101+5*92==561 and 2*101+4*92==570
    assert comb(10,3)-comb(6,3)-comb(5,2)-comb(4,1)+3==89
    assert 330+3*120-1==689 and 7*101-689==18
    assert 3*92+4*101<689
    # Inductive deficits are increasing affine functions of total weight.
    assert (209+84*2)-75*(2+3)==2
    assert 84-75==9
    assert (329+120*4)-101*(4+4)==1
    assert 120-101==19
    # Stable-subgraph avoidance: a union bound, not a solver result.
    assert 4*25<210 and 6*9<126
    assert 55<330
    assert 182-1>3*56+3
    assert 35>3+1 and 35>5+1
    result['induction']={
        'nine_points_all_weights_margin':13,
        'ten_point_capacity_gap':{'slope':9,'intercept':-16,'starts_at_E':2},
        'eleven_point_capacity_gap':{'slope':19,'intercept':-75,'starts_at_E':4},
        'external_structural_inputs':['Erdos--Ko--Rado','Schrijver','Han--Kohayakawa','Huang--Peng'],
        'Boolean_base_case':'verify_robust.py: both n11 one-mark one-exception orbits'}
    (HERE/'robust-all-weights-certificates.json').write_text(json.dumps(result,indent=2)+'\n')
    print('PASS: template sizes, intersecting property, and degree spectra')
    print('PASS: degree tolerance targets 191, 192, 275, 276')
    print('PASS: small-weight capacities and affine induction margins')
    print('PASS: Schrijver avoidance and complementary-pair arithmetic')
    print('Boolean base cases: replay separately with verify_robust.py')

if __name__=='__main__': main()

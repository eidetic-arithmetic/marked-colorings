#!/usr/bin/env python3
"""Independently audit and replay the two eleven-point pair-loss proofs.

Requires Python's standard library and a C++17 compiler, but no SAT solver.
"""
from itertools import combinations
from pathlib import Path
import gzip
import hashlib
import json
import subprocess

HERE = Path(__file__).resolve().parent
ORBITS = {
    'inside': ((0, 1), (0, 2, 3, 4), (1, 5, 6, 7), 32844, 11000),
    'outside': ((1, 2), (0, 1, 3, 4), (2, 5, 6, 7), 32788, 10005),
}


def audit_formula(raw, orbit):
    pair, anchor_a, anchor_c, clause_count, _ = ORBITS[orbit]
    vertices = list(combinations(range(11), 4))
    demands = [1 + int(0 in s) - int(set(pair).issubset(s)) for s in vertices]

    def var(i, c):
        return 5 * i + c + 1

    expected = []
    for i, demand in enumerate(demands):
        vs = [var(i, c) for c in range(5)]
        local = [list(t) for t in combinations(vs, 6 - demand)]
        local.extend([-v for v in t] for t in combinations(vs, demand + 1))
        # The audit verifies exact cardinality, including every zero-demand block.
        for mask in range(32):
            valuation = {vs[c]: bool(mask >> c & 1) for c in range(5)}
            satisfied = all(any(valuation[abs(x)] == (x > 0) for x in row)
                            for row in local)
            assert satisfied == (mask.bit_count() == demand)
        expected.extend(local)

    edges = 0
    for i, s in enumerate(vertices):
        for j in range(i):
            if frozenset(s).isdisjoint(vertices[j]):
                expected.extend([[-var(i, c), -var(j, c)] for c in range(5)])
                edges += 1
    a, c = vertices.index(anchor_a), vertices.index(anchor_c)
    assert demands[a] == 2 and demands[c] == 1
    assert frozenset(anchor_a).isdisjoint(anchor_c)
    expected.extend([[var(a, 0)], [var(a, 1)], [var(c, 2)]])

    lines = raw.decode().splitlines()
    assert lines[0] == f'p cnf 1650 {clause_count}'
    actual = []
    for line in lines[1:]:
        row = list(map(int, line.split()))
        assert row.pop() == 0
        actual.append(row)
    assert actual == expected and len(actual) == clause_count and edges == 5775
    assert sum(1 for s in vertices if set(pair).issubset(s)) == 36
    return {
        'pair': pair,
        'anchors': [anchor_a, anchor_c],
        'variables': 1650,
        'clauses': clause_count,
        'disjoint_pairs': edges,
        'demand_histogram': {str(d): demands.count(d) for d in (0, 1, 2)},
        'input_audit': 'independent exact clause-for-clause reconstruction',
        'local_cardinalities': 'all 32 assignments checked for every local clause block',
    }


def main():
    build = HERE / '.build'
    build.mkdir(exist_ok=True)
    source = HERE / 'check_drup.cpp'
    exe = build / 'check_drup_pair_loss'
    if not exe.exists() or exe.stat().st_mtime < source.stat().st_mtime:
        subprocess.run(['g++', '-O3', '-std=c++17', str(source), '-o', str(exe)], check=True)
    results = {}
    for orbit, (_, _, _, _, additions) in ORBITS.items():
        name = 'n11-e1-pair-core-' + orbit
        receipt = json.loads((HERE / 'certificates' / (name + '.json')).read_text())
        raw = {}
        for suffix in ('cnf', 'drup'):
            data = gzip.decompress((HERE / 'certificates' / (name + '.' + suffix + '.gz')).read_bytes())
            assert hashlib.sha256(data).hexdigest() == receipt[suffix + '_sha256']
            (build / (name + '.' + suffix)).write_bytes(data)
            raw[suffix] = data
        result = audit_formula(raw['cnf'], orbit)
        replay = subprocess.run([str(exe), str(build / (name + '.cnf')),
                                 str(build / (name + '.drup'))],
                                text=True, capture_output=True, check=True)
        assert f'{additions} RUP additions' in replay.stdout
        assert 'final empty clause' in replay.stdout
        result['proof_replay'] = replay.stdout.strip()
        results[orbit] = result
        print('PASS:', name, replay.stdout.strip(), flush=True)
    report = {
        'theorem': 'The eleven-point demand 1+[x in S]-[T subset S], for any pair T, has price six',
        'orbits': results,
    }
    (HERE / 'pair-loss-certificates.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()

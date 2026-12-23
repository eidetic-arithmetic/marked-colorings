#!/usr/bin/env python3
"""Independent input audit and RUP replay for all nine pair-plus-hole orbits.

The omitted tenth orbit is exactly the already certified outside pair-loss
instance. Run verify_pair_loss.py to check that dependency separately.
"""
from itertools import combinations
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import subprocess

HERE = Path(__file__).resolve().parent
# Representatives are explicit and independent of the search generator.
ORBITS = {
    'inside-00': ((0, 1), (2, 3, 4, 5), 32838, 8560),
    'inside-01': ((0, 1), (1, 2, 3, 4), 32838, 11579),
    'inside-10': ((0, 1), (0, 2, 3, 4), 32840, 8146),
    'inside-11': ((0, 1), (0, 1, 2, 3), 32838, 9676),
    'outside-00': ((1, 2), (3, 4, 5, 6), 32782, 12341),
    'outside-01': ((1, 2), (1, 3, 4, 5), 32782, 8504),
    'outside-10': ((1, 2), (0, 3, 4, 5), 32784, 12116),
    'outside-11': ((1, 2), (0, 1, 3, 4), 32784, 9148),
    'outside-12': ((1, 2), (0, 1, 2, 3), 32782, 8310),
}


def audit_orbits():
    vertices = list(combinations(range(11), 4))
    counts = {}
    for kind, pair in [('inside', {0, 1}), ('outside', {1, 2})]:
        for hole in vertices:
            marked = int(0 in hole)
            overlap = len((pair - {0}).intersection(hole))
            key = f'{kind}-{marked}{overlap}'
            counts[key] = counts.get(key, 0) + 1
            if key == 'outside-02':
                assert 1 + int(0 in hole) - int(pair.issubset(hole)) == 0
            else:
                assert key in ORBITS
                rep_pair, rep_hole, _, _ = ORBITS[key]
                assert set(rep_pair) == pair
                assert int(0 in rep_hole) == marked
                assert len((pair - {0}).intersection(rep_hole)) == overlap
    assert sum(counts.values()) == 660 and len(counts) == 10
    return counts


def audit_formula(raw, orbit, receipt):
    pair, hole, clause_count, _ = ORBITS[orbit]
    assert receipt['pair'] == list(pair) and receipt['hole'] == list(hole)
    vertices = list(combinations(range(11), 4))
    demands = [max(0, 1 + int(0 in s) - int(set(pair).issubset(s)) - int(s == hole))
               for s in vertices]

    def var(i, c):
        return 5 * i + c + 1

    expected = []
    for i, demand in enumerate(demands):
        vs = [var(i, c) for c in range(5)]
        block = [list(t) for t in combinations(vs, 6 - demand)]
        block.extend([-v for v in t] for t in combinations(vs, demand + 1))
        for mask in range(32):
            assignment = {vs[c]: bool(mask >> c & 1) for c in range(5)}
            satisfied = all(any(assignment[abs(v)] == (v > 0) for v in row)
                            for row in block)
            assert satisfied == (mask.bit_count() == demand)
        expected.extend(block)
    edges = 0
    for i, s in enumerate(vertices):
        for j in range(i):
            if set(s).isdisjoint(vertices[j]):
                expected.extend([[-var(i, c), -var(j, c)] for c in range(5)])
                edges += 1
    anchor_a, anchor_c = [tuple(s) for s in receipt['anchors']]
    a, c = vertices.index(anchor_a), vertices.index(anchor_c)
    assert demands[a] == 2 and demands[c] == 1 and set(anchor_a).isdisjoint(anchor_c)
    expected.extend([[var(a, 0)], [var(a, 1)], [var(c, 2)]])
    lines = raw.decode().splitlines()
    assert lines[0] == f'p cnf 1650 {clause_count}'
    actual = []
    for line in lines[1:]:
        row = list(map(int, line.split()))
        assert row.pop() == 0
        actual.append(row)
    assert actual == expected and len(actual) == clause_count and edges == 5775
    return {
        'pair': pair, 'hole': hole, 'anchors': [anchor_a, anchor_c],
        'variables': 1650, 'clauses': clause_count, 'disjoint_pairs': edges,
        'demand_histogram': {str(d): demands.count(d) for d in (0, 1, 2)},
        'input_audit': 'independent exact clause-for-clause reconstruction',
        'local_cardinalities': 'all 32 assignments checked for every local block',
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--certificates', type=Path, default=HERE / 'certificates')
    args = parser.parse_args()
    orbit_counts = audit_orbits()
    build = HERE / '.build'
    build.mkdir(exist_ok=True)
    source = HERE / 'check_drup.cpp'
    exe = build / 'check_drup_pair_hole'
    if not exe.exists() or exe.stat().st_mtime < source.stat().st_mtime:
        subprocess.run(['g++', '-O3', '-std=c++17', str(source), '-o', str(exe)], check=True)
    # A satisfiable one-variable formula must not accept a false empty clause.
    negative_cnf = build / 'pair-hole-negative-control.cnf'
    negative_proof = build / 'pair-hole-negative-control.drup'
    negative_cnf.write_text('p cnf 1 1\n1 0\n')
    negative_proof.write_text('0\n')
    control = subprocess.run([str(exe), str(negative_cnf), str(negative_proof)], capture_output=True)
    assert control.returncode != 0
    results = {}
    for orbit, (_, _, _, additions) in ORBITS.items():
        name = 'n11-e1-pair-hole-' + orbit
        receipt = json.loads((args.certificates / (name + '.json')).read_text())
        raw = {}
        for suffix in ('cnf', 'drup'):
            data = gzip.decompress((args.certificates / (name + '.' + suffix + '.gz')).read_bytes())
            assert hashlib.sha256(data).hexdigest() == receipt[suffix + '_sha256']
            (build / (name + '.' + suffix)).write_bytes(data)
            raw[suffix] = data
        result = audit_formula(raw['cnf'], orbit, receipt)
        replay = subprocess.run([str(exe), str(build / (name + '.cnf')),
                                 str(build / (name + '.drup'))],
                                text=True, capture_output=True, check=True)
        assert f'{additions} RUP additions' in replay.stdout
        assert 'final empty clause' in replay.stdout
        result['proof_replay'] = replay.stdout.strip()
        results[orbit] = result
        print('PASS:', name, replay.stdout.strip(), flush=True)
    report = {
        'theorem': 'The demand max(0,1+[x in S]-[T subset S]-[S=B]) on eleven points has price six',
        'orbit_cardinalities': orbit_counts,
        'omitted_orbit': 'outside-02: hole has zero demand already; certified by verify_pair_loss.py',
        'negative_proof_control': 'PASS: invalid empty-clause proof rejected',
        'orbits': results,
    }
    (HERE / 'pair-hole-certificates.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()

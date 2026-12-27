"""Complete the three-point calculation. See Three-Point-Components.md."""
import argparse
import tempfile
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

from separated_factor import base
from square_cases import replay
from terminal_accounting import TOP, bits, sub
from two_point_components import price


V = 1023
R = TOP ^ V
RATE = 1166


def components(path):
    with open(path) as stream:
        for line in stream:
            n, *data = map(int, line.split())
            assert len(data) == 3*n
            rows = {}
            for j in range(0, len(data), 3):
                row = tuple(data[j:j+3])
                assert all(row) and sum(map(int.bit_count, row)) == 7
                assert row[0] | row[1] | row[2] == sum(row)
                rows[V ^ sum(row)] = row
            assert len(rows) == n and all(e.bit_count() == 3 for e in rows)
            yield rows


def opposite(rows):
    states = defaultdict(list)
    for e, row in rows.items():
        for T in product(*map(bits, row)):
            states[V ^ e ^ sum(T)].append((e, T))
    return states


def geometry(rows, states):
    members = {R | e for e in rows}
    faces = defaultdict(lambda: defaultdict(set))
    fixed = {}

    def put(z, i):
        assert fixed.get(z, i) == i
        fixed[z] = i

    for z in members:
        put(z, 0)
    for B, entries in states.items():
        for e, T in entries:
            for i, u in enumerate(T, 1):
                put(B | u, i)
    for B, entries in states.items():
        for e, T in entries:
            for y in bits(R | e):
                if fixed.get(B | y, 0):
                    continue
                put(B | y, 0)
                for i, u in enumerate(T, 1):
                    faces[B | y][i].add(u)
    for z, labels in faces.items():
        if sum(map(len, labels.values())) > len(set.union(*labels.values())):
            faces[z] = defaultdict(set)

    qcol = {}
    for e in sub(V, 3)+sub(V, 4):
        available = {1, 2, 3}-{fixed.get(v, 0) for v in sub(V ^ e, 5)}
        if e.bit_count() == 3:
            if not available:
                put(R | e, 0)
        elif not available:
            for r in bits(R):
                put(r | e, 0)
        elif len(available) == 1 and e not in states:
            qcol[e] = min(available)
    return fixed, faces, members, qcol


def matching(qcol):
    # The two copies of a four-set give different sites.
    match = {}

    def augment(q, seen):
        for p in qcol:
            if p in seen or qcol[q] != qcol[p] or p & q:
                continue
            seen.add(p)
            if p not in match or augment(match[p], seen):
                match[p] = q
                return True
        return False

    for q in qcol:
        augment(q, set())
    r, s = bits(R)
    return [(r | q, s | p) for p, q in match.items()]


def groups(states, fixed, qcol):
    out = matching(qcol)
    used = {x for g in out for x in g}
    for B, entries in states.items():
        K = V ^ B
        possible = {1, 2, 3}
        for x in bits(K):
            i = fixed.get(B | x, 0)
            j = fixed.get(K ^ x, -1)
            if j > 0:
                possible.discard(j)
            if not i:
                continue
            for y in bits(K ^ x):
                k = fixed.get(B | y, 0)
                if k and i != k and (K ^ x ^ y) in states:
                    possible.clear()
            if j >= 0:
                for k in range(1, 4):
                    if i != k and j != 6-i-k:
                        possible.discard(k)
        if possible:
            continue
        for e, T in entries:
            for r in bits(R):
                g = tuple(r | e | x for x in T)
                if not used.intersection(g) and not any(z in fixed for z in g):
                    out.append(g)
                    used.update(g)
    return out


def formula(fixed, faces, members, qcol, blocks, left):
    f, order = base(fixed, faces, members)

    def col(z, i):
        return f.var('col', z, i)

    for q, j in qcol.items():
        for r in bits(R):
            f.add(col(r | q, 0), col(r | q, j))
    used = set()
    extras = []
    for block in blocks:
        assert not used.intersection(block) and not set(block).intersection(fixed)
        used.update(block)
        lits = [col(z, 0) for z in block]
        f.add(*lits)
        extras += f.counts(lits, len(lits))[1:]
    f.at_most([col(z, 0) for z in order if z not in used]+extras, left)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('components')
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--start', type=int, default=1)
    parser.add_argument('--stop', type=int, default=10**9)
    parser.add_argument('--list', action='store_true')
    args = parser.parse_args()
    counts = Counter()
    proofs = 0
    with tempfile.TemporaryDirectory() as folder:
        for index, rows in enumerate(components(args.components), 1):
            states = opposite(rows)
            if price(rows, states) <= -RATE*len(rows):
                counts['paid'] += 1
                continue
            fixed, faces, members, qcol = geometry(rows, states)
            blocks = groups(states, fixed, qcol)
            left = 89-list(fixed.values()).count(0)-len(blocks)
            if left < 0:
                counts['mass'] += 1
                continue
            counts['test'] += 1
            if not args.start <= index <= args.stop:
                continue
            print(index, len(members), len(states), left, end='\n' if args.list else ' ',
                  flush=True)
            if args.list:
                continue
            f = formula(fixed, faces, members, qcol, blocks, left)
            proof = replay(f, Path(folder)/'three.cnf', args.solver, args.checker)
            proofs += int(proof.split()[1])
            print(len(f.names), len(f.clauses), proof, flush=True)
    print(dict(counts), 'verified inferences', proofs)


if __name__ == '__main__':
    main()

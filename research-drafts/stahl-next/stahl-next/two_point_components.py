"""Prices and coloring tests on mixed two-point components."""
import argparse
import tempfile
from collections import Counter, defaultdict
from itertools import product
from math import prod
from pathlib import Path

from separated_factor import base
from square_cases import replay
from terminal_accounting import TOP, bits, sub


V = 511
R = TOP ^ V
CHARGE = {5: -3086, 8: 2674, 9: 6514, 12: 12514}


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
            assert len(rows) == n and all(e.bit_count() == 2 for e in rows)
            yield rows


def opposite(rows):
    states = defaultdict(list)
    for e, row in rows.items():
        for T in product(*map(bits, row)):
            B = V ^ e ^ sum(T)
            states[B].append((e, T))
    return states


def price(rows, states):
    """Same-class erasures, true singleton erasures and column savings."""
    charge = sum(CHARGE[prod(map(int.bit_count, row))] for row in rows.values())

    def reverse(e, k):
        return rows[e][k].bit_count() == 4

    for entries in states.values():
        for e, T in entries:
            for k in range(3):
                if reverse(e, k):
                    continue
                for f, U in entries:
                    if (e ^ f).bit_count() != 2:
                        continue
                    i, = [j for j in range(3) if T[j] != U[j]]
                    if i == k:
                        if not reverse(f, k):
                            charge -= 120
                            if (rows[e][i] == T[i] and max(map(int.bit_count, rows[e])) < 5
                                    and all(rows[e][j] == rows[f][j]
                                            for j in range(3) if i != j)):
                                charge -= 120
                    elif reverse(f, 3-k-i):
                        charge -= 120
    return charge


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
                labels = faces[B | y]
                for i, u in enumerate(T, 1):
                    labels[i].add(u)

    # When a point has several prescriptions the opposite site is inactive.
    # It suffices to drop the prescriptions there while retaining the activity test.
    for z, labels in faces.items():
        if sum(map(len, labels.values())) > len(set.union(*labels.values())):
            faces[z] = defaultdict(set)

    qcol = {}
    for e in sub(V, 2)+sub(V, 3):
        available = {1, 2, 3}-{fixed.get(v, 0) for v in sub(V ^ e, 5)}
        if e.bit_count() == 2:
            if not available:
                put(R | e, 0)
        elif not available:
            for x in bits(R):
                put((R ^ x) | e, 0)
        elif len(available) == 1:
            qcol[e] = min(available)
    return fixed, faces, members, qcol


def groups(states, fixed, qcol):
    """Disjoint groups requiring one further miss for every choice in R."""
    used = set()
    out = []
    for K in sorted(sub(V, 5)):
        B = V ^ K
        if B in states:
            continue
        label = fixed.get(K, 0)
        hit = {i: q for q, i in qcol.items() if not q & ~K and q not in used}
        if all(i in hit or label == i for i in (1, 2, 3)):
            g = {hit[i] for i in (1, 2, 3) if i != label}
            out.append(g | {B})
            used.update(g)
    for B in sorted(states, reverse=True):
        K = V ^ B
        ban = {fixed.get(B | x, 0) for x in bits(K) if K ^ x in states}-{0}
        if len(ban) >= 2 or fixed.get(K, 0) in ban:
            for e, T in states[B]:
                g = {e | x for x in T}
                if not used & g:
                    out.append(g)
                    used.update(g)
    return out


def formula(fixed, faces, members, qcol, blocks, left):
    f, order = base(fixed, faces, members)

    def col(z, i):
        return f.var('col', z, i)

    for q, j in qcol.items():
        for y in bits(R):
            z = (R ^ y) | q
            f.add(col(z, 0), col(z, j))
    used = set()
    extras = []
    for g in blocks:
        for y in bits(R):
            block = [z | y if z.bit_count() == 4 else z | (R ^ y) for z in sorted(g)]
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
            if price(rows, states) <= -992*len(rows):
                counts['paid'] += 1
                continue
            fixed, faces, members, qcol = geometry(rows, states)
            blocks = groups(states, fixed, qcol)
            left = 89-list(fixed.values()).count(0)-3*len(blocks)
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
            proof = replay(f, Path(folder)/'two.cnf', args.solver, args.checker)
            proofs += int(proof.split()[1])
            print(len(f.names), len(f.clauses), proof, flush=True)
    print(dict(counts), 'verified inferences', proofs)


if __name__ == '__main__':
    main()

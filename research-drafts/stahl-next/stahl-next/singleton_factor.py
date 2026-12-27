"""A moving singleton alongside a mixed link. See Singleton-Factor.md."""
import argparse
import tempfile
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

from separated_factor import base, local, patterns
from square_cases import replay
from terminal_accounting import TOP, bits, sub


def lower(c, opposite):
    """Minimum number of pair or four-set deletions at a split."""
    pairs = sorted({x | y for x, y in c})
    colors = {x | y: i for (x, y), i in c.items()}
    row = []
    for L in opposite:
        a, b = [sum(1 << j for j, p in enumerate(pairs)
                    if not p & ~L and colors[p] == i) for i in (0, 1)]
        if a and b:
            row.append((a, b))

    def search(remaining, cost, best):
        if not remaining:
            return min(best, cost)
        if cost >= best:
            return best
        a, b = min(remaining, key=lambda r: min(r[0].bit_count(), r[1].bit_count()))
        tail = remaining.copy()
        tail.remove((a, b))
        for group in (a, b):
            smaller = [(u & ~group, v & ~group) for u, v in tail
                       if u & ~group and v & ~group]
            best = search(smaller, cost+group.bit_count(), best)
        return search(tail, cost+1, best)

    return search(row, 0, len(pairs))


def shapes():
    counts = Counter()
    survivors = {}
    for n in range(3, 8):
        for params, _ in patterns(1, n, [(3, 2, 1, 0)]):
            counts[n, 0] += 1
            _, a, key = params
            W, Z, c, L, _ = local(1, n, a, key)
            mass = 2*n+3*len(L)+a*(7-n-a)
            q = lower(c, L)
            if mass+6*q > 89:
                continue
            counts[n, 1] += 1
            charge = 0
            for t in bits(Z):
                u = sum(c[t, v] == 0 for v in bits(W ^ t))
                charge += {5: -3086, 8: -1886, 9: 1978}[u*(6-u)]
            if charge > -1496*n:
                survivors[params] = (mass, q, charge)
    print('shapes', [(n, counts[n, 0], counts[n, 1]) for n in range(3, 8)], flush=True)
    assert survivors == {(3, 3, (1, 1, 0)): (60, 4, -1794),
                         (4, 3, (1, 1, 1, 1, 1, 0)): (59, 4, 184),
                         (5, 2, (1, 1, 0, 1, 1, 1, 0, 0, 0, 0)): (64, 4, -4102),
                         (4, 3, (1, 1, 1, 1, 0, 0)): (53, 2, -4880)}
    return survivors


def formula(params, mass, q):
    W, Z, c, L, _ = local(1, *params)
    T = TOP ^ W
    S = sum(bits(T)[:2])
    fixed = {}
    faces = defaultdict(lambda: defaultdict(set))
    members = set()

    def put(z, k):
        assert fixed.get(z, k) == k
        fixed[z] = k

    for u, t in product(bits(S), bits(Z)):
        D = (T ^ u) | t
        members.add(D)
        put(D, 0)
        groups = [[w for w in bits(W ^ t) if c[t, w] == i] for i in (0, 1)]
        for x, y in product(*groups):
            B = W ^ t ^ x ^ y
            for i, v in enumerate((x, y, u), 1):
                put(B | v, i)
            for v in bits(D):
                if v & S:
                    put(B | v, 3)
                elif v == t and (x | y) & Z:
                    continue
                else:
                    put(B | v, 0)
                    for i, w in enumerate((x, y, u), 1):
                        faces[B | v][i].add(w)

    assert list(fixed.values()).count(0) == mass == len(members)+len(faces)
    f, order = base(fixed, faces, members)

    def col(z, i):
        return f.var('col', z, i)

    blocks = []
    for Y in sub(T, 2):
        if not Y & S or not S & ~Y:
            continue
        row = {Y | (W ^ z) for z in L}
        for x, y in c:
            z = (T ^ Y) | x | y
            row.add(z)
            f.add(col(z, 0), col(z, 1+c[x, y]))
        assert not row.intersection(fixed)
        blocks.append(row)
    used = set.union(*blocks)
    assert len(blocks) == 6 and len(used) == sum(map(len, blocks))
    left = 89-mass-q*len(blocks)
    marks = [col(z, 0) for z in order if z not in used]
    for row in blocks:
        marks += f.counts([col(z, 0) for z in sorted(row)], q+left+1)[q:]
    f.at_most(marks, left)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for params, (mass, q, _) in shapes().items():
            f = formula(params, mass, q)
            print(params, mass, len(f.names), len(f.clauses),
                  replay(f, Path(folder)/'single.cnf', args.solver, args.checker), flush=True)


if __name__ == '__main__':
    main()

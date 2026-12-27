"""The size screen and last two graphs in Pair-Graph-322.md."""
import argparse
from itertools import combinations, product
from math import prod
from pathlib import Path
import tempfile

from aligned_triple import TOP, bits, subsets
from square_cases import Formula, replay
from terminal_accounting import options


def screen():
    s = (3, 2, 2)
    for b in product(range(6), repeat=3):
        r = 5 - sum(b)
        if r < 0 or r == 5 or b[1] < b[2]:
            continue
        survivors = []
        for rows in product(*(options(i, j) for i, j in zip(s, b))):
            f, d, g = zip(*rows)
            counts = {(*b, r): prod(f)}

            def add(profile, n):
                counts[profile] = max(n, counts.get(profile, 0))

            add((2, 1, 1, 1), r*prod(d))
            for i in range(3):
                v = tuple(x - 1 + (i == j) for j, x in enumerate(s))
                add((*v, 0), g[i]*prod(d)//d[i])
            if sum(counts.values()) < 90:
                survivors.append((f, sum(counts.values())))
        if survivors:
            print(b, len(survivors), min(v for f, v in survivors),
                  tuple(sorted({f[0] for f, v in survivors})),
                  tuple(sorted({f[1] for f, v in survivors})),
                  tuple(sorted({f[2] for f, v in survivors})), flush=True)


def tiny_graph(m):
    f = Formula()
    a, b, s, r = 7, 24, 224, 3840
    selected = bits(s)[:m]

    def color(z, k):
        return f.var('color', z, k)

    for z in subsets(TOP, 5):
        f.add(*(color(z, k) for k in range(4)))
        for i, j in combinations(range(4), 2):
            f.add(-color(z, i), -color(z, j))
        for w in subsets(TOP ^ z, 5):
            if w < z:
                for k in range(1, 4):
                    f.add(-color(z, k), -color(w, k))

    forced = {}
    for p in bits(s):
        for v in bits(b):
            forced[a | p | v] = 1
        for u in bits(a):
            forced[(a ^ u) | p | b] = 3
    for p in selected:
        forced[r | p] = 0
    for pair in subsets(s | r, 2):
        if not pair & s:
            continue
        for u, v in product(bits(a), bits(b)):
            forced[(a ^ u) | pair | v] = 2 if (s ^ pair) in selected else 0
    for z, k in forced.items():
        f.add(color(z, k))

    budget = 89 - list(forced.values()).count(0)
    order = [z for z in subsets(TOP, 5) if z not in forced]
    order.sort(key=lambda z: ((z & r).bit_count(), z & r, z))
    f.at_most([color(z, 0) for z in order], budget)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    screen()
    with tempfile.TemporaryDirectory() as folder:
        for m in (2, 3):
            f = tiny_graph(m)
            print(m, len(f.names), len(f.clauses),
                  replay(f, Path(folder)/'graph.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()

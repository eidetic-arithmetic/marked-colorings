"""Replay the five-cube adjacency bounds of Paired-Slabs.md."""
import argparse
from itertools import combinations
from pathlib import Path
import tempfile

from square_cases import cases, formula, replay


def adjacency_problem(m, shape, witnesses):
    f = formula(5, m, shape, witnesses)

    def flag(x, i):
        return f.names['r', min(x, 31 ^ x ^ (1 << i)), i]

    def mark(x, i):
        return f.names['mark', x, i]

    if m == 17:
        for j in range(5):
            free = []
            for x in range(32):
                if x & (1 << j):
                    continue
                u = f.var('free', x, j)
                free.append(u)
                f.add(-u, mark(x, j))
                f.add(-u, -flag(x, j))
            for k in range(16):
                f.add(*free[:k], *free[k+1:])

    live = [f.var('live', j) for j in range(5)]
    for j in range(5):
        f.add(-live[j], *(mark(x, j) for x in range(32) if not x & (1 << j)))
    directions = []
    for i in range(5):
        choices = []
        for j in range(5):
            if i == j:
                continue
            for x in range(32):
                if x & ((1 << i) | (1 << j)):
                    continue
                y = x ^ (1 << j)
                h = f.var('h', x, i, j)
                choices.append(h)
                for z in (mark(x, i), mark(y, i), -flag(x, i), -flag(y, i), live[j]):
                    f.add(-h, z)
        d = f.var('d', i)
        directions.append(d)
        f.add(-d, *choices)
    need = 1 if m == 16 else 3
    for subset in combinations(directions, 6-need):
        f.add(*subset)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for m in (16, 17):
            for shape, witnesses in cases(5, m):
                if m == 17 and len(shape) > 2:
                    continue
                f = adjacency_problem(m, shape, witnesses)
                print(m, shape, witnesses,
                      replay(f, Path(folder)/'adj.cnf', args.solver, args.checker),
                      flush=True)


if __name__ == '__main__':
    main()

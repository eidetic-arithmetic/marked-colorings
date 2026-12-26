"""Two ways a duplicated edge can force a cost in the five-cube."""
import argparse
from itertools import combinations
from pathlib import Path
import tempfile

from square_cases import cases, formula, replay


def problem(m, shape, witnesses):
    f = formula(5, m, shape, witnesses)

    def flag(x, i):
        return f.names['r', min(x, 31 ^ x ^ (1 << i)), i]

    def mark(x, i):
        return f.names['mark', x, i]

    if m == 18:
        f.at_most([v for k, v in f.names.items() if k[0] == 'r'], 2)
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
                h = f.var('adjacent', x, i, j)
                for z in (mark(x, i), mark(y, i), -flag(x, i), -flag(y, i), live[j]):
                    f.add(-h, z)
                # With both pair flags zero the ordered square bit is the curl.
                v = f.var('curl', x, i, j)
                choices.append(v)
                f.add(-v, h)
                f.add(-v, f.names['a', x, i, j])
        for x in range(32):
            if x & (1 << i):
                continue
            arms = [f.names['adjacent', x & ~(1 << j), i, j] for j in range(5) if j != i]
            for left, right in combinations(arms, 2):
                v = f.var('fork', left, right)
                choices.append(v)
                f.add(-v, left)
                f.add(-v, right)
        d = f.var('d', i)
        directions.append(d)
        f.add(-d, *choices)
    for subset in combinations(directions, 2 if m == 17 else 1):
        f.add(*subset)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for m in (17, 18):
            for shape, witnesses in cases(5, m):
                if m == 18 and len(shape) > 2:
                    continue
                f = problem(m, shape, witnesses)
                print(m, shape, witnesses,
                      replay(f, Path(folder)/'slab.cnf', args.solver, args.checker),
                      flush=True)


if __name__ == '__main__':
    main()

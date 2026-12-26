"""Parity and direction restrictions at equality in the five-cube price bound."""
import argparse
from pathlib import Path
import tempfile

from square_cases import formula, patterns, replay


def failure(f):
    bad = []
    for j in range(5):
        pairs = [v for k, v in f.names.items() if k[0] == 'r' and k[-1] == j]
        odd = f.var('odd', j)
        f.parity(0, *pairs, odd)
        bad.append(odd)
        for k in list(f.names):
            if k[0] != 'mark' or k[-1] != j:
                continue
            x = k[1]
            flag = f.names['r', min(x, 31 ^ x ^ (1 << j)), j]
            extra = f.var('extra', x, j)
            f.add(-extra, *pairs)
            f.add(-extra, f.names[k])
            f.add(-extra, -flag)
            bad.append(extra)
    f.add(*bad)


def problems():
    for m in range(16, 25):
        for shape in patterns(5, m):
            if len(shape) > 6 or 5*len(shape) < m-12 or len(shape) > m-12:
                continue
            f = formula(5, m, shape, ())
            others = [v for k, v in f.names.items() if k[0] == 'r' and k[-1] != 0]
            f.at_most([-v for v in others], len(others)-(m-12-len(shape)))
            failure(f)
            yield m, shape, f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for m, shape, f in problems():
            print(m, shape, len(f.names), len(f.clauses),
                  replay(f, Path(tmp)/'equal.cnf', args.solver, args.checker), flush=True)


if __name__ == '__main__':
    main()

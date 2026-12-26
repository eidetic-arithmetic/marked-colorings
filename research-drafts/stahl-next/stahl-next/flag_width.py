"""Minimum positive axis sizes for sixteen marks at equality."""
import argparse
from pathlib import Path
import tempfile

from square_cases import formula, patterns, replay


def problems():
    for shape in patterns(5, 16):
        if len(shape) > 4:
            continue
        f = formula(5, 16, shape, ())
        others = [v for k, v in f.names.items() if k[0] == 'r' and k[-1] != 0]
        f.at_most([-v for v in others], len(others) - (4-len(shape)))
        narrow = []
        for j in range(5):
            marks = [v for k, v in f.names.items() if k[0] == 'mark' and k[-1] == j]
            h = f.var('narrow', j)
            f.add(-h, *marks)
            f.add(-h, -f.counts(marks, 4)[3])
            narrow.append(h)
        f.add(*narrow)
        yield shape, f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for shape, f in problems():
            print(shape, len(f.names), len(f.clauses),
                  replay(f, Path(tmp)/'width.cnf', args.solver, args.checker), flush=True)


if __name__ == '__main__':
    main()

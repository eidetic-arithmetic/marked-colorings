"""Replay the five-cube flag configurations used for zero flags in dimension six."""

import argparse
from pathlib import Path
import tempfile

from square_cases import formula, replay


def case(sizes, flagged_axes, displacement):
    f = formula(5, sum(sizes), (0, displacement), ())
    for axis, size in enumerate(sizes):
        marks = [v for k, v in f.names.items() if k[0] == 'mark' and k[-1] == axis]
        flags = [v for k, v in f.names.items() if k[0] == 'r' and k[-1] == axis]
        f.at_most(marks, size)
        f.at_most([-v for v in marks], len(marks) - size)
        required = 2 if axis < flagged_axes else 0
        f.at_most(flags, required)
        f.at_most([-v for v in flags], len(flags) - required)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for size in range(4):
            displacements = (1, 4, 7, 3, 5) if size < 3 else (1, 4, 7)
            for displacement in displacements:
                f = case((4, 4, 4, size, 6 - size), 3, displacement)
                print(18, size, displacement, replay(f, Path(folder) / 'slice.cnf',
                                                      args.solver, args.checker),
                      flush=True)
        for displacement in (1, 7, 3):
            f = case((4, 4, 4, 4, 4), 4, displacement)
            print(20, displacement, replay(f, Path(folder) / 'slice.cnf',
                                           args.solver, args.checker), flush=True)



if __name__ == '__main__':
    main()

"""Check the final nineteen-mark slabs for the zero-flag six-cube."""

import argparse
from itertools import combinations
from pathlib import Path
import tempfile

from square_cases import formula, replay


PROFILES = ((5, 5, 5, 2, 2), (6, 5, 4, 2, 2), (5, 5, 4, 3, 2))


def case(sizes, displacement):
    f = formula(5, 19, (0, displacement), ())
    for axis, size in enumerate(sizes):
        marks = [v for k, v in f.names.items() if k[0] == 'mark' and k[-1] == axis]
        flags = [(k[1], v) for k, v in f.names.items() if k[0] == 'r' and k[-1] == axis]
        f.at_most(marks, size)
        f.at_most([-v for v in marks], len(marks) - size)
        required = 2 if axis < 3 else 0
        f.at_most([v for x, v in flags], required)
        f.at_most([-v for x, v in flags], len(flags) - required)
        for (x, a), (y, b) in combinations(flags, 2):
            if (x ^ y).bit_count() % 2:
                f.add(-a, -b)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for sizes in PROFILES:
            for displacement in (3, 5, 6):
                f = case(sizes, displacement)
                print(sizes, displacement, replay(f, Path(folder) / 'slice.cnf',
                                                  args.solver, args.checker),
                      flush=True)


if __name__ == '__main__':
    main()

"""Replay the six-flag cases from Flag-Cap.md."""

import argparse
from pathlib import Path
import tempfile

from square_cases import formula, patterns, replay


def problems():
    for shape in patterns(6, 31):
        if len(shape) != 6:
            continue
        boundary = []
        for axis in range(5):
            shifted = [x ^ (1 << axis) for x in shape]
            boundary.append(sum(min(y, 31 ^ y) not in shape for y in shifted))
        lower = [max(2, d + (d in (0, 4))) for d in boundary]
        if 12 + sum(lower) > 31:
            yield shape, tuple(boundary), None
            continue
        f = formula(6, 31, shape, ())
        for axis, minimum in enumerate(lower, 1):
            marks = [v for k, v in f.names.items() if k[0] == 'mark' and k[-1] == axis]
            f.at_most([-v for v in marks], len(marks) - minimum)
        yield shape, tuple(boundary), f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for shape, boundary, f in problems():
            result = ('directional counts' if f is None else
                      replay(f, Path(folder) / 'six-flags.cnf', args.solver, args.checker))
            print(shape, boundary, result, flush=True)


if __name__ == '__main__':
    main()

"""Replay the remaining partial antipodal tests in dimensions four and five."""

import argparse
from itertools import combinations, permutations
from pathlib import Path
import tempfile

from square_cases import Formula, patterns, replay


def case(dimension, budget, defects):
    f = Formula()
    top = (1 << dimension) - 1
    half = 1 << (dimension - 1)
    axes = range(dimension)

    def mark(x, axis):
        return f.var('mark', x & ~(1 << axis), axis)

    def bit(x, axis):
        return f.var('bit', x & ~(1 << axis), axis)

    def flag(x, axis):
        return f.var('one-sided flag', x & ~(1 << axis), axis)

    def odd(x):
        return f.var('odd pair', min(x, top ^ x))

    def vertex_bit(x):
        return [odd(x)] if x >= half else []

    def curl(x, i, j):
        mask = ~((1 << i) | (1 << j))
        return f.var('curl', x & mask, min(i, j), max(i, j))

    marks = []
    for axis in axes:
        for x in range(top + 1):
            if x & (1 << axis):
                continue
            y = x ^ (1 << axis)
            marks.append(mark(x, axis))
            f.parity(0, flag(x, axis), bit(x, axis), bit(top ^ x, axis),
                     *vertex_bit(x), *vertex_bit(y))
            f.add(-flag(x, axis), mark(x, axis))
    f.at_most(marks, budget)

    for x in range(half):
        f.add(-odd(x) if x in defects else odd(x))

    for x in range(1, half):
        f.add(-bit(x, (x & -x).bit_length() - 1))

    for i, j in combinations(axes, 2):
        mask = (1 << i) | (1 << j)
        for x in range(top + 1):
            if x & mask:
                continue
            square = curl(x, i, j)
            f.parity(0, square, bit(x, i), bit(x ^ (1 << j), i),
                     bit(x, j), bit(x ^ (1 << i), j))
            f.add(-square, mark(x, i), mark(x ^ (1 << j), i))
            f.add(-square, mark(x, j), mark(x ^ (1 << i), j))

    seen = set()
    for order in permutations(axes):
        for corner in range(top + 1):
            row = []
            start = corner
            for position, j in enumerate(order):
                row.append(flag(start, j))
                start ^= 1 << j
                at = corner
                for i in reversed(order[:position]):
                    row.append(curl(at, i, j))
                    at ^= 1 << i
            key = odd(corner), tuple(sorted(row))
            if key not in seen:
                seen.add(key)
                f.add(-key[0], *row)
    return f


def problems(dimension):
    half = 1 << (dimension - 1)
    maximum_defects = half // 4 - 1
    for defects in patterns(dimension + 1, 96):
        if len(defects) > maximum_defects:
            break
        yield half - 1 - len(defects), defects


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('dimension', type=int, choices=(4, 5))
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for budget, defects in problems(args.dimension):
            f = case(args.dimension, budget, defects)
            print(args.dimension, budget, defects, len(f.names), len(f.clauses),
                  replay(f, Path(folder) / 'partial.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()

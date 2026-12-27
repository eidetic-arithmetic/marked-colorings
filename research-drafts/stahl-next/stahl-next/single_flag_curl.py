"""Replay the three mixed-square patterns with one six-cube flag."""

import argparse
from itertools import combinations, permutations
from pathlib import Path
import tempfile

from curl_cases import AXES, TOP, parity, projected_price
from square_cases import Formula, replay


def case(minority):
    f = Formula()

    def mark(x, axis):
        return f.var('mark', x & ~(1 << axis), axis)

    def flag(x, axis):
        mask = ~(1 << axis)
        return f.var('flag', min(x & mask, (TOP ^ x) & mask), axis)

    def curl(x, i, j):
        mask = ~((1 << i) | (1 << j))
        y, opposite = x & mask, (TOP ^ x) & mask
        first = min(i, j)
        at = min(y, opposite)
        square = f.var('curl orbit', at, first, max(i, j))
        return -square if first == 0 and at == 0 and y != at else square

    all_marks = []
    for axis in AXES:
        marks = [mark(x, axis) for x in range(TOP + 1) if not x & (1 << axis)]
        all_marks.extend(marks)
        f.at_most([-m for m in marks], len(marks) - 2)
        f.at_most(marks, 9 if axis == 0 else 6)
        for x in range(TOP + 1):
            r = flag(x, axis)
            f.add(r if axis == 0 and min(x & ~1, (TOP ^ x) & ~1) == 0 else -r)
            f.add(-r, mark(x, axis))
    f.at_most(all_marks, 31)
    for axis in range(1, 6):
        square = curl(0, 0, axis)
        f.add(square if axis <= minority else -square)

    for i, j in combinations(AXES, 2):
        mask = (1 << i) | (1 << j)
        for x in range(TOP + 1):
            if x & mask:
                continue
            square = curl(x, i, j)
            f.add(-square, mark(x, i), mark(x ^ (1 << j), i))
            f.add(-square, mark(x, j), mark(x ^ (1 << i), j))
    for i, j, k in combinations(AXES, 3):
        mask = (1 << i) | (1 << j) | (1 << k)
        for x in range(TOP + 1):
            if x & mask:
                continue
            f.parity(0, curl(x, i, j), curl(x ^ (1 << k), i, j),
                     curl(x, i, k), curl(x ^ (1 << j), i, k),
                     curl(x, j, k), curl(x ^ (1 << i), j, k))

    seen = set()
    for index, last in enumerate(permutations(range(1, 6))):
        if last[0] > last[-1]:
            continue
        order = (0,) + last
        for corner in range(TOP + 1):
            row = []
            start = corner
            for position, j in enumerate(order):
                row.append(flag(start, j))
                start ^= 1 << j
                at = corner
                for i in reversed(order[:position]):
                    row.append(curl(at, i, j))
                    at ^= 1 << i
            key = tuple(sorted(row))
            if key not in seen:
                seen.add(key)
                f.add(*row)
                if index == 0:
                    parity(f, row, 1)

    for i in AXES:
        for x in range(TOP + 1):
            if x & (1 << i):
                continue
            useful = [flag(x, i)]
            gaps = []
            for j in AXES:
                if i == j:
                    continue
                gap = f.var('gap', x, i, j)
                f.add(-gap, -mark(x, j))
                f.add(-gap, -mark(x ^ (1 << i), j))
                gaps.append(gap)
                unique = f.var('unique service', x, i, j)
                f.add(-unique, curl(x, i, j))
                f.add(-unique, -mark(x ^ (1 << j), i))
                useful.append(unique)
            f.add(-flag(x, i), *gaps)
            f.add(-mark(x, i), *useful)

    for subset in range(1, TOP, 2):
        f.add(*(curl(x, i, j)
                for i, j in combinations(AXES, 2)
                if ((subset >> i) ^ (subset >> j)) & 1
                for x in range(TOP + 1) if not x & ((1 << i) | (1 << j))))
    for center in AXES:
        f.add(*(curl(x, i, j) for i, j in combinations(AXES, 2)
                if center not in (i, j)
                for x in range(TOP + 1) if not x & ((1 << i) | (1 << j))))

    for axis in AXES:
        projected_price(f, axis, mark, flag, curl, light=True)
    projected_price(f, 0, mark, flag, curl, orientation=1, light=True)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for minority in range(3):
            f = case(minority)
            print(minority, len(f.names), len(f.clauses),
                  replay(f, Path(folder) / 'one-flag.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()

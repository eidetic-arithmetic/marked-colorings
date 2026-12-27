"""Replay the six-cube tests using opposite flags and ordinary square sums."""

import argparse
from itertools import combinations, permutations
from pathlib import Path
import tempfile

from square_cases import Formula, patterns, replay


DIMENSION = 6
TOP = (1 << DIMENSION) - 1
AXES = range(DIMENSION)


def parity(f, variables, target=0):
    if len(variables) <= 6:
        f.parity(target, *variables)
        return
    partial = f.var('row parity', len(f.names))
    f.parity(0, partial, *variables[:4])
    parity(f, [partial, *variables[4:]], target)


def case(shape, priced=False):
    f = Formula()

    def mark(x, axis):
        return f.var('mark', x & ~(1 << axis), axis)

    def flag(x, axis):
        mask = ~(1 << axis)
        return f.var('flag', min(x & mask, (TOP ^ x) & mask), axis)

    def curl(x, i, j):
        mask = ~((1 << i) | (1 << j))
        return f.var('curl', x & mask, min(i, j), max(i, j))

    all_marks = []
    transverse_flags = []
    total_boundary = 0
    for axis in AXES:
        marks = [mark(x, axis) for x in range(TOP + 1) if not x & (1 << axis)]
        flags = sorted({flag(x, axis) for x in range(TOP + 1)})
        all_marks.extend(marks)
        boundary = 0
        if axis == 0:
            for x in range(16):
                f.add(flag(2*x, 0) if x in shape else -flag(2*x, 0))
        else:
            f.at_most(flags, len(shape))
            transverse_flags.extend(flags)
            shift = 1 << (axis - 1)
            translated = [x ^ shift for x in shape]
            boundary = sum(min(y, 31 ^ y) not in shape for y in translated)
        total_boundary += boundary
        minimum = 3 if priced else 2
        f.at_most([-m for m in marks], len(marks) - max(minimum, boundary))
        if axis:
            f.at_most([-m for m in marks] + flags, len(marks) - boundary)
        for x in range(TOP + 1):
            f.add(-flag(x, axis), mark(x, axis))
    f.at_most(all_marks, 31)
    if priced:
        f.at_most(transverse_flags, 31 - 2*len(shape) - total_boundary)

    for i, j in combinations(AXES, 2):
        mask = (1 << i) | (1 << j)
        for x in range(TOP + 1):
            if x & mask:
                continue
            square = curl(x, i, j)
            f.add(-square, mark(x, i), mark(x ^ (1 << j), i))
            f.add(-square, mark(x, j), mark(x ^ (1 << i), j))
            f.parity(0, square, curl(TOP ^ x, i, j),
                     flag(x, i), flag(x ^ (1 << j), i),
                     flag(x, j), flag(x ^ (1 << i), j))

    for i, j, k in combinations(AXES, 3):
        mask = (1 << i) | (1 << j) | (1 << k)
        for x in range(TOP + 1):
            if x & mask:
                continue
            f.parity(0, curl(x, i, j), curl(x ^ (1 << k), i, j),
                     curl(x, i, k), curl(x ^ (1 << j), i, k),
                     curl(x, j, k), curl(x ^ (1 << i), j, k))

    if not shape:
        f.add(curl(0, 0, 1))

    seen = set()
    for index, last in enumerate(permutations(range(1, DIMENSION))):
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
    if priced:
        for axis in AXES:
            projected_price(f, axis, mark, flag, curl)
    return f


def projected_price(f, axis, mark, flag, curl, orientation=0, light=False):
    prefix = ('projection', axis) if orientation == 0 else ('projection', axis, 1)
    side = (axis + 1) % DIMENSION
    vertical = 1 << axis

    def at_least(literals, bound, guard=None):
        first = len(f.clauses)
        f.at_most([-v for v in literals], len(literals) - bound)
        if guard is not None:
            f.clauses[first:] = [(-guard, *clause) for clause in f.clauses[first:]]

    projected_marks = [[], []]
    prices = [[], []]
    projected_flags = [[], []]
    equality_failures = [[], []]
    for j in AXES:
        if j == axis:
            continue
        mask = ~(vertical | (1 << j))
        flags = [[], []]
        extras = [[], []]
        for edge in range(TOP + 1):
            if edge & ~mask:
                continue
            opposite = (TOP ^ edge) & mask
            if edge > opposite:
                continue
            # In the repair table B' is c on the opposite square plus D_j b.
            terms = [curl(opposite, axis, j)]
            for endpoint in (opposite, opposite ^ (1 << j)):
                if (endpoint >> side) & 1 == orientation:
                    terms.append(flag(endpoint, axis))
            for slab in (0, 1):
                lift = slab << axis
                r = f.var(*prefix, 'flag', edge, j, slab)
                f.parity(0, r, flag(edge | lift, j), *terms)
                flags[slab].append(r)
                prices[slab].append(r)
                for horizontal in (edge, opposite):
                    original = mark(horizontal | lift, j)
                    marked = f.var(*prefix, 'mark', horizontal, j, slab)
                    extra = f.var(*prefix, 'mark outside a flag', horizontal, j, slab)
                    f.add(-original, marked)
                    f.add(-r, marked)
                    f.add(-marked, original, r)
                    f.add(-extra, original)
                    f.add(-extra, -r)
                    f.add(extra, -original, r)
                    projected_marks[slab].append(marked)
                    extras[slab].append(extra)
                    prices[slab].append(extra)
        for slab in (0, 1):
            projected_flags[slab].append(flags[slab])
            odd = f.var(*prefix, 'odd', j, slab)
            f.parity(0, odd, *flags[slab])
            equality_failures[slab].append(odd)
            for extra in extras[slab]:
                mixed = f.var(*prefix, 'mixed', extra)
                for r in flags[slab]:
                    f.add(-extra, -r, mixed)
                equality_failures[slab].append(mixed)

    for slab in (0, 1):
        at_least(projected_marks[slab], 16)
        heavy = f.var(*prefix, 'heavy slab', slab)
        if light:
            f.add(-heavy)
        else:
            witnesses = []
            for direction, flags in enumerate(projected_flags[slab]):
                witness = f.var(*prefix, 'heavy direction', slab, direction)
                witnesses.append(witness)
                at_least(flags, 7, guard=witness)
            f.add(-heavy, *witnesses)
        at_least(prices[slab], 12, guard=-heavy)
        expensive = f.var(*prefix, 'price at least thirteen', slab)
        at_least(prices[slab], 13, guard=expensive)
        for fail in equality_failures[slab]:
            f.add(heavy, expensive, -fail)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('rank', type=int, choices=range(6))
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--priced', action='store_true')
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    shapes = ([()] if args.rank == 0 else
              [shape for shape in patterns(6, 31) if len(shape) == args.rank])
    with tempfile.TemporaryDirectory() as folder:
        for shape in shapes[args.start:args.stop]:
            f = case(shape, priced=args.priced)
            print(shape, len(f.names), len(f.clauses),
                  replay(f, Path(folder) / 'curl.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()

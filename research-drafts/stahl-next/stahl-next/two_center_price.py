"""Rule out 27 marks with a nonopposite two-mark direction on the six-cube."""

import argparse
from pathlib import Path
import tempfile

from square_cases import formula, replay


def case(distance):
    centers = {0, (1 << (distance + 1)) - 2}
    f = formula(6, 27, (), (), vertical_marks=centers)
    projected_marks = [[], []]
    prices = [[], []]
    bad_equality = [[], []]

    def pair(x, j):
        mask = ~(1 << j)
        return f.names['r', min(x & mask, (63 ^ x) & mask), j]

    def bit(x, j):
        return f.names['f', x & ~(1 << j), j]

    for j in range(1, 6):
        original_marks = [v for k, v in f.names.items() if k[0] == 'mark' and k[-1] == j]
        original_flags = [v for k, v in f.names.items() if k[0] == 'r' and k[-1] == j]
        f.at_most([-v for v in original_marks], len(original_marks) - 2)
        f.at_most(original_flags, 5)
        projected_flags = [[], []]
        unflagged = [[], []]
        for e in range(0, 64, 2):
            if e & (1 << j):
                continue
            opposite = (62 ^ e) & ~(1 << j)
            if e > opposite:
                continue
            x, y = pair(e, j), pair(e | 1, j)
            left = bool(centers & {e, e ^ (1 << j)})
            right = bool(centers & {opposite, opposite ^ (1 << j)})
            if not (left or right):
                f.add(-x)
                f.add(-y)
            elif not (left and right):
                f.add(-x, -y)

            # B' in the repair table is the sum of the two f bits at e.
            for slab, original_flag in enumerate((x, y)):
                r = f.var('projected flag', e, j, slab)
                f.parity(0, r, original_flag, bit(e, j), bit(e | 1, j))
                projected_flags[slab].append(r)
                prices[slab].append(r)
                for edge in (e, opposite):
                    original = f.names['mark', edge | slab, j]
                    marked = f.var('projected mark', edge, j, slab)
                    extra = f.var('projected unflagged mark', edge, j, slab)
                    f.add(-original, marked)
                    f.add(-r, marked)
                    f.add(-marked, original, r)
                    f.add(-extra, original)
                    f.add(-extra, -r)
                    f.add(extra, -original, r)
                    projected_marks[slab].append(marked)
                    unflagged[slab].append(extra)
                    prices[slab].append(extra)

        for slab in (0, 1):
            odd = f.var('odd', j, slab)
            f.parity(0, odd, *projected_flags[slab])
            bad_equality[slab].append(odd)
            for extra in unflagged[slab]:
                mixed = f.var('mixed', extra)
                for flag in projected_flags[slab]:
                    f.add(-extra, -flag, mixed)
                bad_equality[slab].append(mixed)

    for slab in (0, 1):
        marks, price = projected_marks[slab], prices[slab]
        f.at_most([-v for v in marks], len(marks) - 16)
        f.at_most([-v for v in price], len(price) - 12)
        expensive = f.var('price at least thirteen', slab)
        start = len(f.clauses)
        f.at_most([-v for v in price], len(price) - 13)
        f.clauses[start:] = [(-expensive, *clause) for clause in f.clauses[start:]]
        for fail in bad_equality[slab]:
            f.add(expensive, -fail)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--distance', type=int, choices=(1, 2, 3, 4))
    args = parser.parse_args()
    distances = (args.distance,) if args.distance else range(1, 5)
    with tempfile.TemporaryDirectory() as folder:
        for distance in distances:
            f = case(distance)
            print(distance, len(f.names), len(f.clauses),
                  replay(f, Path(folder) / 'two-centers.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()

"""Check the five-cube mark and price bounds in the presence of a full star."""

import argparse
from itertools import combinations, permutations
from pathlib import Path
import tempfile

from curl_cases import parity
from square_cases import Formula, replay


AXES = range(5)
TOP = 31


def case(budget, price, even=True, unflagged_star=False, second_tip=0):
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
    all_flags = []
    previous = None
    for i in AXES:
        marks = [mark(x, i) for x in range(TOP + 1) if not x & (1 << i)]
        flags = sorted({flag(x, i) for x in range(TOP + 1)})
        all_marks.extend(marks)
        all_flags.extend(flags)
        f.add(mark(0, i))
        if second_tip:
            f.add(mark(second_tip, i))
        f.at_most(flags, 6)
        if unflagged_star:
            f.add(-flag(0, i))
        if previous is not None and (second_tip >> i & 1) == (second_tip >> (i - 1) & 1):
            f.at_most(flags + [-v for v in previous], len(flags))
        previous = flags
        for x in range(TOP + 1):
            if x & (1 << i):
                continue
            f.add(-flag(x, i), mark(x, i))
            if price == 12:
                for other in flags:
                    f.add(-mark(x, i), -other, flag(x, i))
        if price is not None and even:
            f.parity(0, *flags)

    f.at_most(all_marks, budget)
    if price is not None:
        if unflagged_star:
            f.at_most(all_marks + [-v for v in all_flags], len(all_flags) + price)
        else:
            f.at_most([-v for v in all_marks], len(all_marks) - budget)
            f.at_most([-v for v in all_flags], len(all_flags) - (budget - price))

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

    seen = set()
    natural = tuple(AXES)
    for order in permutations(AXES):
        if order[0] > order[-1]:
            continue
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
                if order == natural:
                    parity(f, row, 1)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    problems = [(17, None, False, False)]
    problems += [(m, 12, True, False) for m in range(16, 25, 2)]
    problems += [(m, 13, True, False) for m in range(17, 26, 2)]
    problems += [(m, 13, False, False) for m in (18, 19)]
    problems.append((26, 13, False, True))
    with tempfile.TemporaryDirectory() as folder:
        for budget, price, even, unflagged_star in problems:
            f = case(budget, price, even, unflagged_star)
            print(budget, price, even, unflagged_star, len(f.names), len(f.clauses),
                  replay(f, Path(folder) / 'star-slab.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()

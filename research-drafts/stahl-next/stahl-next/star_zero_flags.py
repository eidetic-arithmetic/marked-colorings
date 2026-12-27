"""Check the zero-flag cases in Star-Zero-Flags.md."""
import argparse
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import tempfile

from curl_cases import parity
from square_cases import Formula, replay


def case(sizes):
    budget = sum(sizes)
    f = Formula()
    axes = range(6)

    def mark(i, x):
        return f.var('mark', i, x & ~(1 << i))

    def curl(i, j, x):
        mask = ~((1 << i) | (1 << j))
        return f.var('curl', min(i, j), max(i, j), min(x & mask, (63 ^ x) & mask))

    def at_least(variables, k):
        f.at_most([-v for v in variables], len(variables) - k)

    for i, size in enumerate(sizes):
        marks = sorted({mark(i, x) for x in range(64)})
        f.at_most(marks, size)
        at_least(marks, size)
        f.add(mark(i, 0))
    f.add(*(mark(i, 63) for i in axes))

    for i, j in combinations(axes, 2):
        mask = (1 << i) | (1 << j)
        for x in range(64):
            if x & mask:
                continue
            for h, v in [(i, j), (j, i)]:
                a, b = mark(h, x), mark(h, x ^ (1 << v))
                f.add(-curl(i, j, x), a, b)
                if sizes[v] == budget - 26:
                    f.add(-curl(i, j, x), -a, -b)
    for i, j, k in combinations(axes, 3):
        mask = (1 << i) | (1 << j) | (1 << k)
        for x in range(64):
            if x & mask or x > ((63 ^ x) & ~mask):
                continue
            f.parity(0, curl(i, j, x), curl(i, j, x ^ (1 << k)),
                     curl(i, k, x), curl(i, k, x ^ (1 << j)),
                     curl(j, k, x), curl(j, k, x ^ (1 << i)))

    seen = set()
    for tail in permutations(range(1, 6)):
        if tail[0] > tail[-1]:
            continue
        order = (0,) + tail
        for x in range(32):
            row = []
            for t, j in enumerate(order):
                y = x
                for i in reversed(order[:t]):
                    row.append(curl(i, j, y))
                    y ^= 1 << i
            key = tuple(sorted(row))
            if key not in seen:
                seen.add(key)
                f.add(*row)
                if order == tuple(axes):
                    parity(f, row, 1)

    for i in axes:
        for x in range(64):
            if x & (1 << i):
                continue
            if budget > 32 and x in (0, 63 ^ (1 << i)):
                continue
            # If this mark could be removed, there would be a smaller case.
            witnesses = []
            for j in axes:
                if j == i:
                    continue
                w = f.var('essential', i, x, j)
                f.add(-w, curl(i, j, x))
                f.add(-w, -mark(i, x ^ (1 << j)))
                witnesses.append(w)
            f.add(-mark(i, x), *witnesses)
            f.add(-mark(i, x), mark(i, 63 ^ x),
                  *(mark(i, 63 ^ x ^ (1 << j)) for j in axes if j != i))

    for v in axes:
        flags = []
        odd = []
        for i in axes:
            if i == v:
                continue
            group = sorted({curl(v, i, x) for x in range(64)})
            flags.extend(group)
            f.at_most(group, min(sizes[i], sizes[v]) // 2)
            bit = f.var('odd', v, i)
            parity(f, group + [bit], 0)
            odd.append(bit)
        at_least(flags, (34 - budget + sizes[v] + 1) // 2)
        if sizes[v] == budget - 26:
            zeros = f.counts([-x for x in flags], len(flags) - 4)
            for bit in odd:
                f.add(-bit, -zeros[-1])

    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for budget in [32, 33]:
            for profile in combinations_with_replacement(range(2, budget - 25), 6):
                if sum(profile) != budget:
                    continue
                sizes = profile[::-1]
                f = case(sizes)
                print(sizes, replay(f, Path(folder)/'star.cnf', args.solver, args.checker),
                      flush=True)


if __name__ == '__main__':
    main()

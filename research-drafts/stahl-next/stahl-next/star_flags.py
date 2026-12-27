"""Replay positive-flag exclusions in Star-Flags.md."""
import argparse
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import tempfile

from curl_cases import parity
from square_cases import Formula, replay


def case(ts, budget, extend=None, normalize=True):
    top = 63
    axes = list(range(6))
    f = Formula()

    def mark(x, i):
        return f.var('mark', i, x & ~(1 << i))

    def flag(x, i):
        mask = ~(1 << i)
        return f.var('flag', i, min(x & mask, (63 ^ x) & mask))

    def curl(x, i, j):
        mask = ~(1 << i | 1 << j)
        y = x & mask if ts[i] or ts[j] else min(x & mask, (63 ^ x) & mask)
        return f.var('curl', min(i, j), max(i, j), y)

    def at_least(variables, k):
        f.at_most([-v for v in variables], len(variables) - k)

    all_marks = []
    by_axis = []
    saturated = []
    # The star is at zero. Record whether u_i reaches the upper bound.
    for i, t in enumerate(ts):
        marks = sorted({mark(x, i) for x in range(64)})
        flags = sorted({flag(x, i) for x in range(64)})
        all_marks.extend(marks)
        f.at_most(flags, t)
        at_least(flags, t)
        f.add(-flag(0, i))
        f.add(mark(0, i))
        for x in range(64):
            if x & 1 << i:
                continue
            f.add(-flag(x, i), mark(x, i))
        odd = any(z % 2 for j, z in enumerate(ts) if i != j)
        f.at_most(marks, budget - 26 + int(odd) + 2 * t)
        at_least(marks, max(2, 2 * t + 1))
        by_axis.append(marks)
        reached = f.counts(marks, budget - 25 + 2 * t)[-1]
        saturated.append(reached)
        # A saturated single flag needs one mark in each boundary group.
        if t == 1:
            for x in range(64):
                if x & 1 << i or x > (63 ^ x) & ~(1 << i):
                    continue
                for j in axes:
                    if i == j:
                        continue
                    group = {mark(z, j) for z in (x, x ^ 1 << i, 63 ^ x, 63 ^ x ^ 1 << i)}
                    f.add(-flag(x, i), -reached, *group)
                    for a, b in combinations(group, 2):
                        f.add(-flag(x, i), -reached, -a, -b)
    f.add(*(mark(63, i) for i in axes))
    f.at_most(all_marks, budget)

    # Optional further stars can exempt some marks from essentiality.
    exemptions = extend(f, mark, flag, saturated) if extend is not None else {}

    # Normalize one folded flag on the first axis by weight and then by
    # permutations preserving the other flag counts. Sort residual ties.
    candidates = []
    ordered = {}
    for x in (range(2, 64, 2) if normalize and ts[0] else ()):
        if x.bit_count() > 2:
            continue
        if any(ts[i] == ts[i-1] and not (x >> (i-1) & 1) and (x >> i & 1)
               for i in range(2, 6)):
            continue
        z = f.var('first_flag', x)
        candidates.append(z)
        f.add(-z, flag(x, 0))
        for i in range(2, 6):
            if ts[i] != ts[i-1] or (x >> i & 1) != (x >> (i-1) & 1):
                continue
            if i not in ordered:
                ordered[i] = f.counts(by_axis[i] + [-v for v in by_axis[i - 1]], 33)[-1]
            f.add(-z, -ordered[i])
    if normalize and ts[0]:
        f.add(*candidates)

    # A saturated projection with no vertical flag has a price-twelve
    # slab away from the origin. It has even flag counts and no losses.
    for v in axes:
        if ts[v]:
            continue
        tight = saturated[v]
        for i in axes:
            if v == i:
                continue
            group = []
            mask = 1 << i | 1 << v
            for x in range(64):
                if x & mask or x > (63 ^ x) & ~mask:
                    continue
                p = f.var('p', v, i, x)
                f.parity(0, p, flag(x ^ 1 << v, i), curl(63 ^ x, v, i))
                group.append(p)
            odd = f.var('odd', v, i)
            parity(f, group + [odd], 0)
            f.add(-tight, -odd)
            for x in range(64):
                if x & mask:
                    continue
                f.add(-tight, -curl(x, i, v), flag(x, i), flag(x ^ 1 << v, i),
                      -mark(x, i), -mark(x ^ 1 << v, i))

    # Local curl equations and odd rows.
    for i, j in combinations(axes, 2):
        mask = 1 << i | 1 << j
        for x in range(64):
            if x & mask:
                continue
            sq = curl(x, i, j)
            for h, v in [(i, j), (j, i)]:
                f.add(-sq, mark(x, h), mark(x ^ 1 << v, h))
            if x < (63 ^ x) & ~mask and (ts[i] or ts[j]):
                f.parity(0, sq, curl(top ^ x, i, j), flag(x, i), flag(x ^ 1 << j, i),
                         flag(x, j), flag(x ^ 1 << i, j))
    for i, j, k in combinations(axes, 3):
        mask = 1 << i | 1 << j | 1 << k
        for x in range(64):
            if x & mask:
                continue
            f.parity(0, curl(x, i, j), curl(x ^ 1 << k, i, j),
                     curl(x, i, k), curl(x ^ 1 << j, i, k),
                     curl(x, j, k), curl(x ^ 1 << i, j, k))
    seen = set()
    for index, tail in enumerate(permutations(range(1, 6))):
        if tail[0] > tail[-1]:
            continue
        order = (0,) + tail
        for x in range(64):
            row = []
            start = x
            for t, j in enumerate(order):
                if ts[j]:
                    row.append(flag(start, j))
                start ^= 1 << j
                y = x
                for i in reversed(order[:t]):
                    row.append(curl(y, i, j))
                    y ^= 1 << i
            key = tuple(sorted(row))
            if key in seen:
                continue
            seen.add(key)
            f.add(*row)
            if index == 0:
                parity(f, row, 1)

    # Removing a nonexempt unflagged mark or switching off a flag is impossible.
    for i in axes:
        for x in range(64):
            if x & 1 << i:
                continue
            useful = [flag(x, i), *exemptions.get((x, i), [])]
            gaps = []
            for j in axes:
                if i == j:
                    continue
                gap = f.var('gap', x, i, j)
                f.add(-gap, -mark(x, j))
                f.add(-gap, -mark(x ^ 1 << i, j))
                gaps.append(gap)
                w = f.var('essential', x, i, j)
                f.add(-w, curl(x, i, j))
                f.add(-w, -mark(x ^ 1 << j, i))
                useful.append(w)
            f.add(-flag(x, i), *gaps)
            f.add(-mark(x, i), *useful)
    return f


def cases():
    for budget, total in [(28, 5), (29, 4), (30, 3), (31, 2), (32, 1), (28, 6)]:
        for profile in combinations_with_replacement(range(min(4, total)+1), 6):
            if sum(profile) != total:
                continue
            upper = sum(budget - 26 + any(u % 2 for j, u in enumerate(profile) if i != j)
                        for i in range(6))
            if upper >= budget - 2*total:
                yield budget, profile[::-1]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    todo = list(cases())
    with tempfile.TemporaryDirectory() as folder:
        for k in range(len(todo))[args.start:args.stop]:
            budget, ts = todo[k]
            f = case(ts, budget)
            print(k, budget, ts, replay(f, Path(folder)/'star.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()

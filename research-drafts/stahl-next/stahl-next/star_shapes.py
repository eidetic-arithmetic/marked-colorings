"""Replay fixed full-star configurations for the refined cube price."""

import argparse
from itertools import combinations, permutations
from pathlib import Path
import tempfile

from curl_cases import parity
from square_cases import Formula, replay


AXES = range(6)
TOP = 63


def shapes(size, constant):
    """Represent diameter-four tip sets up to coordinate permutations and translations."""
    points = [x for x in range(1, TOP + 1) if x.bit_count() <= 4]
    maps = [[sum((x >> i & 1) << order[i] for i in AXES) for x in range(TOP + 1)]
            for order in permutations(AXES)]
    remaining = set()
    for tail in combinations(points, size - 1):
        if any((x ^ y).bit_count() > 4 for x, y in combinations(tail, 2)):
            continue
        has_constant = any(all(not (x >> i & 1) for x in tail) for i in AXES)
        if has_constant == constant:
            remaining.add((0, *tail))
    while remaining:
        stars = min(remaining)
        yield stars
        for root in stars:
            for image in maps:
                remaining.discard(tuple(sorted(image[root ^ x] for x in stars)))


def interchangeable_axes(stars):
    classes = []
    tips = set(stars)
    for i in AXES:
        for group in classes:
            j = group[0]
            mask = (1 << i) | (1 << j)
            swapped = {x ^ mask if (x >> i & 1) != (x >> j & 1) else x for x in tips}
            if swapped == tips:
                group.append(i)
                break
        else:
            classes.append([i])
    return classes


def case(stars, exact_flags=None):
    size = len(stars)
    interior = [{x, y} for x, y in combinations(stars, 2) if (x ^ y).bit_count() == 1]
    edge_count = len(interior)
    star_marks = 6 * size - edge_count
    matching = max((k for k in range(1, size // 2 + 1)
                    if any(len(set.union(*edges)) == 2 * k
                           for edges in combinations(interior, k))), default=0)
    limit = 640 + 20 * size + 5 * edge_count - 1
    max_flags = (limit - 20 * (star_marks + size - matching)) // 56
    f = Formula()

    def mark(x, i):
        return f.var('mark', i, x & ~(1 << i))

    def flag(x, i):
        mask = ~(1 << i)
        return f.var('flag', i, min(x & mask, (TOP ^ x) & mask))

    def curl(x, i, j):
        mask = ~(1 << i | 1 << j)
        return f.var('curl', min(i, j), max(i, j), x & mask)

    opposite_stars = {TOP ^ x for x in stars}
    outside = []
    all_flags = []
    by_axis = []
    constant_axes = [i for i in AXES if len({x >> i & 1 for x in stars}) == 1]
    for x in stars:
        f.add(*(mark(TOP ^ x, i) for i in AXES))
    for i in AXES:
        outside_axis = []
        for x in range(TOP + 1):
            if x & (1 << i):
                continue
            y = x ^ (1 << i)
            marked, flagged = mark(x, i), flag(x, i)
            f.add(-flagged, marked)
            if x in stars or y in stars:
                f.add(marked)
                f.add(-flagged)
            else:
                unflagged = f.var('u', i, x)
                f.add(-unflagged, marked)
                f.add(-unflagged, -flagged)
                f.add(-marked, flagged, unflagged)
                outside_axis.append(unflagged)
                outside.append(unflagged)

            removable = (x not in stars and y not in stars
                         and x not in opposite_stars and y not in opposite_stars)
            useful = [flagged]
            gaps = []
            for j in AXES:
                if i == j:
                    continue
                gap = f.var('gap', x, i, j)
                f.add(-gap, -mark(x, j))
                f.add(-gap, -mark(y, j))
                gaps.append(gap)
                if removable:
                    witness = f.var('essential', x, i, j)
                    f.add(-witness, curl(x, i, j))
                    f.add(-witness, -mark(x ^ (1 << j), i))
                    useful.append(witness)
            f.add(-flagged, *gaps)
            if removable:
                f.add(-marked, *useful)
        axis_flags = sorted({flag(x, i) for x in range(TOP + 1)})
        if max_flags == 5:
            f.at_most(axis_flags, 4)
        all_flags.extend(axis_flags)
        by_axis.append(outside_axis)

    def ordered(first, second):
        f.at_most(second + [-u for u in first], len(first))

    if stars == (0, 1, 2, 3) and exact_flags:
        f.add(flag(4, 0), flag(12, 0), flag(8, 2))
    elif constant_axes and exact_flags:
        classes = interchangeable_axes(stars)
        representatives = set()
        for group in classes:
            i = group[0]
            others = [[j for j in subgroup if j != i] for subgroup in classes]
            for x in range(TOP + 1):
                if x & (1 << i):
                    continue
                if any((x >> a & 1) < (x >> b & 1)
                       for axes in others for a, b in zip(axes, axes[1:])):
                    continue
                representatives.add(flag(x, i))
        f.add(*sorted(representatives))
    else:
        # Permutations of the constant axes preserve the tip set.
        classes = [constant_axes]
        if constant_axes and exact_flags == 0 and stars != (0, 1, 2, 3):
            classes = interchangeable_axes(stars)
        for group in classes:
            for previous, i in zip(group, group[1:]):
                ordered(by_axis[previous], by_axis[i])
    if stars == (0, 15, 51) and exact_flags:
        f.add(*(flag(point, 0) for point in (16, 20, 52, 60)))
    elif stars == (0, 15, 51):
        for i in (0, 2, 4):
            ordered(by_axis[i], by_axis[i + 1])
        for i in (0, 2):
            ordered(by_axis[i] + by_axis[i + 1], by_axis[i + 2] + by_axis[i + 3])

    flag_counts = f.counts(all_flags, max_flags + 1)
    f.add(-flag_counts[-1])
    f.at_most(outside, limit // 20 - star_marks)
    for total in range(max_flags + 1):
        budget = (limit - 16 * total) // 20
        guard = [-flag_counts[total - 1]] if total else []
        if total:
            first = len(f.clauses)
            f.at_most(outside, budget - star_marks - 2 * total)
            f.clauses[first:] = [(*guard, *row) for row in f.clauses[first:]]
        for i in AXES:
            vertical_star_marks = size - sum((x ^ (1 << i)) in stars
                                             for x in stars if not x & (1 << i))
            full_star_slabs = len({x >> i & 1 for x in stars})
            price = 24 + full_star_slabs
            if constant_axes:
                price = 0
                for slab in (0, 1):
                    tips = [x for x in stars if x >> i & 1 == slab]
                    discounts = sum((x ^ y).bit_count() in (1, 4)
                                    for x, y in combinations(tips, 2))
                    price += max(12 + bool(tips), 5 * len(tips) - discounts)
                if vertical_star_marks < size:
                    price = max(price, 28)
            first = len(f.clauses)
            extra_cap = budget - price - vertical_star_marks
            if extra_cap < 0:
                f.add(*guard)
            else:
                f.at_most(by_axis[i], extra_cap)
                f.clauses[first:] = [(*guard, *row) for row in f.clauses[first:]]

    for i, j in combinations(AXES, 2):
        mask = (1 << i) | (1 << j)
        for x in range(TOP + 1):
            if x & mask:
                continue
            square = curl(x, i, j)
            f.add(-square, mark(x, i), mark(x ^ (1 << j), i))
            f.add(-square, mark(x, j), mark(x ^ (1 << i), j))
            if x < (TOP ^ x) & ~mask:
                f.parity(0, square, curl(TOP ^ x, i, j), flag(x, i),
                         flag(x ^ (1 << j), i), flag(x, j), flag(x ^ (1 << i), j))
    for i, j, k in combinations(AXES, 3):
        mask = (1 << i) | (1 << j) | (1 << k)
        for x in range(TOP + 1):
            if not x & mask:
                f.parity(0, curl(x, i, j), curl(x ^ (1 << k), i, j),
                         curl(x, i, k), curl(x ^ (1 << j), i, k),
                         curl(x, j, k), curl(x ^ (1 << i), j, k))

    seen = set()
    for index, tail in enumerate(permutations(range(1, 6))):
        if tail[0] > tail[-1]:
            continue
        order = (0, *tail)
        for x in range(TOP + 1):
            row = []
            point = x
            for t, j in enumerate(order):
                row.append(flag(point, j))
                point ^= 1 << j
                corner = x
                for i in reversed(order[:t]):
                    row.append(curl(corner, i, j))
                    corner ^= 1 << i
            key = tuple(sorted(row))
            if key in seen:
                continue
            seen.add(key)
            f.add(*row)
            if index == 0:
                parity(f, row, 1)
    if exact_flags is not None:
        f.at_most(all_flags, exact_flags)
        f.at_most([-flag for flag in all_flags], len(all_flags) - exact_flags)
        if size == 3:
            if exact_flags <= 2:
                minimum = 34 - (4 * exact_flags) // 5
                f.at_most([-u for u in outside], len(outside) + star_marks + 2 * exact_flags - minimum)
            if exact_flags == 4:
                for i in AXES:
                    f.at_most(sorted({flag(x, i) for x in range(TOP + 1)}), 2)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('size', type=int, choices=(3, 4, 5))
    parser.add_argument('--constant', action='store_true')
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    parser.add_argument('--flags', type=int, choices=range(7))
    args = parser.parse_args()
    if args.size == 3 and args.constant:
        parser.error('the three-tip replay only treats sets without a constant coordinate')
    problems = list(shapes(args.size, args.constant))
    with tempfile.TemporaryDirectory() as folder:
        for index in range(len(problems))[args.start:args.stop]:
            stars = problems[index]
            f = case(stars, args.flags)
            if () in f.clauses:
                result = 'contradiction from the directional count'
            else:
                result = replay(f, Path(folder) / 'star-shape.cnf', args.solver, args.checker)
            print(index, stars, result, flush=True)


if __name__ == '__main__':
    main()

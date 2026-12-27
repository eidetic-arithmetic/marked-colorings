"""Finite tests for two and three marked stars of diameter at most four."""
import argparse
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import tempfile

from star_flags import case
from square_cases import replay


def normalized_stars(count, ts, adjacent, budget):
    """Sort axes by flags, then the coordinates of the other stars."""
    for points in permutations([v for v in range(1,64) if v.bit_count() <= 4], count-1):
        if sum(v.bit_count() == 1 for v in points) < adjacent:
            continue
        if any((x ^ y).bit_count() > 4 for x, y in combinations(points, 2)):
            continue
        if tuple(v.bit_count() for v in points) != tuple(sorted(v.bit_count() for v in points)):
            continue
        if count == 3 and points[1].bit_count() > (points[0] ^ points[1]).bit_count():
            continue
        keys = [(t,) + tuple(x >> i & 1 for x in points) for i,t in enumerate(ts)]
        if keys != sorted(keys, reverse=True):
            continue
        all_stars = (0, *points)
        edges = sum((x ^ y).bit_count() == 1 for x,y in combinations(all_stars, 2))
        if 7*count-edges-int(edges > 0) > budget - 2*sum(ts):
            continue
        upper = []
        for i,t in enumerate(ts):
            star_edges = len({x & ~(1 << i) for x in all_stars})
            odd = any(u % 2 for j,u in enumerate(ts) if i != j)
            high = budget - 26 + int(odd)
            if any(x >> i & 1 for x in points):
                high = min(high, budget-26)
            if star_edges < count:
                high = min(high, budget-28)
            if star_edges > high:
                break
            upper.append(high)
        if len(upper) == 6 and sum(upper) >= budget - 2*sum(ts):
            yield points, keys, upper


def add_shapes(f, mark, flag, stars, count, ts, adjacent, budget):
    choices = []
    containing = {x: [] for x in stars}
    over = {}
    under = {}
    for points, keys, upper in normalized_stars(count, ts, adjacent, budget):
        choice = f.var('shape', *points)
        choices.append(choice)
        for x in points:
            containing[x].append(choice)
            f.add(-choice, stars[x])
        for i,t in enumerate(ts):
            if count == 3 and not t:
                # A split without a common vertical edge needs four vertical
                # marks. A constant direction with no distance-four pair does too.
                split = any(x >> i & 1 for x in points)
                far = sum((x ^ y).bit_count() == 4
                          for x,y in combinations((0, *points), 2))
                if (split and upper[i] != budget-28) or (not split and not far):
                    if i not in under:
                        marks = sorted({mark(x, i) for x in range(64)})
                        under[i] = f.counts([-m for m in marks], 29)[-1]
                    f.add(-choice, -under[i])
            if upper[i] != budget-28:
                continue
            if i not in over:
                marks = sorted({mark(x, i) for x in range(64)})
                over[i] = f.counts(marks, upper[i] + 2*t + 1)[-1]
            f.add(-choice, -over[i])
        if ts[0]:
            candidates = []
            for x in range(2,64,2):
                if x.bit_count() > 2:
                    continue
                if count == 2:
                    d = ((x ^ points[0]) & ~1).bit_count()
                    if min(d, 5-d) < x.bit_count():
                        continue
                if any(keys[i] == keys[i-1] and not (x >> (i-1) & 1) and (x >> i & 1)
                       for i in range(2,6)):
                    continue
                candidates.append(flag(x,0))
            f.add(-choice, *candidates)
    f.add(*choices)
    for x in stars:
        if x:
            f.add(-stars[x], *containing[x])

    # Across the boundary of a folded flag set, a transverse mark is needed.
    for i,t in enumerate(ts):
        if not t:
            continue
        for j in range(6):
            if i == j:
                continue
            for x in range(64):
                if x & (1 << i) or x > ((63 ^ x) & ~(1 << i)):
                    continue
                group = [mark(y,j) for y in (x, x ^ (1 << i), 63 ^ x, 63 ^ x ^ (1 << i))]
                f.add(-flag(x,i), flag(x ^ (1 << j),i), *group)


def group_case(count, budget, ts, adjacent):
    original = count == 2 and sum(ts) <= 2

    def extend(f, mark, flag, saturated):
        forced = f.var('star', 0)
        f.add(forced)
        stars = {x: f.var('star', x) for x in range(64) if x.bit_count() <= 4}
        f.at_most(list(stars.values()), count)
        f.at_most([-z for z in stars.values()], len(stars)-count)
        if adjacent:
            f.at_most([-stars[1 << i] for i in range(6)], 6-adjacent)
        if not original:
            add_shapes(f, mark, flag, stars, count, ts, adjacent, budget)
        elif not ts[0]:
            # With no flag, there is no other symmetry reduction in case().
            if adjacent:
                for i in range(adjacent):
                    f.add(stars[1 << i])
            else:
                f.add(*(stars[(1 << d)-1] for d in range(1,5)))
        for x, y in combinations(stars, 2):
            if (x ^ y).bit_count() > 4:
                f.add(-stars[x], -stars[y])
        for x, z in stars.items():
            if not x:
                continue
            for i in range(6):
                f.add(-z, mark(x, i))
                f.add(-z, -flag(x, i))
                if x >> i & 1:
                    f.add(-z, -saturated[i])
            f.add(-z, *(mark(63 ^ x, i) for i in range(6)))

        exempt = {}
        preserve_one = budget + sum(ts) <= 34 or 5*(budget-1) + 4*sum(ts) < 165
        for i in range(6):
            for x in range(64):
                if x & (1 << i):
                    continue
                ends = [x, x ^ (1 << i), 63 ^ x, 63 ^ x ^ (1 << i)]
                if count == 3 and (preserve_one or (sum(ts) > 0 and budget + sum(ts) <= 35)):
                    if preserve_one:
                        continue
                    # At least two stars must be lost upon removal. A pair of
                    # affected stars can occupy just one side of this folded edge.
                    need = []
                    for y,z in (ends[:2], ends[2:]):
                        if y in stars and z in stars:
                            both = f.var('pair', y, z)
                            f.add(-both, stars[y])
                            f.add(-both, stars[z])
                            need.append(both)
                    exempt[x, i] = need
                    continue
                if preserve_one and 0 not in ends:
                    continue
                need = [stars[y] for y in ends if y in stars and (y or not preserve_one)]
                exempt[x, i] = need
        return exempt

    f = case(ts, budget, extend, normalize=original)
    if count == 3:
        tighten(f, count, ts, budget)
    return f


def tighten(f, count, ts, budget):
    """Count the marks outside all stars and record local support implications."""
    axes = range(6)

    def mark(x, i):
        return f.names['mark', i, x & ~(1 << i)]

    def flag(x, i):
        mask = ~(1 << i)
        return f.names['flag', i, min(x & mask, (63 ^ x) & mask)]

    outside = []
    for i in axes:
        for x in range(64):
            if x & (1 << i):
                continue
            y = x ^ (1 << i)
            # Count an unflagged mark away from all stars and their opposites.
            if not x or y == 63:
                continue
            near = [f.names['star', z] for z in (x, y, 63 ^ x, 63 ^ y)
                    if z.bit_count() <= 4]
            extra = f.var('outside', i, x)
            f.add(-mark(x,i), flag(x,i), *near, extra)
            outside.append(extra)
    # An edge between two selected stars is possible only when budget >= 28+u_i.
    max_edges = count-1 if budget >= 28+count-1 else 0
    far = budget - 2*sum(ts) - (7*count-max_edges-int(max_edges>0))
    f.at_most(outside, far)
    for i in axes:
        for x in range(64):
            if x & (1 << i):
                continue
            y = x ^ (1 << i)
            # A mark uniquely serving a square in its direction needs
            # transverse flags or a supporting mark at the opposite square.
            for j in axes:
                if i == j:
                    continue
                w = f.names['essential', x, i, j]
                f.add(-w, flag(x, i), flag(x, j), flag(y, j), mark(63 ^ x, i),
                      mark(63 ^ x ^ (1 << j), i))


def cases(count):
    for total in range(10):
        previous = 0
        for adjacent in range(count):
            budget = (20*(32 + count) + 5*adjacent - 16*total - 1)//20
            if budget < 28 or budget == previous:
                continue
            previous = budget
            if count == 2 and (budget + total < 34 or 5*budget + 4*total < 165):
                continue
            if count == 3 and (5*budget + 4*total < 170 or budget - 2*total < 19):
                continue
            for profile in combinations_with_replacement(range(min(2 if budget <= 31 else 4, total)+1), 6):
                if sum(profile) != total:
                    continue
                upper = sum(budget - 26 + any(u % 2 for j, u in enumerate(profile) if i != j)
                            for i in range(6))
                if upper >= budget - 2*total:
                    yield budget, profile[::-1], adjacent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('count', type=int, choices=[2, 3])
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    todo = list(cases(args.count))
    with tempfile.TemporaryDirectory() as folder:
        for k in range(len(todo))[args.start:args.stop]:
            budget, ts, adjacent = todo[k]
            f = group_case(args.count, budget, ts, adjacent)
            print(k, budget, ts, adjacent,
                  replay(f, Path(folder)/'stars.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()

"""Explore payments for five unit marks with large pools of small classes."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def subsets(n, maximum):
    for size in range(maximum + 1):
        for points in combinations(range(n), size):
            yield frozenset(points)


def safe_selection(items, counts, debt, needed):
    available = tuple(i for i, count in enumerate(counts) for _ in range(count))
    for taken_debt in subsets(debt, min(debt, needed)):
        limit = needed - len(taken_debt)
        wanted = needed + len(taken_debt)
        choices = []
        for i in available:
            kind, item = items[i]
            modes = []
            if kind == 'T':
                if item == -1 or item in taken_debt:
                    modes.append((int(item == -1), True, None))
            else:
                intersection = item & taken_debt
                if intersection:
                    modes.append((0, False, item - taken_debt if len(intersection) == 1 else None))
                if len(item) < 3 and limit:
                    modes.append((1, False, None if intersection else item))
            if modes:
                choices.append((i, modes))
        for selected in combinations(choices, wanted):
            for modes in product(*(modes for _, modes in selected)):
                used = sum(paid for paid, _, _ in modes)
                if used > limit:
                    continue
                fixed = sum(fixed for _, fixed, _ in modes)
                live = [trace for _, _, trace in modes if trace is not None]
                free = limit - used
                # Every discarded live pair needs a paid point that it contains.
                for drop in range(min(free, len(live)) + 1):
                    for vanished in combinations(range(len(live)), drop):
                        if any(len(live[i]) == 2 for i in vanished):
                            continue
                        left = [trace for i, trace in enumerate(live) if i not in vanished]
                        if fixed:
                            good = not left or (fixed == 1 and len(left) == 1)
                        else:
                            good = len(left) // 2 <= free - drop and all(
                                not (a & b) or a == b and len(a) == 2
                                for a, b in combinations(left, 2)
                            )
                        if good:
                            return tuple(i for i, _ in selected)
    return None


def payment_patterns(debt, needed, candidates):
    marks = range(debt)
    debts = list(subsets(debt, min(debt, needed)))
    types = [('T', i) for i in marks] + [('T', -1)]
    types += [('P', s) for s in subsets(debt, 3)]
    patterns = set()
    forbid = lambda choices: patterns.add(tuple(sorted(choices)))
    paid_t = types.index(('T', -1))
    paid_p = types.index(('P', frozenset()))
    support = [frozenset((i,)) for i in marks] + [frozenset()]
    support += [s for _, s in types[paid_p:]]
    local_debt = 4 - needed
    for contained in combinations(marks, local_debt):
        available = [i for i, row in enumerate(support) if row <= set(contained)]
        for choices in combinations_with_replacement(available, 4):
            flex = sum(i >= paid_p for i in choices)
            if needed == 2 or flex != 1:
                forbid(choices)
    if needed <= 3:
        for i in combinations_with_replacement((paid_t, paid_p), needed):
            forbid(i)
    else:
        for total in (4, 5):
            for i in combinations_with_replacement((paid_t, paid_p), total):
                if i.count(paid_p) != 1 or total == 5:
                    forbid(i)
    if needed == 2:
        for i, j in combinations_with_replacement(range(paid_p, len(types)), 2):
            a, b = types[i][1], types[j][1]
            if len(a) == 3 or len(b) == 3:
                continue
            if not (a & b) or a == b and len(a) == 2:
                forbid((i, j))
        for i in range(paid_p, len(types)):
            if len(types[i][1]) < 3:
                forbid((paid_t, i))
        for d in marks:
            supported = [i for i in range(paid_p, len(types)) if d in types[i][1]]
            for i, j in combinations_with_replacement(supported, 2):
                if min(len(types[i][1]), len(types[j][1])) < 3:
                    forbid((d, i, j))
    else:
        for i in combinations_with_replacement(
            [j for j in range(paid_p, len(types)) if len(types[j][1]) in (1, 2)], needed
        ):
            sets = [types[j][1] for j in i]
            if all(not (x & y) or x == y and len(x) == 2 for x, y in combinations(sets, 2)):
                forbid(i)
        for i in combinations_with_replacement(
            [j for j in range(paid_p, len(types)) if len(types[j][1]) in (0, 2)], needed
        ):
            sets = [types[j][1] for j in i]
            if needed == 3 and all(not x & y or x == y for x, y in combinations(sets, 2)):
                forbid(i)
    if needed == 3:
        for i in range(paid_p + 1, len(types)):
            if len(types[i][1]) == 1:
                forbid((paid_t, paid_p, i))
                forbid((paid_p, paid_p, i))
    for used in debts:
        if not used:
            continue
        wanted = needed + len(used)
        vanished = [i for i in range(paid_p, len(types)) if len(types[i][1] & used) >= 2]
        live = [i for i in range(paid_p, len(types)) if len(types[i][1] & used) == 1]
        for count in range(1, min(wanted, 2 * (needed - len(used)) + 1) + 1):
            for chosen in combinations_with_replacement(live, count):
                sets = [types[i][1] - used for i in chosen]
                if not all(not x & y or x == y and len(x) == 2 for x, y in combinations(sets, 2)):
                    continue
                for rest in combinations_with_replacement(vanished, wanted-count):
                    forbid(chosen + rest)
    return types, debts, sorted(patterns)


def verify_payments(debt, needed, candidates):
    """Exact replay on multisets of marked supports."""
    types, debts, patterns = payment_patterns(debt, needed, candidates)
    width = len(types)
    by_threshold = [[] for _ in range(candidates * width)]
    for pattern in patterns:
        bits = [1 << (candidates * i + count - 1) for i, count in Counter(pattern).items()]
        witness = sum(bits)
        for bit in bits:
            by_threshold[bit.bit_length() - 1].append(witness ^ bit)

    debt_add = []
    total_add = []
    for kind, item in types:
        only_debt = all_relevant = 0
        for j, taken in enumerate(debts):
            if kind == 'T':
                debt_place = item in taken
                can_use = debt_place or item == -1
            else:
                debt_place = len(item & taken) >= 2
                can_use = debt_place or bool(item & taken and len(item) < 3)
            if debt_place:
                only_debt |= 1 << (8 * j)
            if can_use:
                all_relevant |= 1 << (8 * j)
        debt_add.append(only_debt)
        total_add.append(all_relevant)
    high = sum(128 << (8 * j) for j in range(len(debts)))
    debt_base = sum((128 - 2 * len(taken)) << (8 * j) for j, taken in enumerate(debts))
    total_base = sum((128 - needed - len(taken)) << (8 * j) for j, taken in enumerate(debts))
    counts = [0] * width
    nodes = [0] * (candidates + 1)

    def check(start, remaining, seen, debt_sum, total_sum):
        nodes[candidates - remaining] += 1
        if not remaining:
            if safe_selection(types, counts, debt, needed) is None:
                return {item: count for item, count in zip(types, counts) if count}
            return None
        for i in range(start, width):
            if 0 < i < debt and counts[i] == counts[i - 1]:
                continue
            position = candidates * i + counts[i]
            if any(seen & prior == prior for prior in by_threshold[position]):
                continue
            new_debt_sum = debt_sum + debt_add[i]
            new_total_sum = total_sum + total_add[i]
            if (new_debt_sum + debt_base) & (new_total_sum + total_base) & high:
                continue
            counts[i] += 1
            leftover = check(i, remaining - 1, seen | (1 << position), new_debt_sum, new_total_sum)
            counts[i] -= 1
            if leftover:
                return leftover
        return None

    leftover = check(0, candidates, 0, 0, 0)
    print((debt, needed, candidates), 'prefix counts', nodes, flush=True)
    return leftover


def payment_profiles(debt, needed, candidates, refinements=30, show_patterns=False):
    """Ignore paid-point intersections and test the resulting payment bounds."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp

    types, debts, patterns = payment_patterns(debt, needed, candidates)
    start_flags = len(types) + len(debts)
    maximum = min(candidates, needed + min(needed, debt))
    width = start_flags + len(types) * maximum
    matrix = [np.array([1] * len(types) + [0] * (width - len(types)))]
    lower = [candidates]
    upper = [candidates]

    def add(coordinates, lo, hi):
        row = np.zeros(width)
        for index, value in coordinates:
            row[index] = value
        matrix.append(row)
        lower.append(lo)
        upper.append(hi)

    def flag(index, threshold):
        return start_flags + index * maximum + threshold - 1

    for index in range(len(types)):
        for threshold in range(1, maximum + 1):
            f = flag(index, threshold)
            add(((index, 1), (f, -threshold)), 0, np.inf)
            add(((index, 1), (f, -candidates)), -np.inf, threshold - 1)

    def forbid(selection):
        multiplicities = Counter(selection)
        add(((flag(i, c), 1) for i, c in multiplicities.items()),
            -np.inf, len(multiplicities) - 1)

    for pattern in patterns:
        forbid(pattern)
    for index, used in enumerate(debts):
        debt_only = []
        with_paid = []
        for kind, item in types:
            if kind == 'T':
                debt_only.append(item in used)
                with_paid.append(item == -1 or item in used)
            else:
                intersection = len(item & used)
                debt_only.append(intersection >= 2)
                with_paid.append(intersection >= 2 or (intersection and len(item) < 3))
        first = np.array(debt_only + [0] * (width - len(types)), dtype=int)
        second = np.array(with_paid + [0] * (width - len(types)), dtype=int)
        first[len(types) + index] = -candidates
        second[len(types) + index] = candidates
        matrix.extend((first, second))
        lower.extend((-np.inf, -np.inf))
        upper.extend((2 * len(used) - 1, needed + len(used) - 1 + candidates))
    for iteration in range(refinements + 1):
        result = milp(np.zeros(width), integrality=np.ones(width),
                      bounds=Bounds(np.zeros(width), np.array([candidates] * len(types) + [1] * (width - len(types)))),
                      constraints=LinearConstraint(matrix, lower, upper))
        if result.status == 2:
            print('Infeasible after', iteration, 'refinements')
            return None
        assert result.success, result.message
        counts = [round(count) for count in result.x[:len(types)]]
        selected = safe_selection(types, counts, debt, needed)
        if selected is None or iteration == refinements:
            return {item: count for item, count in zip(types, counts) if count}
        if show_patterns:
            print(tuple(sorted(selected)), flush=True)
        forbid(selected)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    assert verify_payments(5, 2, 10) is None

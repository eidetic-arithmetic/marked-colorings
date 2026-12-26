"""Joint charge tests for two marked four-leaf centers at sixteen."""
from collections import Counter, defaultdict
from functools import cache
from itertools import chain, combinations, combinations_with_replacement, permutations, product
from math import comb
from pathlib import Path
import sys

from lower16_six_columns import profiles
from lower16_unit_profiles import J, rows as unit_rows

if not __debug__:
    raise RuntimeError("Enable assertions")

# Lower charges on 16, 15, 14 and 13 points, and a loss bound given
# by the pair (isolated sites, four-set bases).
CHARGES = (
    (209, 125, 69, 34),
    (292, 180, 103, 53),
    (319, 200, 117, 62),
    (348, 215, 123, 63),
    (375, 235, 137, 72),
    (402, 255, 151, 81),
    (402, 255, 151, 81),
)
LOSSES = ((1, 0), (2, 0), (0, 1), (2, 0), (3, 0), (4, 0), (1, 1))


def marked_groups(t, d, count, lower=(0, 0)):
    """Partitions into marked centers, with t four-leaf and d other names."""
    if count == 0:
        if t == d == 0:
            yield ()
        return
    for i in range(t + 1):
        for j in range(d + 1):
            if not 1 <= i + j <= 3 or (i, j) < lower:
                continue
            for rest in marked_groups(t - i, d - j, count - 1, (i, j)):
                yield ((i, j),) + rest


def group_types(leaves, other):
    for left in combinations_with_replacement((1, 2), leaves):
        for right in combinations_with_replacement((3, 4, 5, 6), other):
            yield left + right


def bills(j, r, ordinary, marked):
    """Calculate residual room before, and after every joint deletion."""
    all_groups = ordinary + marked
    excess = tuple(range(len(ordinary))) + tuple(
        i for i in range(len(ordinary), len(all_groups)) if len(all_groups[i]) > 1
    )
    for i in range(len(excess) + 1):
        m = 16 - i
        if i == 0:
            long = sum(c in (2, 4, 5, 6) for group in all_groups for c in group)
            additional = {5: 428 if long >= 4 else 468, 6: 386, 7: 303,
                          8: 220 if r else 137}.get(j, 137)
            if r == 3 and j >= 6:
                additional = 428
        else:
            failing = 4 if r == 3 else max(0, min(4, 10 - j)) if j < 9 else 0
            additional = failing * (0, 60, 42, 24)[i]
        for deleted in combinations(excess, i):
            dropped = [c for k in deleted for c in all_groups[k]]
            kept = [c for k, group in enumerate(all_groups) if k not in deleted for c in group]
            paid = sum(k >= len(ordinary) for k in deleted)
            lost = sum(LOSSES[c][0] + (m - 4) * LOSSES[c][1] for c in dropped)
            room = (7 - len(dropped) + paid) * comb(m - 1, 4) - comb(m, 5) + lost
            room -= j * J[i] + additional + sum(CHARGES[c][i] for c in kept)
            yield deleted, room


def two_center_profiles():
    for j, r, a, o, t in profiles():
        if r == 3 and j >= 7:
            continue
        d = 13 - j - o - t
        for counts in marked_groups(t, d, 13 - j - r):
            if sum(bool(l) for l, _ in counts) > 2:
                continue
            if r == 3 and any(sum(g) > 2 for g in counts):
                continue
            ord_types = ((0,),) * a
            for ordinary_rest in combinations_with_replacement(range(1, 7), o - a):
                ordinary = ord_types + tuple((c,) for c in ordinary_rest)
                for marked in product(*(group_types(*g) for g in counts)):
                    rooms = tuple(bills(j, r, ordinary, marked))
                    if min(room for _, room in rooms) >= 0:
                        yield j, r, ordinary, tuple(sorted(marked)), rooms


def five_unit_profiles():
    """The same simultaneous deletions when all marked lists have at most three leaves."""
    for j, r, marked_hm, copies, ordinary_hm, margin in unit_rows(5, 5):
        if marked_hm or copies or margin < 0 or (r == 3 and j > 7):
            continue
        for o in range(ordinary_hm, r + 1):
            if r == 3 and j == 7 and o != 1:
                continue
            for counts in marked_groups(0, 12 - j - o, 12 - j - r):
                if r == 3 and any(sum(g) > 2 for g in counts):
                    continue
                for ordinary_rest in combinations_with_replacement(range(1, 7), o - ordinary_hm):
                    ordinary = ((0,),) * ordinary_hm + tuple((c,) for c in ordinary_rest)
                    for marked in product(*(group_types(*group) for group in counts)):
                        rooms = tuple(bills(j, r, ordinary, marked))
                        if min(room for _, room in rooms) >= 0:
                            yield j, r, ordinary, tuple(sorted(marked)), rooms


def verify_bills():
    results = list(two_center_profiles())
    survivors = {(j, r, ordinary, marked) for j, r, ordinary, marked, _ in results}
    totals = Counter(row[0] for row in survivors)
    print('Survivors by small-class count', dict(sorted(totals.items())))
    assert totals == {5: 19, 6: 1, 7: 1, 8: 1, 9: 5}
    high_room = {j: max(rooms[0][1] for k, _, _, _, rooms in results if k == j)
                 for j in (7, 8, 9)}
    assert high_room == {7: 17, 8: 19, 9: 104}
    print('Surviving placements by (j, r, o, t)')
    print(dict(sorted(Counter((j, r, len(o), sum(c in (1, 2) for g in m for c in g))
                              for j, r, o, m in survivors).items())))
    for j, r, ordinary, marked, rooms in results:
        if j in (5, 6):
            assert sum(c in (2, 4, 5, 6) for group in ordinary + marked for c in group) < 4
        if j == 5 and not ordinary:
            assert marked == ((1, 1), (1, 1), (3,), (3,), (3, 3))
            assert rooms[0][1] == 14
        if j == 5 and ordinary:
            assert r == 3 and len(ordinary) == 1 and rooms[-1][1] <= 22
        if j == 6:
            assert r == 2 and not ordinary
            assert Counter(marked) == {(1, 1): 2, (3,): 3}
            assert rooms[0][1] == 15


def verify_five_bills():
    results = {}
    ordinary_nine = -1
    for j, r, ordinary, marked, rooms in five_unit_profiles():
        key = (j, r, len(ordinary))
        data = results.setdefault(key, ({}, [-1] * 4))
        data[0][ordinary, marked] = rooms[0][1]
        for deleted, room in rooms:
            data[1][len(deleted)] = max(data[1][len(deleted)], room)
            if key == (9, 2, 1) and deleted == (0,):
                ordinary_nine = max(ordinary_nine, room)
    for key, (placements, room) in sorted(results.items()):
        print(key, len(placements), room)
    assert len(results[7, 3, 1][0]) == 5 and results[7, 3, 1][1][3] == 41
    assert results[6, 3, 1][1][3] == 68
    assert results[5, 3, 2][1][3] == 23
    assert results[7, 2, 2][1][2] == 1
    assert results[8, 2, 2][1][2] == 9
    assert (9, 2, 0) not in results and ordinary_nine == 155
    assert results[9, 2, 2][1][2] == 59
    six_zero = results[6, 3, 0][0]
    assert len(six_zero) == 12
    assert sum(room <= 16 for room in six_zero.values()) == 6


def trace_selection(candidate_count, debt_count):
    """Find deletions yielding two additional excesses from P/T candidates."""
    sys.path.insert(0, str(Path(__file__).resolve().parent / 'trace-audit'))
    from selection import extend, key

    @cache
    def matching(masks):
        if not masks:
            return True
        first, *others = sorted(masks, key=int.bit_count)
        if first.bit_count() < 2:
            return False
        for edge in edge_masks(first):
            live = tuple(sorted(mask & ~edge for mask in others if mask & edge != edge))
            if matching(live):
                return True
        return False

    @cache
    def edge_masks(mask):
        return tuple(i | j for i, j in combinations(
            (1 << i for i in range(mask.bit_length()) if mask >> i & 1), 2
        ))

    def matchable(rows):
        return matching(tuple(sorted(sum(1 << x for x in row) for row in rows)))

    needed = debt_count + 2
    frontier = [[]]
    for length in range(1, candidate_count + 1):
        next_frontier = {}
        for previous in frontier:
            for rows in extend(previous):
                if length >= needed and any(
                    matchable(list(chosen) + [rows[-1]])
                    for chosen in combinations(previous, needed - 1)
                ):
                    continue
                next_frontier.setdefault(key(rows), rows)
        frontier = list(next_frontier.values())
        print('frontier', candidate_count, debt_count, length, len(frontier), flush=True)

    @cache
    def canonical_rows(columns):
        """Canonical incidence columns, with every row order attaining them."""
        signatures = defaultdict(list)
        for row in range(needed):
            signature = tuple(sorted(column.bit_count() for column in columns if column >> row & 1))
            signatures[signature].append(row)
        orders = product(*(permutations(signatures[s]) for s in sorted(signatures)))
        best_columns = None
        best_orders = []
        for order in orders:
            order = tuple(chain.from_iterable(order))
            relabelled = tuple(sorted(
                sum(((column >> i) & 1) << j for j, i in enumerate(order)) for column in columns
            ))
            if best_columns is None or relabelled < best_columns:
                best_columns = relabelled
                best_orders = [order]
            elif relabelled == best_columns:
                best_orders.append(order)
        return best_columns, best_orders

    def witnessed(columns, flex):
        if not flex:
            return True
        canonical_columns, orders = canonical_rows(columns)
        canonical_flex = min(sum(((flex >> i) & 1) << j for j, i in enumerate(order))
                             for order in orders)
        return orientation_works(canonical_columns, canonical_flex)

    @cache
    def orientation_works(columns, flex):
        if not flex:
            return True
        sets = [{i for i, column in enumerate(columns) if column >> j & 1}
                for j in range(needed)]
        flexible_rows = [i for i in range(needed) if flex >> i & 1]
        masks = [sub for sub in range(1, 1 << needed) if sub & flex and sub.bit_count() <= 4]
        for centers in product(*(sets[i] for i in flexible_rows)):
            orientation = dict(zip(flexible_rows, centers))
            for sub in masks:
                deleted = {x for i, x in orientation.items() if sub >> i & 1}
                live = [row - deleted for i, row in enumerate(sets)
                        if sub >> i & 1 and len(row - deleted) == 3 - (i in orientation)]
                if not matchable(live):
                    break
            else:
                return True
        return False

    @cache
    def fixed_cube(count):
        """Bitsets of center assignments using each label at each fixed row."""
        base = debt_count + 1
        universe = (1 << base**count) - 1
        labels = []
        for index in range(count):
            block = base**index
            repeats = universe // ((1 << (base * block)) - 1)
            zero = ((1 << block) - 1) * repeats
            labels.append(tuple(zero << (label * block) for label in range(base)))
        return universe, tuple(labels)

    @cache
    def fixed_options(count, chosen, unpaid, paid_slots):
        """Assignments consistent with one option's reserved places."""
        universe, labels = fixed_cube(count)
        if not chosen:
            return universe
        i, *rest = chosen
        result = 0
        if unpaid:
            allowed = sum(labels[i][label] for label in unpaid)
            result = allowed & fixed_options(count, tuple(rest), unpaid, paid_slots)
        if paid_slots:
            result |= labels[i][0] & fixed_options(count, tuple(rest), unpaid, paid_slots - 1)
        return result

    def deletion_options(flexible_rows, fixed_rows, n, coarse=False):
        options = []
        fixed_subsets = [chosen for count in range(min(4, len(fixed_rows)) + 1)
                         for chosen in combinations(range(len(fixed_rows)), count)]
        for size in range(3):
            for group in combinations(range(n + debt_count), size):
                deleted = set(group)
                flexible_all = [row - deleted for row in flexible_rows if row & deleted]
                flexible_live = [trace for trace in flexible_all if len(trace) == 2]
                for chosen in fixed_subsets:
                    if len(flexible_all) + len(chosen) < 2:
                        continue
                    live_fixed = [fixed_rows[i] for i in chosen if not fixed_rows[i] & deleted]
                    for keep_count in range(len(flexible_live), -1, -1):
                        drop = len(flexible_live) - keep_count
                        margin = len(flexible_all) + len(chosen) - drop - 2
                        if margin < 0:
                            break
                        # With arbitrary fixed triples, one pair and one triple
                        # can always be hit. A collection with no pair can use
                        # the four-list result if every surviving list is special.
                        if coarse and chosen:
                            if keep_count > 1 or (keep_count == 1 and len(chosen) > 1):
                                continue
                            options.append((deleted, chosen, margin))
                            break
                        if any(matchable(list(keep) + live_fixed)
                               for keep in combinations(flexible_live, keep_count)):
                            options.append((deleted, chosen, margin))
                            break
        options.sort(key=lambda row: (len(row[1]), -row[2], len(row[0])))
        return options

    def uncovered(options, n, fixed_count):
        universe, _ = fixed_cube(fixed_count)
        for debt_in_support in range(debt_count + 1):
            for internal in combinations(range(n), debt_in_support):
                debt = internal + tuple(range(n, n + debt_count - debt_in_support))
                covered = 0
                for deleted, chosen, margin in options:
                    unpaid = tuple(i for i, x in enumerate(debt, 1) if x in deleted)
                    if len(unpaid) > margin:
                        continue
                    covered |= fixed_options(fixed_count, chosen, unpaid, 2 - len(deleted))
                    if covered == universe:
                        break
                else:
                    return debt, universe ^ covered
        return None

    @cache
    def coarse_covers(columns, flex_count, fixed_count):
        triangles = [{i for i, mask in enumerate(columns) if mask >> j & 1}
                     for j in range(flex_count)]
        fixed = [set()] * fixed_count
        return uncovered(deletion_options(triangles, fixed, len(columns), coarse=True),
                         len(columns), fixed_count) is None

    tested = 0
    for index, rows in enumerate(frontier, 1):
        if candidate_count > 6 and index % 1000 == 0:
            print('Checked systems:', index - 1, 'of', len(frontier), flush=True)
        n = len(set.union(*rows))
        assert set.union(*rows) == set(range(n))
        subsets = []
        for subset in combinations(range(candidate_count), needed):
            columns = tuple(sorted(
                mask for x in range(n)
                if (mask := sum((x in rows[i]) << j for j, i in enumerate(subset)))
            ))
            subsets.append((subset, columns))
        for flex in range(1, 1 << candidate_count):
            flexible_rows = [row for i, row in enumerate(rows) if flex >> i & 1]
            fixed_rows = [row for i, row in enumerate(rows) if not (flex >> i & 1)]
            if candidate_count > 6 and coarse_covers(key(flexible_rows), len(flexible_rows), len(fixed_rows)):
                continue
            if any(witnessed(columns,
                             sum(((flex >> i) & 1) << j for j, i in enumerate(subset)))
                   for subset, columns in subsets):
                continue
            tested += 1
            options = deletion_options(flexible_rows, fixed_rows, n)
            failure = uncovered(options, n, len(fixed_rows))
            if failure:
                debt, bits = failure
                assignment = (bits & -bits).bit_length() - 1
                fixed_centers = []
                for _ in fixed_rows:
                    assignment, label = divmod(assignment, debt_count + 1)
                    fixed_centers.append(debt[label - 1] if label else -1)
                print('Unresolved selection:', rows, flex, debt, fixed_centers, flush=True)
                return False
    print('Decorated systems after orientation:', tested, flush=True)
    return True


if __name__ == '__main__':
    if len(sys.argv) == 1:
        verify_bills()
    elif sys.argv[1:] == ['--five']:
        verify_five_bills()
    else:
        assert sys.argv[1] == '--selection'
        cases = {7: (4, 2), 8: (6, 3), 9: (7, 4)}
        for j in map(int, sys.argv[2:] or cases):
            assert trace_selection(*cases[j]), j

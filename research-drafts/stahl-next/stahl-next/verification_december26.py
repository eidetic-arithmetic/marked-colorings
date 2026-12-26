"""Numerical comparisons for the six-unit lower-layer loss bound of 222."""

from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from math import comb

from four_remainder import check

SCALE = 5000


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def ordinary_trace_capacity(m):
    through_trace = comb(m, 4) + 5 * comb(m, 3) - comb(m - 4, 4) - 5 * comb(m - 4, 3)
    best = 0
    for ordinary_suffixes in range(m - 3):
        for marked_suffixes in range(6):
            exceptions = ordinary_suffixes + marked_suffixes
            if exceptions < 2:
                continue
            avoiding_trace = sum(
                choose(5 - marked_suffixes, other_marks)
                * choose(m - 4 - ordinary_suffixes, 4 - exceptions - other_marks)
                for other_marks in range(2 - marked_suffixes)
            )
            best = max(best, through_trace + exceptions + avoiding_trace)
    return best


def twenty_point_prices(base, high, extra):
    m = 20
    weight = 4487
    counted_demand = comb(m, 5) + 12 * comb(m, 4) + 45 * comb(m, 3)
    demand = SCALE * counted_demand - (SCALE - weight) * comb(m, 5)

    def through_center(ordinary_avoided, marks_available):
        return sum(site_price * comb(m - 1 - ordinary_avoided, 4 - marks)
                   * comb(marks_available, marks)
                   for marks, site_price in enumerate((weight, SCALE, SCALE)))

    full = through_center(0, 6)
    single = max(full - through_center(a, 1 + a) + SCALE for a in range(6))
    multiple = 0
    for a in range(6):
        for b in range(6):
            for ordinary_common in range(min(a, b) + 1):
                for marks_common in range(6 - max(a, b)):
                    if not 1 <= ordinary_common + marks_common <= 4:
                        continue
                    available_marks = a + b + marks_common - 4
                    if available_marks < 0:
                        continue
                    both_avoided = through_center(a + b - ordinary_common, available_marks)
                    bill = (full - through_center(a, 1 + a) - through_center(b, 1 + b)
                            + both_avoided + SCALE * (m + 2))
                    multiple = max(multiple, bill)

    gaps = [demand - (centers - multi) * single - multi * multiple
            - SCALE * ((m - 1 - centers) * base + 4 * (high - base) + extra)
            for centers, multi in ((m - 12, 0), (m - 11, 2), (m - 10, 4))]
    return single, multiple, gaps


def verify_prices():
    feasible_gaps, marked_hm_gaps = [], []
    for m in range(11, 21):
        output = StringIO()
        with redirect_stdout(output):
            check(m)
        n, _, single, multiple, base, old_high, extra, *gaps = map(int, output.getvalue().split())
        assert n == m and len(gaps) == 3
        high = min(old_high, max(base, ordinary_trace_capacity(m)))
        if m == 20:
            single, multiple, adjusted = twenty_point_prices(base, high, extra)
        else:
            single *= SCALE // 100
            multiple *= SCALE // 100
            four_premiums_saved = 4 * (old_high - high)
            adjusted = [gap * (SCALE // 100) + SCALE * four_premiums_saved for gap in gaps]
        for (centers, multi), gap in zip(((m - 12, 0), (m - 11, 2), (m - 10, 4)), adjusted):
            if 0 <= multi <= centers:
                feasible_gaps.append(gap)
        if m > 11:
            # Move from (m-12, 0) to (m-11, 1) and allow just two premiums.
            two_premiums_saved = 2 * SCALE * (high - base)
            marked_hm_gaps.append(adjusted[0] + two_premiums_saved + SCALE * base - multiple)
        assert single > multiple and single >= SCALE * high
    assert min(feasible_gaps) == 1105448 > 221 * SCALE
    assert min(marked_hm_gaps) == 1263605 > 221 * SCALE
    print("Minimum price gaps at scale", SCALE, min(feasible_gaps), min(marked_hm_gaps))


def verify_shadows():
    shadow, feasible = set(), []
    blocks = sorted(combinations(range(11), 8), key=lambda block: block[::-1])
    for second, block in enumerate(blocks, 1):
        shadow.update(combinations(block, 3))
        first = comb(11, 3) - len(shadow)
        if second <= first:
            feasible.append((first, second))
    assert max(first + second for first, second in feasible) == 110
    assert max(first + 2 * second for first, second in feasible) == 135
    assert min((5 - h) * comb(6 + h, 3) for h in range(1, 5)) == 120
    prefix = comb(9, 6) + comb(8, 5)
    blocks = sorted(combinations(range(11), 6), key=lambda block: block[::-1])
    four_shadow = {subset for block in blocks[:prefix] for subset in combinations(block, 4)}
    assert prefix == 140 and len(four_shadow) == 182
    print("Eleven-point shadow bounds", 110, 135, len(four_shadow))


def verify_restrictions():
    losses = 221
    assert 420 > 12 * 12 + losses
    assert 360 > max(73, 55) + losses
    assert 15018759 - 100 * (10 * 8553 + 4 * 6518 + 6 * 6348) > 100 * losses
    assert 15018759 - 100 * (8 * 8553 + 3 * 7848 + 4 * 6518 + 5 * 6348) > 100 * losses
    ordinary, two_mark = comb(11, 5), 45 * comb(11, 3)
    assert ordinary - (231 + 9) + two_mark - (825 + 9 * 725) > losses + 22
    assert two_mark - (8 * 725 + 2 * 675) > losses + 22
    allowance = losses + 9
    two_mark_deficit = two_mark - (825 + 7 * 725 + 2 * 675)
    other_allowance = allowance - two_mark_deficit - 20
    assert allowance - two_mark_deficit == 55 < 3 * 20
    assert 725 - (55 - 20) > 685
    assert ordinary - other_allowance - 6 - 231 >= 140
    assert 2 * comb(11, 4) - 315 - 2 * (comb(11, 4) - 182) == 49 > other_allowance
    print("Four-name lower-layer loss bound", losses + 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify_prices()
    verify_shadows()
    verify_restrictions()

"""Capacity and deletion tests with at least four opposite prescriptions."""

from collections import Counter
from math import comb

from upper25_cores import hm, profiles, sizes, star, triangle
from upper25_deficient import hidden


MIXED = {
    (): (41, 36, 30, 25, 18, 13),
    (2,): (26, 21, 15, 9, 7, 2),
    (3,): (33, 28, 21, 15, 11, 7),
    (2, 3): (17, 12, 7, 2),
    (3, 3): (23, 16, 11, 7, 3),
    (3, 3, 3): (11,),
}


def candidates():
    """Keep residual orders above twelve after dropping all singletons."""
    for m in range(13, 22):
        for weight in range(1, 11):
            for empty, singletons, cores in profiles(m, 4, weight):
                if not empty or len(cores) < 4 or cores[-1] != 4:
                    continue
                for remaining in range(max(0, weight - singletons), weight + 1):
                    order = 5 + empty + len(cores) - remaining
                    if not 13 <= order <= m or hidden(cores, 4 + remaining):
                        continue
                    room = (empty * hm(order) + sizes(order, cores)
                            - comb(order, 5) - remaining * star(order))
                    if room >= 0:
                        yield order, remaining, empty, cores, room


def hall_deficiency(weight):
    """Upper bound the weight that cannot be paid by incident cores."""
    largest = 0
    for units in range(1, weight + 1):
        for repeated in range(min(1, units - 1) + 1):
            points = units - repeated
            multiplicity = min(points, 4)
            neighbors = (2 * points + repeated + multiplicity - 1) // multiplicity
            largest = max(largest, units - neighbors)
    return largest


def paid_cycle(order, weight, cores):
    for unpaid in range(hall_deficiency(weight) + 1):
        remaining = len(cores) - weight + unpaid
        enough = 5 + 2 * unpaid
        if remaining >= enough and order - enough // 3 >= 10:
            continue
        if remaining < 4 + unpaid or not hidden(cores[:remaining], 4 + unpaid):
            return False
    return True


def stable_cycle(order, weight, empty, cores):
    # These are the separate stable-set certificates.
    two_units = order in (13, 14) and weight >= 2 and empty <= order - 8
    three_units = weight >= 3 and ((order == 13 and empty <= 6)
                                  or (order == 15 and empty <= 7))
    equality = sum(cores) == order + weight
    if two_units:
        if equality and (weight >= 3 or cores.count(2) <= 2):
            return True
        return hidden(cores, len(cores))
    if three_units:
        if equality and weight >= 4:
            return True
        return hidden(cores, len(cores))
    return False


def reserve_four(order, empty, cores, room, target=12):
    """Test all completion type counts using four reserved prescriptions."""
    needed = 5 + empty + 4 - target
    reserved = cores[-4:]
    quadruples = reserved.count(4)
    table = MIXED.get(tuple(size for size in reserved if size < 4))
    if not 0 <= needed <= empty or target == 12 and table is None:
        return False

    high = hm(order)
    triangle_size = triangle(order)
    type_three = max(triangle_size, star(order) - 2 * comb(order - 6, 4)
                     + comb(order - 8, 4) + 2)
    type_four = star(order) - 2 * comb(order - 6, 4) + comb(order - 7, 4) + 2
    long_four = star(order) - comb(order - 5, 4) + order - 5

    for hm_count in range(empty + 1):
        for short_count in range(empty + 1 - hm_count):
            for long_count in range(empty + 1 - hm_count - short_count):
                shortfall = ((high - type_four) * short_count
                             + (high - long_four) * long_count)
                if shortfall > room:
                    continue
                left = empty - hm_count - short_count - long_count
                for medium in range(left + 1):
                    other = left - medium
                    bill = (shortfall + (high - type_three) * medium
                            + (high - triangle_size) * other)
                    if bill > room:
                        continue
                    if other > empty - needed:
                        return False

                    choose_hm = min(needed, hm_count)
                    choose_short = min(needed - choose_hm, short_count)
                    left_to_choose = needed - choose_hm - choose_short
                    choose_long = min(left_to_choose, long_count)
                    choose_medium = left_to_choose - choose_long
                    sites = choose_hm + 2 * choose_short
                    if target == 12:
                        slots = quadruples + choose_long
                        if order == 13:
                            if slots >= len(table) or sites + 9 * choose_medium > table[slots]:
                                return False
                        else:
                            for extra_quadruples in range(choose_medium + 1):
                                groups = slots + extra_quadruples
                                extras = 4 * choose_medium - 3 * extra_quadruples
                                if groups >= len(table) or sites + extras > table[groups]:
                                    return False
                    else:
                        reserved_sites = sizes(target, reserved)
                        medium_price = 9 if order == 13 else target - 3
                        sites += ((target - 4) * choose_long
                                  + medium_price * choose_medium + reserved_sites)
                        if sites >= {10: 126, 11: 85}[target]:
                            return False
    return True


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = set(candidates())
    assert len(rows) == 1114
    surviving = [row for row in sorted(rows)
                 if row[1] >= 2 and not paid_cycle(row[0], row[1], row[3])]
    excluded = Counter(weight for order, weight, empty, cores, room in surviving
                       if stable_cycle(order, weight, empty, cores)
                       or any(reserve_four(order, empty, cores, room, target)
                              for target in (12, 11, 10)))
    counts = Counter(row[1] for row in surviving)
    for weight in range(2, 8):
        print(weight, counts[weight], excluded[weight], counts[weight] - excluded[weight])
    assert tuple(counts[a] for a in range(2, 8)) == (48, 160, 261, 154, 49, 10)
    assert tuple(excluded[a] for a in range(2, 8)) == (21, 59, 127, 116, 44, 10)


if __name__ == '__main__':
    verify()

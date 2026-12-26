"""Signed center counts opposite a deficient four-set."""

from collections import Counter
from functools import cache
from math import comb

from upper25_cores import hm, sizes, star, triangle
from upper25_quartic_budget import candidates, paid_cycle, reserve_four, stable_cycle


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@cache
def minimum_deficit(order, weight, assigned, retained, unpaid):
    """Bound the deficit after full stars, grouping by deleted points."""
    deleted = order - retained
    positive = assigned - weight + unpaid
    deficit = choose(retained, 5) + unpaid * choose(retained - 1, 4)
    for count in range(1, 6):
        choices = choose(deleted, count)
        positive_sum = positive * choose(deleted - 1, count - 1)
        layer = (choices * unpaid * choose(retained - 1, 4 - count)
                 + (choices - positive_sum) * choose(retained, 5 - count))
        deficit += max(0, layer)
    return deficit


@cache
def restriction_cap(order):
    if order < 10:
        return choose(order, 5)
    if order == 10:
        return 126
    return hm(order)


def restriction_possible(order, weight, cores, bills, remaining, total, retained, unpaid):
    """Test a signed count summary on the full and nonpositive grounds."""
    assigned = len(bills)
    deleted = order - retained
    positive = assigned - weight + unpaid
    if unpaid > 2 * retained or deleted > positive or (deleted == 0 and positive != 0):
        return False
    if minimum_deficit(order, weight, assigned, retained, unpaid) > total:
        return False

    killed = (deleted + 3) // 4
    alive = cores[:max(0, len(cores) - killed)]
    exceptions = 0
    for cost, category in bills:
        if category == 2:
            exceptions += min(cost, max(0, retained - 4))
        elif category == 3 and order >= 14:
            exceptions += min(cost, max(4, retained - 3))
        else:
            exceptions += cost

    if 10 <= retained <= 12:
        threshold = {10: 126, 11: 85, 12: 44}[retained]
        extra = max(0, len(remaining) + len(alive) - (unpaid + retained - 9))
        if extra <= len(alive):
            dropped = alive[len(alive) - extra:]
            if exceptions + sizes(retained, dropped) < threshold:
                return False

    cover = (exceptions + sum(min(cap, restriction_cap(retained)) for cap in remaining)
             + sum(choose(retained - t, 5 - t) for t in alive))
    return cover >= choose(retained, 5) + unpaid * choose(retained - 1, 4)


def possible_counts(order, weight, cores, counts, category_caps, exception_costs, small):
    """Track compatible summaries as names are assigned to centers."""
    remaining = [small] * counts[-1]
    options = []
    for category, (cap, cost, number) in enumerate(zip(category_caps, exception_costs, counts)):
        remaining.extend([cap] * number)
        options.extend([(cap, cost, category)] * number)
    options.sort(key=lambda item: item[0] - item[1], reverse=True)

    total = sizes(order, cores) + sum(remaining)
    bills = []
    states = {(order, weight)}
    for cap, cost, category in options:
        total -= cap - cost
        bills.append((cost, category))
        remaining.remove(cap)
        following = set()
        for retained, unpaid in states:
            following.add((retained, unpaid))
            if retained:
                following.add((retained - 1, unpaid))
            if unpaid:
                following.add((retained, unpaid - 1))
        states = {(n, u) for n, u in following
                  if restriction_possible(order, weight, cores, bills, remaining, total, n, u)}
        if not states:
            return False
    return True


def excluded(order, weight, empty, cores, room):
    high = hm(order)
    small = triangle(order)
    type_four = star(order) - 2 * comb(order - 6, 4) + comb(order - 7, 4) + 2
    long_four = star(order) - comb(order - 5, 4) + order - 5
    medium = max(small, star(order) - 2 * comb(order - 6, 4) + comb(order - 8, 4) + 2)
    category_caps = (high, type_four, long_four, medium)
    exception_costs = (1, 2, order - 5, order - 4)

    for hm_count in range(empty + 1):
        for short_count in range(empty + 1 - hm_count):
            for long_count in range(empty + 1 - hm_count - short_count):
                shortfall = (high - type_four) * short_count + (high - long_four) * long_count
                if shortfall > room:
                    continue
                left = empty - hm_count - short_count - long_count
                for medium_count in range(left + 1):
                    other = left - medium_count
                    if shortfall + (high - medium) * medium_count + (high - small) * other > room:
                        continue
                    counts = (hm_count, short_count, long_count, medium_count, other)
                    if possible_counts(order, weight, cores, counts, category_caps, exception_costs, small):
                        return False
    return True


def remaining_rows():
    for row in sorted(set(candidates())):
        order, weight, empty, cores, room = row
        if weight < 2 or len(cores) > weight + 3:
            continue
        if paid_cycle(order, weight, cores) or stable_cycle(order, weight, empty, cores):
            continue
        if any(reserve_four(order, empty, cores, room, target) for target in (12, 11, 10)):
            continue
        yield row


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    incoming = list(remaining_rows())
    survivors = [row for row in incoming if not excluded(*row)]
    before = Counter(row[1] for row in incoming)
    after = Counter(row[1] for row in survivors)
    for weight in range(2, 7):
        print(weight, before[weight], after[weight])
    assert len(incoming) == 193
    assert tuple(after[a] for a in range(2, 7)) == (16, 50, 76, 31, 2)
    print("Surviving order, weight, empty names, cores, shortfall")
    for row in survivors:
        print(*row)


if __name__ == "__main__":
    verify()

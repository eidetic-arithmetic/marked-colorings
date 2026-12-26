"""Force payments by selecting the target order and the four reserved rows."""
from collections import Counter
from functools import cache
from itertools import combinations, product

from five import caps, forest
from link import types
from upper25_center_restriction import excluded, remaining_rows
from upper25_cores import hm, sizes, triangle
from upper25_quartic_budget import MIXED, hall_deficiency


@cache
def allowances(order):
    """Upper sizes for five assignable types and the small classes."""
    bounds = caps(order)
    table = types(order, bounds)
    return (hm(order), bounds[4],
            max(v for (g, t, _), v in table.items() if g >= 3 and t == 4),
            max(v for (g, t, _), v in table.items() if g in (3, 4) and t < 4),
            max(v for (g, t, _), v in table.items() if g >= 5 and t == 3),
            triangle(order))


def counts(order, empty, room):
    high = hm(order)
    prices = tuple(high - cap for cap in allowances(order))
    for h in range(empty + 1):
        for two in range(empty - h + 1):
            for long in range(empty - h - two + 1):
                spent = prices[1]*two + prices[2]*long
                if spent > room:
                    continue
                left = empty - h - two - long
                for few in range(left + 1):
                    for extra in range(left - few + 1):
                        small = left - few - extra
                        if spent + prices[3]*few + prices[4]*extra + prices[5]*small <= room:
                            yield h, two, long, few, extra, small


@cache
def absorbs(target, reserved, selected):
    """The loss tests allow these four rows and all selected exceptions."""
    h, two, long, few, extra = selected
    sites = h + 2*two + 4*few + extra
    quads = long + extra
    if target < 12:
        losses = sizes(target, reserved) + sites + (target-4)*quads
        return losses < {10: 126, 11: 85}[target]
    table = MIXED.get(tuple(x for x in reserved if x < 4))
    index = reserved.count(4) + quads
    return table is not None and index < len(table) and sites <= table[index]


@cache
def subcounts(vector, total):
    return tuple(row for row in product(*(range(min(x, total)+1) for x in vector))
                 if sum(row) == total)


@cache
def hide(order, remaining, paid):
    """A single cycle must hide all unpaid rows and the paid exceptions."""
    h, two, long, few, extra = paid
    # At 14 and 15 a list of three need not share a triple.
    for loose in range(few+1 if order <= 15 else 1):
        sites = h + 2*two + 3*loose
        quads = remaining.count(4) + long
        triples = remaining.count(3) + few - loose + extra
        if not forest(sites, quads, triples, remaining.count(2)):
            return False
    return True


@cache
def forced_cycle(order, weight, cores, selected, payments):
    """For any payments guaranteed among selected colors choose enough of them."""
    needed = weight + 4 - len(cores)
    if payments < needed:
        return False
    units = weight - needed
    remaining = cores[:4 + hall_deficiency(units)]
    for eligible in subcounts(selected, payments):
        if not any(hide(order, remaining, paid) for paid in subcounts(eligible, needed)):
            return False
    return True


@cache
def test(order, weight, empty, cores, selected):
    other = empty - sum(selected)
    for target in (12, 11, 10):
        unpaid = other + 8 - target
        if unpaid >= weight:
            continue
        for reserved in sorted(set(combinations(cores, 4)), reverse=True):
            if not absorbs(target, reserved, selected):
                continue
            if unpaid < 0:
                return 'reserve'
            free = list(cores)
            for size in reserved:
                free.remove(size)
            short = sum(size <= unpaid + 1 for size in free)
            forced = weight - unpaid - short
            if forced_cycle(order, weight, cores, selected, forced):
                return 'cycle'
    return None


def contradiction(order, weight, empty, cores, count):
    for priority in ((0, 1, 3, 2, 4), (0, 1, 2, 3, 4), (0, 1, 2, 4, 3)):
        selected = [0]*5
        for kind in priority:
            for _ in range(count[kind]):
                selected[kind] += 1
                verdict = test(order, weight, empty, cores, tuple(selected))
                if verdict:
                    return verdict
    return None


def inputs():
    for row in remaining_rows():
        order, weight, empty, cores, room = row
        gap = len(cores) - weight
        if not 14 <= order <= 3*weight + (6 if gap == 3 else 8):
            continue
        if excluded(*row):
            continue
        # No pair at gap 3 is impossible by the interval argument.
        if gap == 3 and min(cores) >= 3:
            excess = sum(cores) - order - weight
            assert excess <= 1 or excess + cores.count(3) <= 5
            continue
        if gap == 3 and cores.count(2) == 1 and cores.count(3) == 0 and sum(cores) == order + weight:
            continue
        assert 0 <= gap <= 3
        yield row


def survivors(row):
    order, weight, empty, cores, room = row
    for count in counts(order, empty, room):
        if not contradiction(order, weight, empty, cores, count):
            yield count


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    initial = list(inputs())
    final = Counter()
    for row in initial:
        order, weight, empty, cores, room = row
        number = sum(1 for _ in survivors(row))
        if number:
            print(order, weight, empty, ''.join(map(str, cores)), room, number)
            final[len(cores)-weight] += 1
    print("Initial", len(initial), "remaining", sum(final.values()), "by gap", sorted(final.items()))
    assert len(initial) == 98
    assert final == {1: 3, 2: 17, 3: 7}


if __name__ == "__main__":
    verify()

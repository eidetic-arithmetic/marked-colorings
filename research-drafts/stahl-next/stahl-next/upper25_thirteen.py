"""Selecting a matching and marked points at residual order 13."""
from collections import Counter
from itertools import combinations, product

from upper25_deficient import bits, columns, hidden
from upper25_quartic_budget import candidates, paid_cycle, reserve_four


def rows(order):
    """Numerical tests preceding the choice of a matching."""
    for l, a, z, cores, room in sorted(set(candidates())):
        if l != order or a < 2 or len(cores) > a + 3:
            continue
        if paid_cycle(l, a, cores):
            continue
        # Use only the two-unit bound at thirteen.
        if l == 13 and z == 5 and (hidden(cores, len(cores)) or
                                   (sum(cores) == l + a and a >= 3)):
            continue
        if not any(reserve_four(l, z, cores, room, s) for s in (12, 11, 10)):
            yield a, z, cores


def partitions(n, minimum=1):
    if not n:
        yield ()
    for j in range(minimum, n+1):
        for rest in partitions(n-j, j):
            yield (j,) + rest


def incidences(l, a, cores):
    """Positive weights and all prescribed sets up to the indicated permutations."""
    excess = sum(cores) - l - a
    assert excess >= 0
    for double in range(2):
        weights = (2,)*double + (1,)*(a - 2*double)
        for surplus in product(range(excess+1), repeat=len(weights)):
            if sum(surplus) > excess:
                continue
            if tuple(sorted(surplus[double:])) != surplus[double:]:
                continue
            initial = tuple(1+x+y for x, y in zip(weights, surplus))
            for tail in partitions(excess - sum(surplus)):
                degrees = initial + tuple(1+x for x in tail)
                for pattern in columns(cores, degrees):
                    i = len(degrees)
                    result = []
                    for size, mask in pattern:
                        count = size - mask.bit_count()
                        result.append(mask | (((1 << count) - 1) << i))
                        i += count
                    assert i == l
                    yield weights, tuple(result)


def tests(l, weights, cost):
    """Reserve weight of sum cost. Mark the points unavailable for new pairs."""
    for keep in product(*(range(x+1) for x in weights)):
        if sum(keep) != cost:
            continue
        support = sum(1 << i for i, x in enumerate(keep) if x)
        extra = tuple(1 << i for i, x in enumerate(keep) for _ in range(weights[i] - x))
        if support.bit_count() == 3:
            assert cost == 3
            for v in bits(support):
                # The two marks other than v are paired to each other.
                yield support, (support ^ v,), extra
        else:
            assert 1 <= support.bit_count() <= 2
            for u in bits(((1 << l) - 1) ^ support):
                # If just one mark is kept, the partner of u can be chosen later.
                used = support | u if support.bit_count() == 2 else support
                yield used, tuple(x | u for x in bits(support)), extra


def matched(cores, used, extra, deletions=0):
    """Pay a row, hit it with a new edge, or (above 13) delete a point."""
    if used.bit_count() > 13:
        return False
    if not cores:
        return True
    row, rest = cores[0], cores[1:]
    for i, x in enumerate(extra):
        if row & x and matched(rest, used, extra[:i] + extra[i+1:], deletions):
            return True
    for x, y in combinations(bits(row & ~used), 2):
        pair = x | y
        remaining = tuple(k for k in rest if k & pair != pair)
        if matched(remaining, used | pair, extra, deletions):
            return True
    if deletions:
        for x in bits(row & ~used):
            remaining = tuple(k for k in rest if not k & x)
            if matched(remaining, used, extra, deletions-1):
                return True
    return False


def succeeds(l, weights, prescribed, cost):
    for used, free, extra in tests(l, weights, cost):
        pending = tuple(k for k in prescribed if not any(k & f == f for f in free))
        if matched(pending, used, extra, l-13):
            return True
    return False


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    totals = Counter()
    for a, z, cores in rows(13):
        assert 6 <= z <= 7
        counts = Counter()
        for weights, prescribed in incidences(13, a, cores):
            assert succeeds(13, weights, prescribed, z-4), (weights, prescribed)
            counts[2 in weights] += 1
        print(a, z, "".join(map(str, cores)), counts[False], counts[True])
        totals[z] += sum(counts.values())
    assert totals == {6: 7529, 7: 1603}
    print("Patterns by number of unprescribed names", sorted(totals.items()))


if __name__ == "__main__":
    verify()

"""Last two-row boundary in Five-Lift-Parity.md. Python 3.10+, no dependencies."""
from functools import cache
from itertools import combinations, permutations

POINTS = range(4)
PAIRS = tuple(combinations(POINTS, 2))
ARCS = tuple(permutations(POINTS, 2))
UNIT = {arc: 1 << i for i, arc in enumerate(ARCS)}
UPPER = sum(UNIT[p] for p in PAIRS)


def partitions(items):
    """Equivalence classes of recorded symbols, in order of first occurrence."""
    if not items:
        yield ()
        return
    last = frozenset([items[-1]])
    for blocks in partitions(items[:-1]):
        yield blocks + (last,)
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block | last,) + blocks[i+1:]


def transpose(vector):
    return sum(UNIT[y, x] for x, y in ARCS if vector & UNIT[x, y])


def span(generators):
    values = {0}
    for x in generators:
        if x not in values:
            values |= {x ^ y for y in values}
    return values


def plus(positive, negative):
    """0..3 label pairs with d. Pair tuples label exceptional pairs."""
    for x, y in ARCS:
        if x in positive:
            yield UNIT[x, y]
    for y, z in PAIRS:
        if (y, z) in negative:
            for x in POINTS:
                if x not in (y, z):
                    yield UNIT[x, y] | UNIT[x, z]


@cache
def possible(positive, negative):
    forward = span(plus(positive, negative))
    backward = span(map(transpose, plus(negative, positive)))
    return tuple(x for x in forward & backward if x.bit_count() % 2 == 0)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for count in range(3):
        cases = maximum = 0
        for exceptional in combinations(PAIRS, count):
            for blocks in partitions(exceptional + tuple(POINTS)):
                cases += 1
                # Compare in block order. All unrecorded symbols go last.
                generators = []
                for a, b in combinations(blocks + (frozenset(),), 2):
                    generators.extend(possible(a, b))
                values = span(generators)
                maximum = max(maximum, len(values))
                for x in values:
                    if x == transpose(x):
                        assert (x & UPPER).bit_count() % 2 == 0, (blocks, x)
        print(count, cases, maximum)
        assert cases == (15, 312, 3045)[count]
        assert maximum == (8, 8, 32)[count]


if __name__ == "__main__":
    verify()

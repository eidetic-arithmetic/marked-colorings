"""Three unit marks, two paired together. See Upper-25-Three-Columns.md."""
from itertools import combinations

from upper25_square import EDGES, SQUARES
from upper25_two_columns import subset, upper, verify


def palette(index):
    return range(7*index + 1, 7*index + 8)


def exact(index, names):
    for i, literal in enumerate(palette(index)):
        yield [literal if i in names else -literal]


def first_use(start):
    order = start + [x for x in range(64) if x not in start]
    assert sorted(order) == list(range(64))
    for i, x in enumerate(order):
        for k in range(1, 7):
            yield [-palette(x)[k]] + [palette(y)[k-1] for y in order[:i+1]]


def clauses(case):
    # Bit zero is the pair of marked points.
    for x in range(32):
        for a, b in zip(palette(x), palette(63 ^ x)):
            yield [-a, -b]
    for r, (x, y) in enumerate(EDGES, 64):
        need = 1 if x ^ y == 1 else 2
        for c in combinations(palette(r), 8 - need):
            yield list(c)
        for t in x, y:
            yield from subset(palette(r), palette(t))
    for r, square in enumerate(SQUARES, 256):
        bound = 5 if (square[0] ^ square[-1]) & 1 else 4
        yield from upper(palette(r), bound)
        for t in square:
            yield from subset(palette(t), palette(r))

    if case in ("4+2", "4+3"):
        yield from first_use([0, 63, 1, 62, 2, 61])
        yield from exact(0, range(4))
        yield from exact(63, range(4, 6 if case == "4+2" else 7))
        return

    for x in range(64):
        yield from upper(palette(x), 3)
    if case == "edge":
        yield from exact(0, (0, 1, 2))
        yield from exact(2, (1, 2, 3))
        yield from first_use([0, 2, 63, 61, 1, 3])
    else:
        assert case == "small"
        yield from first_use([0, 63, 1, 62])
        r = 256 + len(SQUARES)
        for x, y in EDGES:
            if x ^ y != 1:
                for t in (x, y):
                    yield from subset(palette(t), palette(r))
                yield from upper(palette(r), 3)
                r += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for case in ("small", "4+3", "4+2", "edge"):
        print(case, *verify(clauses(case)), flush=True)

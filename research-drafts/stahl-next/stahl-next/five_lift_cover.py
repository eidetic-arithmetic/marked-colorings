"""Four-set cover elimination for Five-Lift-Cover.md. Python 3.10+."""

from collections import Counter
from functools import cache, lru_cache
from itertools import combinations
from sys import argv

from five_lift_marked import (
    EDGES, ODD, bad, basis, feasible, free, project, projected, representatives, survivors,
)
from five_lift_parity import UNIT


# The third row is 0,...,3. Point 4 belongs to both other rows.
ALL = (1 << 11) - 1
ROWS = (0b00011110000, 0b11100010000, 0b00000001111)


def points(m):
    """Single-point masks contained in m."""
    while m:
        yield m & -m
        m &= m - 1


def subsets(m, k):
    return map(sum, combinations(points(m), k))


FOURS = tuple(subsets(ALL, 4))


@cache
def recorded(a):
    return sum(1 << k for k, (x, y) in enumerate(EDGES)
               if a & (1 << x) and a & (1 << y))


def cone(a, b):
    """First permitted signed row. Zero indicates a clear face."""
    for i, r in enumerate(ROWS, start=1):
        if not (b & r) and (a & ~r).bit_count() <= 1:
            return i
        if not (a & r) and (b & ~r).bit_count() <= 1:
            return -i
    return 0


def boundary(a, b):
    for x in points(a):
        yield a ^ x, b
    for y in points(b):
        yield a, b ^ y


@cache
def at_three(a, b, row):
    """Read only the edge with signs +R1 and +R2."""
    if {row, cone(a, b)} != {1, 2}:
        return 0
    value = 0
    for x, y in boundary(a, b):
        if x in (1, 2, 4, 8) and y in (1, 2, 4, 8):
            value ^= UNIT[x.bit_length() - 1, y.bit_length() - 1]
    return value


CLEAR = {}


@cache
def at_four(a, b):
    row = cone(a, b)
    if not row:
        # Separate vanishing equation for every clear signed four-face.
        k = CLEAR.setdefault((a, b), len(CLEAR))
        return 1 << (13 + k)
    value = 0
    for x, y in boundary(a, b):
        value ^= at_three(x, y, row)
    return value


@cache
def sources():
    """A possible source gives twelve entries, total parity and clear equations."""
    result = []
    for k in (2, 3):
        for a in subsets(ALL, k):
            for b in subsets(ALL ^ a, 5 - k):
                if cone(a, b):
                    continue
                value = 0
                for x, y in boundary(a, b):
                    value ^= at_four(x, y)
                value |= ODD * ((value & (ODD - 1)).bit_count() % 2)
                if value:
                    result.append((a, b, recorded(a), recorded(b), value))
    return tuple(result)


@lru_cache(maxsize=128)
def triangles(h, j):
    """Extend the pair to a triple while retaining both labels."""
    result = []
    for a, b, left, right, value in sources():
        if left & ~h or right & ~j:
            continue
        d, e, label = (a, b, j) if a.bit_count() == 3 else (b, a, h)
        completions = tuple(e | t for t in points(ALL ^ a ^ b)
                            if not (recorded(e | t) & ~label))
        if completions:
            result.append((a, b, d, completions, value))
    return tuple(result)


@cache
def canonical(s):
    """Only the counts in each of the first two private triples matter."""
    a = (s & 0b00011100000).bit_count()
    b = (s & 0b11100000000).bit_count()
    return (s & 31) | (((1 << a) - 1) << 5) | (((1 << b) - 1) << 8)


@cache
def options(a, b):
    """Representatives of T containing a and avoiding b."""
    return frozenset(canonical(t) for t in FOURS if t & a == a and not (t & b))


@lru_cache(maxsize=2048)
def columns(h, j, s):
    return tuple((options(a, b), value)
                 for a, b, d, completions, value in triangles(h, j)
                 if (s & d).bit_count() == 2
                 and any((s & e).bit_count() == 2 for e in completions))


@cache
def restricted(h, j, s, possible):
    """Generators of the obstruction image for positive H and negative J."""
    if recorded(ALL ^ s) & (h | j):
        return ()

    # Keep exactly the subspace with zero in the parity and equation bits.
    rows = basis(v for choices, v in columns(h, j, s) if not choices.isdisjoint(possible))
    return basis(project(v) for v in rows if v < ODD)


def rounds(blocks, h):
    others = tuple(b for b in blocks if b != h)
    base = basis(free(others))
    if feasible(base):
        return None
    neighbors = tuple(j for j in (0,) + others if projected(h, j))
    possible = frozenset(canonical(s) for s in FOURS if not (recorded(ALL ^ s) & h))
    count = 0
    while possible:
        count += 1
        remaining = []
        for s in possible:
            vectors = list(base)
            for j in neighbors:
                vectors.extend(restricted(h, j, s, possible))
                if feasible(vectors):
                    remaining.append(s)
                    break
        if len(remaining) == len(possible):
            return None
        possible = frozenset(remaining)
    return count


def eliminate(blocks):
    for h in sorted(blocks, key=int.bit_count, reverse=True):
        count = rounds(blocks, h)
        if count is not None:
            return count
    raise AssertionError(blocks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if argv[1:] == ["--all"]:
        result = Counter(eliminate(q) if bad(q) else 0 for q in representatives())
        print("Rounds to empty, 0 for the initial parity test", sorted(result.items()))
        assert result == {0: 1723, 1: 656, 2: 3136, 3: 10}
    elif not argv[1:]:
        result = Counter(eliminate(blocks) for blocks in survivors())
        print("Rounds to empty", sorted(result.items()))
        assert result == {1: 17, 2: 27}
    else:
        raise SystemExit("usage: python3 -B five_lift_cover.py [--all]")

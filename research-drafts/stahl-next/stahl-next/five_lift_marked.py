"""Middle pairs for a unit first column. See Five-Lift-Marked.md."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations

from five_lift_parity import POINTS, UPPER, possible, transpose

EDGES = tuple(combinations(range(5), 2))
ODD = 1 << 12


def basis(vectors):
    """Binary row reduction, pivoting on the highest set bit."""
    pivots = {}
    for v in vectors:
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return tuple(pivots.values())


def project(v):
    return (v ^ transpose(v)) | (((v & UPPER).bit_count() % 2) << 12)


def feasible(vectors):
    # The target is just the highest bit. Reduce the argument first.
    rows = basis(vectors)
    return len(basis(rows + (ODD,))) == len(rows)


@cache
def block(mask):
    """Convert a ten-edge mask to the format of five_lift_parity.py."""
    return frozenset(x if y == 4 else (x, y)
                     for i, (x, y) in enumerate(EDGES) if mask >> i & 1)


@cache
def part(h, j):
    return basis(possible(block(h), block(j)))


@cache
def projected(h, j):
    return basis(map(project, part(h, j)))


def free(q):
    return tuple(v for h, j in combinations(q + (0,), 2)
                 for v in projected(h, j))


def bad(q):
    return feasible(free(q))


def passes(q, h):
    """Can three disjoint groups of neighbors each supply odd parity?"""
    others = tuple(j for j in q if j != h)
    common = free(others) + projected(h, 0)
    if feasible(common):
        return True
    spaces = [projected(h, j) for j in others if projected(h, j)]
    winners = []
    for k in range(1, len(spaces) - 1):
        for chosen in combinations(range(len(spaces)), k):
            group = sum(1 << i for i in chosen)
            if any(w & group == w for w in winners):
                continue
            if not feasible(common + tuple(v for i in chosen for v in spaces[i])):
                continue
            if any(not (a & b) and not ((a | b) & group)
                   for a, b in combinations(winners, 2)):
                return True
            winners.append(group)
    return False


def partitions(n):
    if not n:
        yield ()
        return
    last = 1 << (n - 1)
    for q in partitions(n - 1):
        yield q + (last,)
        for i, h in enumerate(q):
            yield q[:i] + (h | last,) + q[i+1:]


def representatives():
    """Relabel the four private points, keeping the double point fixed."""
    moves = []
    for perm in permutations(POINTS):
        image = perm + (4,)
        bits = [1 << EDGES.index(tuple(sorted((image[x], image[y]))))
                for x, y in EDGES]
        moves.append([sum(e for i, e in enumerate(bits) if mask >> i & 1)
                      for mask in range(1 << len(bits))])
    seen = set()
    for q in partitions(len(EDGES)):
        if tuple(sorted(q)) in seen:
            continue
        seen.update(tuple(sorted(move[h] for h in q)) for move in moves)
        yield q
    assert len(seen) == 115975


def survivors(counts=None):
    for q in representatives():
        if counts is not None:
            counts["all"] += 1
        if not bad(q):
            continue
        if counts is not None:
            counts["parity"] += 1
        if all(passes(q, h) for h in q):
            if counts is not None:
                counts["middle"] += 1
            yield q


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    counts = Counter()
    tail = Counter(len(q) for q in survivors(counts))
    print(dict(counts))
    print("By number of blocks", sorted(tail.items()))
    assert counts == {"all": 5525, "parity": 3802, "middle": 44}
    assert tail == {1: 1, 2: 13, 3: 19, 4: 9, 5: 2}

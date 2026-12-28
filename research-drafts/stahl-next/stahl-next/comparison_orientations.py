"""Independent potential equations for Comparison-Orientations.md.

Python standard library only.  A mask has its constant bit at position zero.
We use no signed-face or list-space routines from the original replay.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations


def partition(words=()):
    """First occurrences give a canonical naming of the labels."""
    labels = {}
    return tuple(labels.setdefault(w, len(labels)) for w in words)


def words(n, prefix=(), classes=0):
    if len(prefix) == n:
        yield prefix
        return
    for x in range(classes + 1):
        yield from words(n, prefix + (x,), max(classes, x + 1))


def components(vertices, edges):
    """Map each vertex to the least point of its component."""
    result = {v: v for v in vertices}
    for x, y in edges:
        if x in result and y in result:
            a, b = sorted((result[x], result[y]))
            if a != b:
                result = {v: a if block == b else block for v, block in result.items()}
    return result


def reduce_rows(equations):
    basis = {}
    for row in equations:
        while row:
            p = row.bit_length()
            if p not in basis:
                basis[p] = row
                break
            row ^= basis[p]
    return tuple(basis.values())


@cache
def arcs(n):
    return {(x, y): 1 << i | (x > y)
            for i, edge in enumerate(combinations(range(n), 2), 1)
            for x, y in (edge, edge[::-1])}


@cache
def local(n, first, second):
    """Eliminate the private potentials of (1), leaving only orientation bits."""
    A, e = first
    B, f = second
    size = 1 + n * (n - 1) // 2
    symbols = {}

    def bit(node):
        return 1 << symbols.setdefault(node, size + len(symbols))

    r = {x: components(set(range(n)) - {x}, f) for x in range(n) if x not in A}
    c = {y: components(set(range(n)) - {y}, e) for y in range(n) if y not in B}
    equations = []
    for (x, y), orientation in arcs(n).items():
        # Set the common potential of the free ends to zero.
        row = orientation ^ bit("constant")
        if x in r:
            row ^= bit(("row", x, r[x][y]))
        if y in c:
            row ^= bit(("column", c[y][x], y))
        equations.append(row)
    return tuple(row for row in reduce_rows(equations) if row.bit_length() <= size)


def comparisons(points, edges):
    labels = set(points) | set(edges.values())
    blocks = {i: (tuple(x for x, p in enumerate(points) if i == p),
                  tuple(e for e, a in edges.items() if a == i)) for i in labels | {-1}}
    # A single additional empty block includes every unused list.
    return {(i, j): local(len(points), blocks[i], blocks[j])
            for i, j in combinations(sorted(blocks), 2)}


def odd(points, edges):
    return 1 in reduce_rows(row for rows in comparisons(points, edges).values()
                            for row in rows)


def classify(points, edges):
    """Theorem 3, independent of the potential equations."""
    vertices = set(range(len(points)))
    part = components(vertices, edges)
    colors = {}
    for (x, y), i in edges.items():
        assert colors.setdefault(part[x], i) == i
    labels = {}
    for k, i in colors.items():
        X = {x for x in vertices if part[x] == k}
        labels[k] = {points[x] for x in X}
        marks = {x for x in X if points[x] == i}
        cuts = {x: components(X - {x}, edges) for x in marks}
        for x, y, z in combinations(marks, 3):
            if (cuts[x][y] == cuts[x][z] and cuts[y][x] == cuts[y][z]
                    and cuts[z][x] == cuts[z][y]):
                return "triple"
    T = arcs(max(points) + 1)
    tests = []
    for k, l in combinations(colors, 2):
        if colors[k] == colors[l]:
            continue
        if len(labels[k] & labels[l]) >= 3:
            return "shared"
        for a, b in combinations(labels[k], 2):
            for c, d in combinations(labels[l] - {a, b}, 2):
                tests.append(T[a, c] ^ T[a, d] ^ T[b, c] ^ T[b, d])
    return "interlacing" if 1 in reduce_rows(tests) else "even"


def two_pairs():
    for m, expected in enumerate((15, 312, 3045)):
        count = 0
        for pairs in combinations(combinations(range(4), 2), m):
            for q in words(4 + m):
                assert not odd(q[:4], dict(zip(pairs, q[4:])))
                count += 1
        assert count == expected
        print("Exceptional pairs", m, count)


def monochrome(n):
    pairs = list(combinations(range(n), 2))
    counts = Counter()
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        comp = components(range(n), edges)
        blocks = sorted({comp[x] for x, y in edges})
        for q in words(n + len(blocks)):
            types = dict(zip(blocks, q[n:]))
            coloring = {e: types[comp[e[0]]] for e in edges}
            answer = classify(q[:n], coloring)
            assert odd(q[:n], coloring) == (answer != "even"), (q, coloring)
            counts[answer] += 1
    assert counts == {4: {"even": 3642, "triple": 102},
                      5: {"even": 230443, "triple": 14348}}[n]
    print("Monochrome components", n, sorted(counts.items()))


def example(points, edges, expected):
    assert classify(points, edges) == expected
    assert odd(points, edges) == (expected != "even")


def matching(graph, expected):
    example(tuple(a for e in graph for a in e),
            {(2*i, 2*i + 1): i for i in range(len(graph))}, expected)


def examples():
    example((0, 0, 0, 0), {(0, 1): 0, (0, 2): 0, (0, 3): 0}, "triple")
    example((0, 1, 2, 0, 1, 2), {(0, 1): 0, (1, 2): 0, (3, 4): 1, (4, 5): 1},
            "shared")
    for graph in (list(combinations(range(4), 2)),
                  [(a, b) for a in (0, 1) for b in (2, 3, 4)]):
        matching(graph, "interlacing")
        x, y = graph[0]
        matching(graph[1:] + [(x, 5), (5, y)], "interlacing")
        matching(graph[1:], "even")
    print("All three obstruction types and subdivisions passed")


@cache
def choices(equations):
    """All 64 tournaments on four points, represented by one bit each."""
    return sum(1 << z for z in range(64)
               if all(not ((row & (1 | (z << 1))).bit_count() % 2)
                      for row in equations))


def middle(points, edges):
    spaces = {e: choices(rows) for e, rows in comparisons(points, edges).items()}
    all_orders = (1 << 64) - 1
    both = all_orders
    for mask in spaces.values():
        both &= mask
    if both:
        return 0
    for h in set(points) | set(edges.values()):
        common = all_orders
        extra = []
        for pair, mask in spaces.items():
            if h not in pair or -1 in pair:
                common &= mask
            elif mask != all_orders:
                extra.append(mask)
        if not common:
            continue
        # Assign each comparison to one of three groups. A shared state
        # records the three sets of orientations still feasible, up to S3.
        states = {(common,) * 3}
        for mask in extra:
            states = {tuple(sorted(state[:k] + (state[k] & mask,) + state[k+1:]))
                      for state in states for k in range(3)}
        if (0, 0, 0) not in states:
            return 1
    return 2


def marked():
    pairs = list(combinations(range(4), 2))
    moves = [image + tuple(4 + pairs.index(tuple(sorted((image[x], image[y]))))
                           for x, y in pairs) for image in permutations(range(4))]
    counts, tail = Counter(), Counter()
    seen = set()
    for q in words(10):
        if q in seen:
            continue
        orbit = {partition(q[i] for i in move) for move in moves}
        assert seen.isdisjoint(orbit)
        seen.update(orbit)
        result = middle(q[:4], dict(zip(pairs, q[4:])))
        counts[result] += 1
        if result == 2:
            tail[len(set(q))] += 1
    assert len(seen) == 115975
    assert sum(counts.values()) == 5525 and counts[1] + counts[2] == 3802
    assert counts[2] == 44 and tail == {1: 1, 2: 13, 3: 19, 4: 9, 5: 2}
    print("Marked lists", len(seen), sum(counts.values()), counts[1] + counts[2],
          counts[2], sorted(tail.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    two_pairs()
    examples()
    marked()
    monochrome(4)
    monochrome(5)

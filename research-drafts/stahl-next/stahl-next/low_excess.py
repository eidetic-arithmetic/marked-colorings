"""The four ten-point obstructions in Low-Excess.md. All counts are integral."""
from itertools import combinations

V = tuple(range(10))
EDGES = list(combinations(V, 2))


def tables(labels, budget):
    """Complete one B-slack table with entries fixed modulo four."""
    base = {(i, j): (labels[i] + labels[j]) % 4 for i, j in EDGES}
    left = [budget - sum(base[e] for e in EDGES if i in e) for i in V]
    assert all(x >= 0 and x % 4 == 0 for x in left)
    left = [x // 4 for x in left]
    add = {}

    def visit(index):
        if index == len(EDGES):
            if not any(left):
                yield {e: base[e] + 4*add[e] for e in EDGES}
            return
        i, j = EDGES[index]
        cap = min(left[i], left[j])
        if (j > i+1 and labels[j-1] == labels[j]
                and all(add[k, j-1] == add[k, j] for k in range(i))):
            cap = min(cap, add[i, j-1])
        for x in range(left[i] if j == 9 else 0, cap+1):
            add[i, j] = x
            left[i] -= x
            left[j] -= x
            yield from visit(index+1)
            left[i] += x
            left[j] += x
    yield from visit(0)


def possibilities(e, s):
    """Possible z(e,f) for ALL f on the remaining eight points simultaneously."""
    points = tuple(i for i in V if i not in e)
    if s == 0:
        for q in combinations(points, 4):
            if points[0] in q:
                yield {(i, j): int((i in q) == (j in q))
                       for i, j in combinations(points, 2)}
    else:
        assert s == 1
        for a in combinations(points, 2):
            yield {f: 5 if f == a else int(set(a).isdisjoint(f))
                   for f in combinations(points, 2)}


def possible(s, e, z):
    a, b = e
    for (c, d), val in z.items():
        u = 4*val - s[e] - s[c, d]
        for i, j in ((c, d), (d, c)):
            p, q = s[tuple(sorted((a, i)))], s[tuple(sorted((b, j)))]
            r = u + p + q  # four times the new z value
            if r < 0 or r % 4:
                return False
            if min(p, q) == 0 and r > 4:
                return False
            if min(p, q) == 1 and r not in (0, 4, 20):
                return False
    return True


def check():
    for labels, budget, tested in (
            ("0000000000", 4, 0),
            ("0000000011", 14, 1),
            ("0011111113", 14, 1),
            ("0011111333", 14, 1)):
        count = 0
        for s in tables(tuple(map(int, labels)), budget):
            count += 1
            assert all(sum(s[e] for e in EDGES if i in e) == budget for i in V)
            assert any(not any(possible(s, e, z) for z in possibilities(e, tested))
                       for e in EDGES if s[e] == tested)
        print(labels, "row sum", budget, "tables excluded", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()

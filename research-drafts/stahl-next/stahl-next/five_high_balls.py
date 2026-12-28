"""Construct the five high neighborhoods and their balanced certificate."""

from collections import Counter
from itertools import combinations


PAIRS = list(combinations(range(5), 2))


def centers(m):
    assert m >= 4
    if m == 4:
        r = [0]*5
        edges = {(i, j): (2 if j-i == 2 else 1) if j < 4 else 0 for i, j in PAIRS}
    elif m == 7:
        r = [1, 1, 1, 0, 0]
        edges = {(i, j): 2 * (j >= 3) for i, j in PAIRS}
    else:
        r = [(m-5+i)//5 for i in range(5)]
        edges = {(i, j): m-4-2*(r[i]+r[j]) for i, j in PAIRS}

    assert min(edges.values()) >= 0 and sum(edges.values()) == 2*m
    adjacency = [[] for _ in r]
    for (i, j), count in edges.items():
        for _ in range(count):
            adjacency[i].append(j)
            adjacency[j].append(i)
    stack = [next(i for i in range(5) if adjacency[i])]
    tour = []
    while stack:
        v = stack[-1]
        if not adjacency[v]:
            tour.append(stack.pop())
            continue
        w = adjacency[v].pop()
        adjacency[w].remove(v)
        stack.append(w)
    assert len(tour) == 2*m+1 and tour[0] == tour[-1]
    x = [0]*5
    for p, pair in enumerate(zip(tour, tour[1:])):
        for i in range(5):
            if (i in pair) != (p % 2):
                x[i] |= 1 << p
    for i in range(5):
        assert x[i].bit_count() == m and 2*r[i] <= m-3
    for i, j in PAIRS:
        common = (x[i] & x[j]).bit_count()
        assert common-r[i]-r[j] in (1, 2)
        assert m-common >= r[i]+r[j]+2
    return x, r


def bits(s):
    while s:
        p = s & -s
        yield p
        s -= p


def row_weights(m):
    x, r = centers(m)
    ground = (1 << (2*m))-1
    rows = Counter()
    high = set()
    for i, j in PAIRS:
        path = [x[i]]
        for a, b in zip(bits(x[i] & x[j]), bits(ground ^ (x[i] | x[j]))):
            path.append(path[-1] ^ a ^ b)
        assert path[-1] == ground ^ x[j]
        left = path[:r[i]+1]
        right = [ground ^ w for w in reversed(path[-1-r[j]:])]
        for part in (left, right):
            high.update(part)
            for u, v in zip(part, part[1:]):
                rows[u & v] += 2
                rows[ground ^ u] += 1
                rows[ground ^ v] += 1
        u, v = left[-1], right[-1]
        n_common = (u & v).bit_count()
        assert n_common in (1, 2)
        for w in (u, v):
            rows[ground ^ w] += n_common-1
            for t in bits(u & v):
                rows[w ^ t] += 1
    assert not any((ground ^ v) in high for v in high)
    weights = +rows
    for label in weights:
        assert label.bit_count() == m-1 or (ground ^ label) in high
    expected = 8*(m-1)-6
    assert sum(weights.values()) == 2*expected+8
    for t in bits(ground):
        assert sum(bool(t & y) for y in x) in (2, 3)
        assert sum(price for s, price in weights.items() if s & t) == expected
    return weights, expected


def verify_maximum(rows, expected):
    """Exhaust include/exclude branches with an elementary matching bound."""
    items = sorted(rows, key=rows.get, reverse=True)
    adj = [sum(1 << j for j, t in enumerate(items) if not s & t) for s in items]
    prices = list(map(rows.get, items))
    calls = 0

    def visit(pool, weight):
        nonlocal calls
        calls += 1
        assert weight <= expected
        ids = [t.bit_length()-1 for t in bits(pool)]
        upper = weight + sum(prices[i] for i in ids)
        if upper <= expected:
            return
        # For each matched pair of disjoint rows at least the lower price is lost.
        spare = pool
        for j in ids:
            if not (spare >> j & 1):
                continue
            spare ^= 1 << j
            choices = adj[j] & spare
            if choices:
                partner = choices & -choices
                upper -= prices[partner.bit_length()-1]  # Nonincreasing prices.
                if upper <= expected:
                    return
                spare ^= partner
        i = max(ids, key=lambda j: (adj[j] & pool).bit_count())
        pool ^= 1 << i
        visit(pool & ~adj[i], weight + prices[i])
        visit(pool, weight)

    visit((1 << len(items))-1, 0)
    return calls


if __name__ == "__main__":
    for m in range(4, 102):
        rows, expected = row_weights(m)
        if m <= 10:
            print("k, support, maximum, calls", m-1, len(rows), expected,
                  verify_maximum(rows, expected), flush=True)
    print("All column loads and defects checked through k = 100")

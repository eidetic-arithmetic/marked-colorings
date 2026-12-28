"""Check the common-payment rule on all six-point increasing self-dual bits.

One machine integer for each subset represents all the functions at once.
No optimization package or earlier certificate is used.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

N = 63


def singles(mask):
    while mask:
        x = mask & -mask
        yield x
        mask ^= x


def subsets(mask, size):
    for row in combinations(singles(mask), size):
        yield sum(row)


def functions():
    # A one-bit choice propagates upward, with all complementary bits zero.
    up = [sum(1 << y for y in range(N + 1) if x & y == x) for x in range(N + 1)]
    opposite = [
        sum(1 << (N ^ y) for y in range(N + 1) if x & y == x) for x in range(N + 1)
    ]
    full = (1 << (N + 1)) - 1

    def visit(yes, no):
        left = full ^ (yes | no)
        if not left:
            assert all(((yes >> i) ^ (yes >> (N ^ i))) & 1 for i in range(N + 1))
            assert all(not (up[i] & no) for i in range(N + 1) if yes >> i & 1)
            yield yes
            return
        i = (left & -left).bit_length() - 1
        for x in [i, N ^ i]:
            if not ((yes | up[x]) & (no | opposite[x])):
                yield from visit(yes | up[x], no | opposite[x])

    found = list(visit(0, 0))
    assert len(set(found)) == len(found) == 2646
    return [
        sum(1 << j for j, f in enumerate(found) if f >> i & 1) for i in range(N + 1)
    ]


F = functions()


@cache
def gate(v, w):
    return F[v] & F[w] & ~F[v & w]


@cache
def missing(v, block):
    return F[v] & ~F[v & ~block]


@cache
def link(v, w, block):
    assert v & w == block
    cost = gate(v, N ^ w)
    assert cost == missing(v, block) & ~missing(w, block)
    return cost


def route_checks():
    count = 0
    for v, w in product(range(N + 1), repeat=2):
        if v & w:
            link(v, w, v & w)
            count += 1
    print("Ordered links (6) with nonempty intersection:", count)


def check_walk(blocks, left, right, label, tally):
    # Each vertex carries a tuple of pairwise disjoint, nonempty blocks.
    length = len(blocks) - 1
    row = [sum(b) for b in blocks]
    assert not ((row[0] ^ left) & (row[-1] ^ right))
    lives = []
    for a, groups in enumerate(blocks):
        assert all(x and x & (sum(groups) - x) == 0 for x in groups)
        for d in groups:
            if a and d in blocks[a - 1]:
                continue
            b = a
            while b < length and d in blocks[b + 1]:
                b += 1
            first, last = bool(a or d == left), bool(b < length or d == right)
            assert first or last
            lives.append((d, a, b, first, last))

    r = Counter()
    for d, a, b, first, last in lives:
        if first and last:
            r[a] += 1
            r[b + 1] += 1
    ordinary = [j for j in range(1, length + 1) if not r[j]]

    for t, root in enumerate(row):
        # Cancel each ordinary term separately against its departing move.
        remaining = F[root]
        paid = []
        used = []
        gates = []
        necessary = 0
        for d, a, b, first, last in lives:
            if a <= t <= b:
                pos = t if first and last else (a if first else b)
                high = row[pos]
                paid.append((high, high ^ d))
                cost = missing(high, d)
                if not (first and last):
                    j = a if first else b + 1
                    if j in ordinary:
                        rebate = gate(row[j - 1], row[j])
                        assert not (rebate & ~cost)
                        cost ^= rebate
                        used.append(j)
                remaining &= ~cost

            if first and last:
                # Orient each subinterval toward t to test the reverse
                # chain of missing faces. Even allow a different choice
                # of direct or endpoint bound for every bit and segment.
                middle = min(b, max(a, t))
                for start in (a, b):
                    if start == middle:
                        continue
                    sign = 1 if start < middle else -1
                    direct = 0
                    for j in range(start, middle, sign):
                        v, w = row[j], row[j + sign]
                        z = (v | w) ^ d
                        gates.append(tuple(sorted((v, z))))
                        direct |= gate(v, z)
                    v, w = row[start], row[middle]
                    endpoints = missing(v, d) & ~missing(w, d)
                    necessary |= direct & endpoints
                    if v & w == d:
                        assert link(v, w, d) == endpoints
                        tally["direct alternative"] += 1

        assert sorted(used) == ordinary
        assert not (remaining & ~necessary)
        assert len(paid) == len(blocks[t]) and any(v == root for v, w in paid)
        assert all(
            sum(bool((v ^ w) & i) for v, w in paid) == bool(i & root)
            for i in singles(N)
        )
        highs = {v for v, w in paid} | {N ^ w for v, w in paid}
        # The logical inequality also works without a consistent cut.
        colored = all(
            (N ^ v) not in highs and v.bit_count() >= 2 and v != N for v in highs
        )
        tally[label] += 1
        tally["cut compatible"] += colored
        tally["repeated gate"] += len(set(gates)) < len(gates)
        tally["positive excess"] += bool(remaining)
        tally["two simultaneous charges"] += any(
            r[j] == 2 for j in range(1, length + 1)
        )


def all_walks():
    tally = Counter()

    def visit(blocks, remaining, label):
        first, last = blocks[0], blocks[-1]
        for left, right in product((0, *first), (0, *last)):
            if not ((sum(first) ^ left) & (sum(last) ^ right)):
                check_walk(blocks, left, right, label, tally)
        if remaining:
            for old in last:
                for size in [1] if label == "single" else [1, 2]:
                    for new in subsets(N ^ sum(last), size):
                        visit(
                            blocks + [tuple(d for d in last if d != old) + (new,)],
                            remaining - 1,
                            label,
                        )

    visit([(1, 2, 4)], 4, "single")
    visit([(3, 4)], 3, "groups")
    print("Walk tests over all endpoint marks and times")
    for label, total in sorted(tally.items()):
        print(label, total)
        assert total


def check_paths():
    # A mixed-size example. The root is 0123 and 4,5 are exterior.
    # Pay separately for the four original directions at 0123.
    # Use both a split and a later return, sharing the first steps.
    root = 15
    walks = [
        (15, 31, 62, 47, 19),
        (15, 31, 62, 47, 44),
    ]
    # Each terminal meets the root but the two terminals are disjoint.
    assert not (walks[0][-1] & walks[1][-1])
    assert all(w[-1] & root for w in walks)
    union = set()
    count = 0
    for walk in walks:
        assert walk[0] == root
        edges = set()
        for j in range(1, len(walk)):
            v, w = walk[j - 1 : j + 1]
            face = v
            for i in singles(v & ~w):
                a = j - 1
                while a and walk[a - 1] & i:
                    a -= 1
                for b in range(a + 1, j):
                    x, y = walk[b - 1 : b + 1]
                    edges.add(tuple(sorted((y, (x | y) ^ i))))
                if face != v:
                    edges.add(tuple(sorted((face, v ^ i))))
                face ^= i
            assert face == v & w
        bad = F[root] & ~F[walk[-1]]
        for i in singles(root):
            bad &= ~missing(root, i)
        assert bad
        surviving = F[root]
        for i in singles(root):
            surviving &= ~missing(root, i)
        for v, w in edges:
            bad &= ~gate(v, w)
            surviving &= ~gate(v, w)
        assert not bad and surviving
        print("Positive excess surviving this branch alone:", surviving.bit_count())
        count += len(edges)
        union.update(edges)
    assert count > len(union)
    residual = F[root]
    for i in singles(root):
        residual &= ~missing(root, i)
    for v, w in union:
        residual &= ~gate(v, w)
    assert not residual
    print("Shared path gates before and after merging:", count, len(union))


if __name__ == "__main__":
    print("Increasing self-dual functions:", F[N].bit_count())
    route_checks()
    check_paths()
    all_walks()

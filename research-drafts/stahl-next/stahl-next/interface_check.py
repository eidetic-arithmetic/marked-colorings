"""Exact checks on the 3-subsets of six points.

Test all colorings up to global reversal and all increasing self-dual
bits. The latter are represented by simultaneous truth tables.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from exchange_payments import F, N, gate, missing, singles, subsets

vertices = tuple(subsets(N, 3))


def edge(x, y):
    return min(x, y), max(x, y)


def opposite(e):
    x, y = e
    return edge(N ^ x, N ^ y)


edges = tuple((x, y) for x, y in combinations(vertices, 2) if (x & y).bit_count() == 2)
idx = {e: i for i, e in enumerate(edges)}
neighbors = {x: {y for y in vertices if edge(x, y) in idx} for x in vertices}
third = {e: neighbors[e[0]] & neighbors[e[1]] for e in edges}
assert len(edges) == 90 and all(len(row) == 4 for row in third.values())


def cuts():
    base = [v for v in vertices if v < N ^ v]
    for marks in product([0, 1], repeat=len(base) - 1):
        yield frozenset(
            (N ^ v if b else v) for v, b in zip(base, (0, *marks), strict=True)
        )


def boundary(h):
    return {(x, y) for x, y in edges if (x in h) != (y in h)}


def bits(edgeset):
    return sum(1 << idx[e] for e in edgeset)


signs = list(cuts())
payments = [bits(boundary(h)) for h in signs]


def component(start, adj):
    todo = [start]
    seen = set(todo)
    while todo:
        for y in adj[todo.pop()]:
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def interface(h):
    cross = boundary(h)
    adj = {}
    for e in cross:
        x, y = e
        adj[e] = {a for z in third[e] for a in (edge(x, z), edge(y, z)) if a in cross}
        assert len(adj[e]) == 4
    left = set(cross)
    central = []
    while left:
        part = component(next(iter(left)), adj)
        left -= part
        if {opposite(e) for e in part} == part:
            central.append(part)
    assert len(central) == 1
    gamma = central[0]
    assert bits(gamma) in payments
    seed = next(x for e in gamma for x in e if x in h)
    H = component(seed, {x: neighbors[x] & h for x in h})
    L = {N ^ x for x in H}
    assert {e for e in cross if set(e) & H and set(e) & L} == gamma
    return gamma, adj, H, L


@cache
def common_at(x):
    result = F[x]
    for i in singles(x):
        result &= F[x ^ i]
    return result


@cache
def conservation(x, t):
    meet = x & t
    if meet.bit_count() == 1:
        return missing(x, meet) ^ missing(t, meet)
    i, j = singles(meet)
    a, b = missing(x, i), missing(x, j)
    c, d = missing(t, i), missing(t, j)
    plus = (a & ~b) ^ (c & ~d)
    minus = (b & ~a) ^ (d & ~c)
    assert not (plus & minus)
    # Compare against the two split errors in (7).
    both = F[x] & F[t]
    assert not (both & ~(a | d)) and not (both & ~(b | c))
    err1 = ((a | d) & ~both) | (a & d)
    err2 = ((b | c) & ~both) | (b & c)
    assert not ((plus | minus) & ~(err1 | err2))
    return plus | minus


def check_transport(h, gamma, H):
    common = 0
    for x, y in gamma:
        common |= common_at(x if x in H else y)
    mixed = two = central_two = linear = central_implications = split = 0
    for x in H:
        for t in h:
            d = (x & t).bit_count()
            z = N ^ t
            if d == 1:
                mixed |= gate(x, z)
                linear |= conservation(x, t)
            if d == 2:
                fail = 0
                for y in neighbors[x] & neighbors[z]:
                    fail |= gate(x, y)
                    if y in h:
                        fail |= gate(y, z)
                two |= fail
                if t in H:
                    central_two |= fail
                    linear |= conservation(x, t)
                    # Check just the two first-step implications of Central-Cliques.
                    for y in neighbors[x] & neighbors[z]:
                        fail_here = (F[x] & F[z] & ~F[y]) | gate(x, y)
                        i = x & ~y
                        j = x & t & ~i
                        g = (F[x] | F[t]) & ~(F[x ^ i] | F[t ^ j])
                        assert not (fail_here & ~g)
                        split |= g
                        central_implications |= fail_here
    assert not (common & ~split)
    assert not (common & ~central_implications)
    assert not (common & ~(mixed | central_two))
    assert not (common & ~two)
    assert not (common & ~linear)
    return common.bit_count()


@cache
def saturated(f):
    return {a for a in subsets(N, 2) if all(x in f for x in vertices if a & x == a)}


def binary_test(h, gamma, H):
    equations = []
    for x, t in combinations(h, 2):
        if (x & t).bit_count() == 2 and (x in H or t in H):
            i, j = singles(x & t)
            equations.append({x ^ i, x ^ j, t ^ i, t ^ j})
    ends = {x for e in gamma for x in e if x in H}
    count = 0
    for f in signs:
        for active in (f, frozenset(vertices) - f):
            sites = saturated(active)
            if any(all((x ^ i) in sites for i in singles(x)) for x in ends):
                assert any(len(sites & v) % 2 for v in equations)
                count += 1
    return count


def triangle_test(h, gamma, adj):
    # M has diagonal -1 and off-diagonal 1/2 at m=3.
    weight = Counter()
    for x, y in gamma:
        weight[x, y] -= 2
        for z in third[x, y]:
            weight[edge(x, z)] += 1
            weight[edge(y, z)] += 1
    assert all(0 <= w <= 8 and w % 2 == 0 for w in weight.values())
    group = [bits([e for e in edges if weight[e] == 2 * j]) for j in range(1, 5)]

    def cost(mask):
        return sum(i * (mask & g).bit_count() for i, g in enumerate(group, 1))

    assert cost(bits(boundary(h))) == len(gamma)
    for i in singles(N):
        assert cost(bits([e for e in edges if (e[0] ^ e[1]) & i])) == len(gamma)
    triangles = [(1 << idx[e]) | (1 << idx[g]) for e in gamma for g in adj[e] if e < g]
    gam = bits(gamma)
    minimum = min(cost(row) for row in payments)
    for row in payments:
        B = gam & ~row
        boundary_size = sum((B & e).bit_count() == 1 for e in triangles)
        assert cost(row) - len(gamma) == boundary_size - B.bit_count()
    return minimum == len(gamma)


if __name__ == "__main__":
    print("Increasing self-dual bits:", F[N].bit_count())
    total = reversed_total = binary = uniform = 0
    sizes = Counter()
    for h in signs:
        gamma, adj, H, L = interface(h)
        sizes[len(gamma)] += 1
        total += check_transport(h, gamma, H)
        reversed_total += check_transport(frozenset(vertices) - h, gamma, L)
        binary += binary_test(h, gamma, H)
        uniform += triangle_test(h, gamma, adj)
    print("Central interface sizes:", sorted(sizes.items()))
    print("Tests with a common name:", total)
    print("Tests with a common name after reversal:", reversed_total)
    print("Saturated tests with a common name:", binary)
    print("Uniform triangle prices attaining one:", uniform, "out of", len(signs))

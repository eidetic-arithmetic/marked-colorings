"""Rigid mixed lists and the common survivors of double choices. See Fifty-Seven.md."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

PAIRS = [m for m in range(64) if m.bit_count() == 2]
BLOCKS = [(i, j, k) for i, j, k in combinations(range(15), 3)
          if PAIRS[i] | PAIRS[j] | PAIRS[k] == 63]
CUBE = [(e, x) for e in range(6) for x in range(64) if not (x >> e & 1)]
LAYER = [(5, x) for x in range(32) if x.bit_count() == 2]
M = [(2*i, 2*i+1) for i in range(6)]


def signature(e, x):
    def sign(m):
        return (-1)**((x & m).bit_count())
    return ([0 if p >> e & 1 else sign(p) for p in PAIRS]
            + [sign(63 ^ p) if p >> e & 1 else 0 for p in PAIRS])


def price(sites):
    v = [sum(col) for col in zip(*(signature(*s) for s in sites))]
    w, q = sum(map(abs, v[:15])), v[15:]
    s = sum(max(abs(q[j]+q[k])-q[i], abs(q[j]-q[k])+q[i]) for i, j, k in BLOCKS)
    return 3*w+s, w, s


def extras():
    # Try all multisets. Store a complete list of extensions at fixed layer.
    short = []
    total = 0
    for x, y in combinations_with_replacement(CUBE, 2):
        total += 1
        if x[0] == y[0] == 5:
            continue
        p, w, s = price(LAYER + [x, y])
        if p <= 78:
            assert (p, w, s) == (60, 8, 36)
            assert x[0] == y[0] != 5
            assert all((x[1] ^ y[1]) & (1 << 5 | 1 << i) in (1 << 5, 1 << i)
                       for i in range(5) if i != x[0])
            short.append((x, y))
    first = [(x[1], y[1]) for x, y in short if x[0] == 0]
    assert first == [(0, 30), (0, 32), (30, 62), (32, 62)]
    assert total == 18528 and len(short) == 20
    return short


def partitions(coords):
    if not coords:
        yield []
        return
    for i in range(1, len(coords)):
        for rest in partitions(coords[1:i]+coords[i+1:]):
            yield [(coords[0], coords[i])]+rest


def switches(blocks, bits):
    return [(2*a+d, 2*b+(1 ^ d ^ s))
            for (a, b), s in zip(blocks, bits) for d in (0, 1)]


def retained(s, matching):
    return all(not (s >> i & s >> j & 1) for i, j in matching)


def omission(s, matching):
    i, = [i for i, (x, y) in enumerate(matching) if not (s >> x & 1 or s >> y & 1)]
    return i


def images(matching, main, short):
    # Match the layer to a specified main omission. All axis permutations
    # among the other five preserve our complete set of allowable pairs.
    coords = [j for j in range(6) if j != main] + [main]
    for flips in range(32):
        def site(e, x):
            return sum(1 << matching[coords[j]][(x ^ flips) >> j & 1]
                       for j in range(6) if j != e)
        # Both orientations of the last coordinate occur in short already.
        layer = {site(*s) for s in LAYER}
        for x, y in short:
            yield layer | {site(*x), site(*y)}


def common(here, matching, short):
    # At least one of three survivors omits the new main edge.
    candidates = {omission(s, matching) for s in here}
    assert len(candidates) >= 2
    compatible = [sites for i in candidates for sites in images(matching, i, short)
                  if {s for s in sites if retained(s, M)} == here]
    assert len(compatible) == 2
    return set.intersection(*compatible)


def check():
    short = extras()
    assert len(BLOCKS) == 15
    # Directly test every cheap pair, including all signs and ordinary axes.
    histogram = Counter()
    for x, y in short:
        sites = {sum(1 << M[j][z >> j & 1] for j in range(6) if j != i)
                 for i, z in LAYER + [x, y]}
        assert len(sites) == 12
        forced = set(sites)
        used = 0
        for blocks in partitions(list(range(6))):
            rows = []
            for bits in product((0, 1), repeat=3):
                matching = switches(blocks, bits)
                here = {s for s in sites if retained(s, matching)}
                rows.append((matching, here))
            costs = [len(a)+len(b) for (_, a), (_, b) in zip(rows, reversed(rows))]
            for i, (matching, here) in enumerate(rows):
                if costs[i] == min(costs) and len(here) == 3:
                    forced.update(common(here, matching, short))
                    used += 1
        assert used == 24 and len(forced) > 56
        histogram[len(forced)] += 1
    assert histogram == {108: 10, 120: 10}
    print("Mixed lists:", len(short), "forced distinct sites:", dict(histogram))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()

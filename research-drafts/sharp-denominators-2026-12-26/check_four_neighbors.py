"""Finite checks on the five bins and response vectors in Theorem 29."""

from itertools import combinations, product
from random import Random


def five_bins():
    points = set(range(5))
    pairs = list(map(set, combinations(points, 2)))
    stars = [[s for s in pairs if i in s] for i in range(5)]
    largest = [list(f) for f in combinations(pairs, 4)
               if all(a & b for a, b in combinations(f, 2))]
    assert len(largest) == 5 and all(f in stars for f in largest)
    for s in pairs:
        rest = set.union(*(u for u in pairs if u.isdisjoint(s)))
        assert rest == points-s
    triples = [points-s for s in pairs]
    cases = 0
    for t, u in product(triples, repeat=2):
        for i in t & u:
            def spills(v):
                return [{a, b} for a in v-{i} for b in points-v]
            assert any(a.isdisjoint(b) for a, b in product(spills(t), spills(u)))
            cases += 1
    print(cases, "choices of two triples and the common bin")


def ranks(d):
    """Rank modulo two suffices to witness full rational rank."""
    w = 1 << (d+1)
    mask = (1 << w)-1
    n = (d+1)*w

    def output(x):
        f = x
        for j in range(d):
            step = 1 << j
            y = ((x >> step) | (x << (w-step))) & mask
            z = mask ^ (x | y)
            assert (z & x) == (z & y) == 0 and (z | x | y) == mask
            f |= z << (w*(j+1))
            x = z
        return f

    base = output(0)
    assert output(mask) ^ base == (1 << n)-1
    rng = Random(1042+d)
    pivots = {}
    for _ in range(100*n):
        vector = output(rng.getrandbits(w)) ^ base
        while vector:
            j = vector.bit_length()-1
            if j not in pivots:
                pivots[j] = vector
                break
            vector ^= pivots[j]
        if len(pivots) == n:
            break
    assert len(pivots) == n
    print("depth", d, "width", w, "rank", len(pivots))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    five_bins()
    for depth in range(1, 8):
        ranks(depth)

"""Prescribed pairs, triples and quadruples on twelve points. See no-surplus.md."""
from functools import cache
from itertools import combinations, permutations

# Keys count pairs, triples and quadruples. Values give arbitrary extra sites.
LIMITS = {
    (0, 0, 0): 24, (0, 0, 1): 22, (0, 0, 2): 18, (0, 0, 3): 15, (0, 0, 4): 10,
    (0, 1, 0): 20, (0, 1, 1): 17, (0, 1, 2): 12, (0, 1, 3): 8,
    (0, 2, 0): 13, (0, 2, 1): 9, (0, 2, 2): 7, (0, 3, 0): 7,
    (1, 0, 0): 15, (1, 0, 1): 13, (1, 0, 2): 9, (1, 0, 3): 5,
    (1, 1, 0): 10, (1, 1, 1): 7,
}


def matchings(points):
    if not points:
        yield ()
        return
    u, *rest = points
    for i, v in enumerate(rest):
        for tail in matchings(rest[:i]+rest[i+1:]):
            yield ((u, v),)+tail


@cache
def tables():
    """Bit sets of matchings that hit each trace and retain each site."""
    pairs = {e: 0 for e in combinations(range(12), 2)}
    for i, M in enumerate(matchings(range(12))):
        for e in M:
            pairs[e] |= 1 << i
    assert i+1 == 10395
    full = (1 << (i+1))-1
    hits, retained = {}, []
    for k in range(2, 6):
        for s in combinations(range(12), k):
            mask = 0
            for e in combinations(s, 2):
                mask |= pairs[e]
            if k == 5:
                retained.append(full ^ mask)
            else:
                hits[sum(1 << v for v in s)] = mask
    return full, hits, retained


def next_rows(H, k, cell=0):
    """H gives point counts by membership pattern. Split each cell."""
    if cell == len(H):
        if k == 0:
            yield ()
        return
    for i in range(min(H[cell], k)+1):
        for rest in next_rows(H, k-i, cell+1):
            yield (H[cell]-i, i)+rest


@cache
def relabelings(sizes):
    t = len(sizes)
    return [tuple(sum(((i >> bit) & 1) << j for j, bit in enumerate(p))
                  for i in range(1 << t))
            for p in permutations(range(t))
            if all(sizes[-1-j] == sizes[-1-b] for j, b in enumerate(p))]


@cache
def states(sizes):
    if not sizes:
        return {(12,)}
    return {min(tuple(H[i] for i in p) for p in relabelings(sizes))
            for G in states(sizes[:-1]) for H in next_rows(G, sizes[-1])}


def check(key):
    p, t, q = key
    sizes = (2,)*p+(3,)*t+(4,)*q
    full, hits, retained = tables()
    bound = 1000
    for H in states(sizes):
        columns = [i for i, count in enumerate(H) for _ in range(count)]
        assert len(columns) == 12
        pool = full
        for j, k in enumerate(reversed(sizes)):
            s = sum(1 << v for v, pattern in enumerate(columns) if pattern >> j & 1)
            assert s.bit_count() == k
            pool &= hits[s]
        assert pool
        peak = max((pool & f).bit_count() for f in retained)
        bound = min(bound, (6*pool.bit_count()-1)//peak)
    return len(states(sizes)), bound


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    for key, limit in LIMITS.items():
        n, bound = check(key)
        assert bound == limit
        print('pair, triple, quadruple', key, 'cases', n, 'arbitrary sites', bound)


if __name__ == '__main__':
    verify()

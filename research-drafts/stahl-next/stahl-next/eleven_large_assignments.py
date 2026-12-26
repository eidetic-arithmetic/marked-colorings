"""Fixed-edge matching certificate for the eleven-point profile."""
from itertools import combinations


P = frozenset(range(11))
DOUBLE = 0
ROWS = (frozenset((0, 1, 2, 3)), frozenset((0, 4, 5, 6)), frozenset((7, 8, 9, 10)))


def matchings(points):
    if not points:
        yield ()
        return
    a, *remaining = points
    for i, b in enumerate(remaining):
        for suffix in matchings(remaining[:i] + remaining[i+1:]):
            yield ((a, b),) + suffix


def verify():
    """Any two additional sites can be hit with the prescribed d--z edge."""
    results = []
    for y, z in ((1, 2), (1, 4), (1, 7), (7, 1), (7, 8)):
        fixed = (DOUBLE, z)
        pool = []
        for matching in matchings(sorted(P - {y, DOUBLE, z})):
            matching = (fixed,) + matching
            if all(any(a in row and b in row for a, b in matching) for row in ROWS):
                pool.append(matching)
        minimum = min(sum(any(a in site and b in site for a, b in matching) for matching in pool)
                      for site in map(frozenset, combinations(sorted(P - {y}), 5)))
        assert 2 * minimum > len(pool)
        results.append((len(pool), minimum))
        print(y, z, len(pool), minimum)
    assert results == [(45, 33), (15, 9), (9, 5), (27, 19), (9, 5)]


def verify_six_vertices():
    """Exclude the case of two active colors on the complete graph."""
    edges = list(combinations(range(6), 2))
    all_edges = (1 << len(edges)) - 1
    incident = [sum(1 << i for i, edge in enumerate(edges) if v in edge) for v in range(6)]
    outside = [sum(1 << i for i, (a, b) in enumerate(edges)
                   if not (1 << a | 1 << b) & mask) for mask in range(1 << 6)]
    neighbors = [0] * (1 << len(edges))
    for i, (a, b) in enumerate(edges):
        neighbors[1 << i] = 1 << a | 1 << b
    for mask in range(1, len(neighbors)):
        edge = mask & -mask
        if mask != edge:
            neighbors[mask] = neighbors[edge] | neighbors[mask ^ edge]

    def allowed(mask):
        for v in range(6):
            at_v = mask & incident[v]
            if not 2 <= at_v.bit_count() <= 4:
                return False
            if (mask & outside[neighbors[at_v] | (1 << v)]).bit_count() > 1:
                return False
        return True

    for singleton in (0, 1):
        remaining = all_edges ^ singleton
        choices = [red for red in range(all_edges + 1)
                   if not red & singleton and allowed(red) and allowed(remaining ^ red)]
        assert not choices
        print("Optional singleton color:", bool(singleton), "solutions:", len(choices))


def joint_spectrum(j, r, ordinary_count, exceptional=False):
    """Combine the selected-class price caps with every joint projection bill."""
    from functools import cache

    from distinct_leaf_centers import five_unit_profiles
    from exterior_spectrum import sizes

    assert r <= 2 and j >= 6
    # All caps below are sorted from smallest to largest. The upper
    # spectral sizes are sorted in the same order by decreasing d.
    largest = (936, 731, 558, 413)
    below = (799,) + (853,) * ({6: 3, 7: 2, 8: int(bool(r))}.get(j, 0))
    initial = below + (936,) * (j - len(below))
    failures = min(4, 10 - j) if j <= 8 else 0
    caps = (initial,) + tuple((lower,) * failures + (upper,) * (j - failures)
                              for upper, lower in zip(largest[1:], (671, 516, 389)))
    spectral = [sizes(d) for d in range(71)]
    assert all(all(a >= b for a, b in zip(x, y)) for x, y in zip(spectral, spectral[1:]))
    for_positions = [[tuple(max(0, cap[p] - s) for cap, s in zip(caps, spectral[d]))
                      for d in range(71)] for p in range(j)]
    actual = set()
    for small, surplus, ordinary, marked, rooms in five_unit_profiles():
        if (small, surplus, len(ordinary)) != (j, r, ordinary_count):
            continue
        long = sum(code in (2, 4, 5, 6) for group in ordinary + marked for code in group)
        room = tuple(min(b for deleted, b in rooms if len(deleted) == i) for i in range(r + 1))
        actual.add((room, long))
    profiles = [(bs, long) for bs, long in actual if not any(
        other_long >= long and all(y >= x for x, y in zip(bs, other)) and (bs, long) != (other, other_long)
        for other, other_long in actual
    )]
    maximum = -1

    @cache
    def search(p, cap_d, bs):
        if p == j:
            return 0
        best = -1000
        pc = for_positions[p]
        for d in range(cap_d, -1, -1):
            if (j - p) * d <= best:
                break
            rest = tuple(b - a for b, a in zip(bs, pc[d]))
            if min(rest) >= 0:
                best = max(best, d + search(p + 1, d, rest))
        return best

    for bs, long in profiles:
        maximum = max(maximum, (1 + exceptional) * long + search(0, 70, bs))
    print((j, r, ordinary_count), len(profiles), maximum, flush=True)
    return maximum


if __name__ == '__main__':
    import sys
    if not __debug__:
        raise RuntimeError('Enable assertions')
    if sys.argv[1:] == ['--spectrum']:
        assert joint_spectrum(6, 2, 0) == 85
        assert joint_spectrum(6, 2, 1) == 81
    else:
        assert not sys.argv[1:]
        verify()
        verify_six_vertices()

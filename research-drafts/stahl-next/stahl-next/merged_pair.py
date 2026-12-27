"""Local checks for Merged-Pair.md. Python 3.10+, with assertions."""

from itertools import combinations


def subsets(n, k):
    return [sum(1 << i for i in c) for c in combinations(range(n), k)]


def model_counts():
    # The five-set is symmetric, so use its first available points for
    # each fixed trace in the six-set.
    U = 63
    triples = subsets(6, 3)
    first = [t for t in triples if t < (U ^ t)]
    assert len(first) == 10
    counts = [0, 0, 0]
    for code in range(1024):
        chosen = {t ^ (U if code >> i & 1 else 0) for i, t in enumerate(first)}
        majority = any(all(t & (1 << i) == 0 for t in chosen) for i in range(6))
        model = [s for s in subsets(11, 5)
                 if (s & U).bit_count() >= 4 or s & U in chosen]
        assert len(model) == 181
        for size in (4, 5):
            for t in range(64):
                i = t.bit_count()
                if i > 3 or t in chosen:
                    continue
                s = t | (((1 << (size - i)) - 1) << 6)
                witnesses = [p for p in model if not p & s]
                counts[size - 4] += 1
                if len(witnesses) < 3:
                    assert (size, i, len(witnesses)) == (5, 2, 2)
                    assert not majority
                    assert all((p & U).bit_count() == 4 for p in witnesses)
                    counts[2] += 1
    print('four-traces, five-traces, exceptions:', *counts)


def connectivity():
    points, pairs = subsets(5, 1), subsets(5, 2)
    vertices = set(points + pairs)
    count = 0
    for size in range(3):
        for removed in combinations(vertices, size):
            live = vertices.difference(removed)
            reached = {min(live)}
            while True:
                more = {v for v in live if any(not v & w and
                        v.bit_count() != w.bit_count() for w in reached)}
                if more <= reached:
                    break
                reached.update(more)
            assert reached == live
            count += 1
    assert all(sum(not x & y for y in pairs) == 3 for x in pairs)
    print('connected residual graphs:', count)


if __name__ == '__main__':
    model_counts()
    connectivity()

"""Integer replay of the signed word construction. Python standard library."""

from collections import Counter
from math import comb


def spin(x, n):
    """Shift one place, negating the letter moved to the end."""
    return (x >> 1) | ((1 ^ (x & 1)) << (n - 1))


def guessed_parity(x, m):
    lo, hi = 1, m
    while lo < hi:
        j = (lo + hi) // 2
        if ((x >> j) ^ x) & 1:
            hi = j
        else:
            lo = j + 1
    return (m * (x & 1) + m - lo) & 1


def geodesic_counts(m):
    """Symmetrize the parity-avoiding law over both orientations."""
    counts = [0] * (1 << m)
    for x in range(1 << m):
        if (x.bit_count() & 1) == guessed_parity(x, m):
            continue
        y = x
        for _ in range(2 * m):
            counts[y] += 2
            counts[int(f"{y:0{m}b}"[::-1], 2)] += 2
            y = spin(y, m)
    assert sum(counts) == (4 * m) << m
    for x, c in enumerate(counts):
        assert counts[spin(x, m)] == c
        if c:
            assert (x ^ spin(x, m)).bit_count() >= 3
    return counts


def walsh(v):
    out = v.copy()
    d = 1
    while d < len(out):
        for a in range(0, len(out), 2 * d):
            for i in range(a, a + d):
                out[i], out[i + d] = out[i] + out[i + d], out[i] - out[i + d]
        d += d
    return out


def check(m):
    p = geodesic_counts(m)
    nu = m - 2 - (m - 1).bit_length()
    n = 2 * m - 1
    small, big = (1 << (m - 1)) - 1, (1 << m) - 1
    correction = [2 * p[x] - p[x & small] - p[(x & small) + small + 1]
                  for x in range(1 << m)]
    weights = []
    hist = Counter()
    projected = Counter()
    for x in range(1 << n):
        w = x | (x << n)
        c = 8 * m + sum(correction[(w >> j) & big] for j in range(n))
        weights.append(c)
        hist[x.bit_count()] += c
        projected[x & big] += c
    assert all(hist[j] == 8 * m * comb(n, j) for j in range(n + 1))
    assert all(projected[x] == p[x] << (1 + n - m) for x in range(1 << m))
    for group in [p, weights]:
        assert all(not c or not i or i.bit_count() > nu
                   for i, c in enumerate(walsh(group)))
    # Compare the moments of all support masks after doubling the indices.
    moments = walsh(weights)
    for x in range(1, 1 << n):
        if not moments[x]:
            continue
        orbit = (x << n) | x
        assert any((orbit >> j) & ((1 << n) - 1) <= big for j in range(n))
    print(m, nu, len(weights), sum(c < 0 for c in weights))


if __name__ == "__main__":
    for rank in range(4, 10):
        check(rank)

"""Reconstruct a family of signed geodesics and add the common-name rows."""

from collections import Counter


def points(mask):
    while mask:
        v = mask & -mask
        yield v
        mask ^= v


def direct_alpha(rows):
    """Exact weighted independence with disjointness as adjacency."""
    best = 0

    def visit(available, total):
        nonlocal best
        best = max(best, total)
        if total + sum(rows[x] for x in available) <= best:
            return
        x, *tail = available
        visit([y for y in tail if x & y], total + rows[x])
        visit(tail, total)

    visit(sorted(rows, key=rows.get, reverse=True), 0)
    return best


def build(m):
    full = (1 << (2 * m)) - 1
    p, z, w = 1, 1 << (2 * m - 2), 1 << (2 * m - 1)
    first = (1 << m) - 1

    def high(x):
        assert x.bit_count() == m
        if x & (z | w) == z:
            return False
        if x & (z | w) == w:
            return True
        return bool(x & p)

    rows = Counter()
    paid = Counter()
    R = 0
    X = first
    for u in range(2, m):
        x = 1 << u
        y = 1 << (m + u - 2)
        Y = X ^ x ^ y
        L = X ^ x ^ z
        assert not high(L) and high(Y) and high(X)
        for i in points(X & Y):
            Z = X ^ y ^ i
            path = [L, Y, Z]
            # The smallest bit is p, the largest is w.
            for a, b in zip(points(Z & L), points(full ^ (Z | L)), strict=True):
                path.append(path[-1] ^ a ^ b)
            assert len(path) == m + 1 and path[-1] == full ^ L
            changes = 0
            for A, B in zip(path, path[1:]):
                assert (A ^ B).bit_count() == 2
                for t in points(A ^ B):
                    paid[t] += 2
                if high(A) != high(B):
                    changes += 1
                    rows[A & B] += 1
                    rows[full ^ (A | B)] += 1
                else:
                    if not high(A):
                        A, B = full ^ A, full ^ B
                    rows[full ^ A] += 1
                    rows[full ^ B] += 1
                    rows[A & B] += 2
            assert changes == 3
            assert path[1:3] == [Y, Z] and Y & Z == Y ^ i
            R += 2
        X = Y
    assert (X & first).bit_count() == 2 and R == 2 * (m - 2) * (m - 1)
    for i in points(first):
        rows[first ^ i] += 1
    rows[full ^ first] += m - 1
    load = (m - 2) * R + m - 1
    assert all(t.bit_count() == m - 1 or not high(t) for t in rows)
    assert sum(rows.values()) == 2 * load + R + 1
    for i in points(full):
        assert paid[i] == R
        assert sum(v for t, v in rows.items() if t & i) == load
    if m == 4:
        assert direct_alpha(rows) == load
    return len(rows), R + 1, load


if __name__ == "__main__":
    for k in range(3, 51):
        support, d, a = build(k + 1)
        assert a - (k - 1) * d == 1
        if k in (3, 10, 50):
            print("rank", k, "row support", support, "defect", d, "load", a)

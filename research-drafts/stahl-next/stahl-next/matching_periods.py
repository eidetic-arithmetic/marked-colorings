"""Check the signed majority calculation in Matching-Periods.md."""

from math import comb, gcd


def check(k):
    m = k + 1
    a = (m + 1) & -(m + 1)
    n = comb(2 * m - 1, m - 1)
    if a == m + 1:
        assert n % a == a // 2
        return 2
    assert n % (m + 1) == 0
    block = 2 * a - 1
    assert block <= k
    D = 1
    for r in range(a, block + 1):
        t = m - r
        t //= t & -t
        D *= t // gcd(t, D)
    assert D % 2 == 1
    weights = []
    for r in range(a, block + 1):
        b = (-1) ** (r - a) * comb(r - 1, a - 1)
        w, rem = divmod(D * b, m - r)
        assert not rem
        weights.append((r, w))
    # Evaluate at the k-subsets, then sum by deleting one point.
    x = [sum(w * comb(i, r) for r, w in weights)
         for i in range(block + 1)]
    f = [(m - i) * x[i] + (i * x[i - 1] if i else 0)
         for i in range(block + 1)]
    assert all(t == D * (i >= a) for i, t in enumerate(f))
    assert all(f[i] + f[block - i] - 2 * ((D - 1) // 2) == 1
               for i in range(block + 1))
    return 1


if __name__ == "__main__":
    doubled = [k for k in range(1, 257) if check(k) == 2]
    print("Checked ranks 1 through 256. Doubled periods at", doubled)

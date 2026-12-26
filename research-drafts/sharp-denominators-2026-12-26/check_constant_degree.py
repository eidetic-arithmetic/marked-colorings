"""Test the signed masks and the graph of batches for Theorem 28."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt


def check(m):
    # Planes are cosets of the span of the first two coordinate vectors.
    groups = []
    for base in range(4, m-18, 20):
        for j in range(4):
            groups.append([base + 4*j + k for k in range(4)] + [base + 16 + j])
    order = sum(groups, [])
    assert len(order) == len(set(order)) and all(1 <= i <= m for i in order)
    places = {v: j for g in groups for j, v in enumerate(g)}
    order.extend(i for i in range(1, m+1) if i not in places)
    p = [places.get(i, 0) for i in order]
    u = [1 if j < 3 else -1 for j in p]
    bits = (1, -1)
    tau = F(1, 100)
    alpha = tau * (1-F(3, m))
    eta = tau * (F(1, m*m) + (1-F(2, m))**2)
    mass = 3 - 2*tau - F(25, 9)

    def signs(values):
        for j in range(0, 5*len(groups), 5):
            assert abs(sum(values[j:j+5])) < 5
        return values

    walsh = [signs([s*(-1)**((r & i).bit_count()) for s, i in zip(u, order)])
             for r in order]
    single = [signs([s*(-1 if r == i else 1) for s, i in zip(u, order)])
              for r in order]
    filler = []
    for s, a, b in product(bits, range(5), range(5)):
        def flipped(j):
            return signs([-s if v == j else s for v in p])
        filler.append((F(1, 18), flipped(a), flipped(b)))
    for s, t in product(bits, repeat=2):
        w = (mass - alpha*(s+t) - eta*s*t)/4
        assert w > 0
        filler.append((w, signs([s*v for v in u]), signs([t*v for v in u])))
    assert sum(w for w, _, _ in filler) == 3 - 2*tau

    # Check both signs at the uniform solution, then a nonzero
    # perturbation of each array with zero line sums.
    def readings(matrix):
        return [Counter(row[k] for row in matrix) for k in range(m)]
    wh, si = readings(walsh), readings(single)
    scaled = [(int(w*3600*m*m), a, b) for w, a, b in filler]
    assert all(n == w*3600*m*m for (n, _, _), (w, _, _) in zip(scaled, filler))
    for i, l in product(range(m), repeat=2):
        for e in bits:
            count = 36*(wh[i][e]*wh[l][e]+si[i][e]*si[l][e])
            count += sum(n for n, a, b in scaled if a[i] == e == b[l])
            assert count == 3600*m*m
            for mat in (walsh, single):
                change = ((mat[0][i] == e)-(mat[1][i] == e))*(
                           (mat[2][l] == e)-(mat[3][l] == e))

                def target(j, r):
                    if mat is single:
                        return int(j == r)
                    return int((order[j] & order[r]).bit_count() % 2 == 0)
                assert change == u[i]*u[l]*(target(i, 0)-target(i, 1))*(
                                            target(l, 2)-target(l, 3))

    K = 5*(isqrt(m-1)+1)
    full = 5*len(groups)//K*K
    degree = Counter()
    for i, l in product(range(K, full), repeat=2):
        h, k = i//K, l//K
        for j in range(5):
            for r, s in ((i, l-l%5-K+j), (i-i%5-K+j, l)):
                assert 0 <= r < full and 0 <= s < full
                assert r//K+s//K == h+k-1
                assert (i == r) ^ (l == s)
                degree[i, l] += 1
                degree[r, s] += 1
    high = max(degree.values(), default=0)
    assert high <= 20
    if full >= 3*K:
        assert high == 20
    print("m", m, "groups", len(groups), "batches", full//K,
          "bulk", max(0, full-K)**2, "max degree in batch graph", high)
    return 2*m*m


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions")
    print(sum(check(m) for m in (7, 31, 127, 255)), "admission tests")

"""Integer tests for the line sums, routing and two spare labels in Theorem 22."""

from itertools import product
from math import lcm, prod


def apply(values, neighbors, d):
    """Apply H in each direction separately, using the binary dot product."""
    for i in range(d):
        values = {w: sum(values[w[:i]+(v,)+w[i+1:]] for v in neighbors[w[i]])
                  for w in values}
    return values


def check(d, powers):
    D = 4**(d+1)
    A = [(2*q-1)**d+1 for q in powers]
    Q = D*A[-1]*prod((q**d)**((4*q-3)**d) for q in powers)
    M = lcm(Q, *(D*a for a in A))
    delta = M//D
    R = M//Q
    total = 0
    for q, divisor in zip(powers, A):
        m, c = 4*q-1, q**d
        labels = range(1, m+1)
        interior = list(product(range(1, m-1), repeat=d))
        w0, last = interior[0], interior[-1]
        positions = list(product(labels, repeat=d))
        a = delta//divisor
        assert a*divisor == delta and 2*m**d*a < M
        x = dict.fromkeys(positions, a)
        incoming = R
        for w in interior:
            spare = m if w == last else m-1
            for point in product(*[(i, spare) for i in w]):
                x[point] -= R*(-1)**point.count(spare)
            R *= c
        assert x[w0]+incoming == a
        for i in range(d):
            for u in product(labels, repeat=d-1):
                assert sum(x[u[:i]+(j,)+u[i:]] for j in labels) == m*a

        neighbors = {i: [j for j in labels if (i & j).bit_count() % 2 == 0]
                     for i in labels}
        y = {w: delta-n for w, n in apply(x, neighbors, d).items()}
        z = {w: delta-n for w, n in apply(y, neighbors, d).items()}
        for array in (x, y, z):
            assert min(array.values()) >= 0 and sum(array.values()) == m**d*a
        assert all(z[w]-a == c*(x[w]-a) for w in positions)
        assert z[last]+R == a
        for i, w in enumerate(interior[1:]):
            j = max(l for l, v in enumerate(w) if v > 1)
            target = w[:j]+(w[j]-1,)+(m-2,)*(d-j-1)
            assert target == interior[i] and z[target] == x[w]
        border = set(positions)-set(interior)
        assert sum(x[w] for w in border)+x[w0] == sum(z[w] for w in border)+z[last]
        total += 2*m**d+d*m**(d-1)
    assert R == delta//A[-1]
    print("d =", d, "q =", powers, "M/Q =", M//Q, "rows =", total)
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    cases = [(2, (2, 4, 8)), (3, (2, 2)), (3, (2, 4)), (4, (2,))]
    print(sum(check(*case) for case in cases), "row equalities")

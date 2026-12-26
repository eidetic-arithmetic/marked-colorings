"""Check the permutations, diagonals and masses used at degree four."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product

C, D, T, Z1, Z2, O = roles = range(6)
P = (Z1, D, C, O, T, Z2)
Q = (C, Z2, D, T, O, Z1)
group = tuple(permutations(roles))


def left(a, b):
    return tuple(a[i] for i in b)


def check_roles():
    for x, y, z in product((0, 1), repeat=3):
        a = (x, y, z, 0, 0, 1)
        assert tuple(1-max(a[P[i]], a[Q[i]]) for i in roles) == (
            1-x, 1-y, (1-x)*(1-y), 0, 0, 1)
    assert sorted(P) == sorted(Q) == list(roles)
    parents = {g: (left(P, g), left(Q, g)) for g in group}
    uses = Counter(p for pair in parents.values() for p in pair)
    assert all(uses[g] == 2 and parents[g][0] != parents[g][1] for g in group)


def check(q, poly):
    m, h = 4*q-1, 2*q-1
    A = h*h+1
    indices = range(1, m+1)
    cycle = []
    i = 1
    for _ in indices:
        cycle.append(i)
        i <<= 1
        if i > m:
            i ^= poly
    assert i == 1 and sorted(cycle) == list(indices)

    tau = F(1, 10000)
    a = tau/(m*m)
    r, c = tau*(h+1)/m, tau*120*(h+1)/m
    cells = (240*tau-r-c+A*a, c-A*a, r-A*a, A*a)
    filler = [v-t for v, t in zip((F(1, 3), F(1, 12), F(1, 12), F(1, 3)), cells)]
    assert min(filler) > 0 and sum(filler)+240*tau == F(5, 6)
    assert F(5, 6)+2*F(5, 12)+F(1, 3) == 2

    def dot(r, l):
        return (r & l).bit_count() % 2

    seen = set()
    power = roles
    for t in indices:
        linear = {v: cycle[(j+2-t) % m] for j, v in enumerate(cycle)}
        for r, l in product(indices, repeat=2):
            count = sum(not (dot(r, u) or dot(l, linear[u])) for u in indices)
            transposed = sum(1 << j for j in range((m+1).bit_length()-1)
                             if dot(l, linear[1 << j]))
            assert count == q-1+q*(r == transposed)

        for g in group:
            phase = g.index(T)
            row, column = left(P, g), left(Q, g)
            for _ in range(t-1):
                assert row[phase] == C and column[phase] == D
                row, column = left(Q, row), left(P, column)
            assert row[phase] == C and column[phase] == D
            assert row == left(power, left(P, g))
            for j in range(m):
                u, v = cycle[(j+t-1) % m], cycle[(j+1) % m]
                assert linear[u] == v
                seen.add((row, u, v))  # phase equals row.index(C)
        power = left(Q, power)
    assert len(seen) == 720*m*m
    print("m", m, "distinct array entries per square", len(seen),
          "diagonal coefficients", m**3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions")
    check_roles()
    for case in ((2, 0b1011), (4, 0b10011), (8, 0b100101)):
        check(*case)

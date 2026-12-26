"""The center, complementary switches and integer basis for the digit filler."""
from fractions import Fraction as F
from itertools import product

I = range(5)
W = range(1, 31)
X = list(product(W, W))


def opposite(x):
    a, b = x
    return 31-a, 31-b


def allowed(x, y):
    a, b = x
    c, d = y
    return not ((a & c & 15 and b & d & 15)
                or (~a & ~c & 15 and ~b & ~d & 15))


def moments(x):
    a, b = [[(u >> i) & 1 for i in I] for u in x]
    return a + b + [s*t for s in a for t in b]


def check_center():
    count = 0
    for x in X:
        assert allowed(x, opposite(x))
        for y in X:
            if allowed(x, y):
                assert allowed(opposite(y), opposite(x))
                count += 1
    weights = {x: F(2, 27*len(X)) for x in X}
    for bit, i, j in product([0, 31], I, I):
        weights[bit ^ (1 << i), bit ^ (1 << j)] += F(25, 27*50)
    assert sum(weights.values()) == 1
    assert all(w == weights[opposite(x)] > 0 for x, w in weights.items())
    v = [sum(w*z for w, z in zip(weights.values(), col))
         for col in zip(*map(moments, weights))]
    assert v == [F(1, 2)]*10 + [F(1, 3)]*25
    print(count, "permitted pairs, closed under reversed complementation")


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def unit(j):
    return tuple(int(k == j) for k in range(71))


def check_lattice():
    fixed = (15, 16)
    units = set()
    for side in (0, 1):
        def vector(a, b):
            var = (a, b)
            assert a in W and b in W and allowed(fixed, var)
            x, y = (var, fixed) if side == 0 else (fixed, var)
            return tuple([1] + moments(x) + moments(y))

        for i, j in product(I, I):
            a, b = 1 << ((i+1) % 5), 1 << ((j+1) % 5)
            r, c = 1 << i, 1 << j
            diff = sub(vector(a+r, b+c), vector(a+r, b))
            units.add(sub(diff, sub(vector(a, b+c), vector(a, b))))
        # Remove product units from the single-bit differences.
        for i in I:
            a, r = 1 << ((i+1) % 5), 1 << i
            for top, base in ((vector(a+r, 1), vector(a, 1)),
                              (vector(1, a+r), vector(1, a))):
                diff = sub(top, base)
                for j, value in enumerate(diff):
                    if value and j >= 1 and (j-1) % 35 >= 10:
                        assert unit(j) in units
                        diff = sub(diff, unit(j))
                units.add(diff)
    assert allowed(fixed, fixed)
    v = (1, *moments(fixed), *moments(fixed))
    for j in range(1, 71):
        assert unit(j) in units
        if v[j]:
            v = sub(v, unit(j))
    assert v == unit(0)
    print("All 71 lattice units generated")


if __name__ == '__main__':
    check_center()
    check_lattice()

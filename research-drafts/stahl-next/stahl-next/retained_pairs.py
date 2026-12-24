"""Capacities for original transversal pairs on a restricted ground."""
from math import comb

from three_loss import gap_check, regular_cap


def cap(m, t):
    """t = 0..4 pairs in a star, or 5 for a triangle."""
    assert m >= 9 and 0 <= t <= 5
    if t == 0:
        return 13*m - 69
    if t == 1:
        return comb(m-2, 2) + 9*m - 52
    if t == 2:
        return regular_cap(m) - comb(m-7, 2)
    if t == 4:
        return comb(m-1, 3) - comb(m-5, 3) + 1
    return regular_cap(m)


def gap(m, t, q):
    return cap(m, t) + sum(comb(m-5-i, 2) for i in range(q-t)) - cap(m, q)


if __name__ == '__main__':
    for m in range(9, 14):
        gap_check(m, comb(m-7, 2))
    for t in range(4):
        for q in range(t+1, 5):
            # The expression is quadratic or lower.
            a, b, c = (gap(m, t, q) for m in range(9, 12))
            assert a >= 4 and b > a and a+c == 2*b
            print(t, q, "gain", a, "+", b-a, "times (m-9)")

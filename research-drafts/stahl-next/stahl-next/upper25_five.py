"""Conflict bounds for five units. See Upper-25-Five.md."""
from functools import cache
from math import comb

from exterior_spectrum import shadow
from five import caps
from upper25_balance import split
from upper25_cores import star
from upper25_seven import other, rounded
from upper25_tradeoff import bound


def cross_test(n, f, g):
    """Two cross-intersecting four-families on n points with bounded degrees."""
    full = comb(n-1, 3)
    limit = full - comb(n-5, 3)
    a, b = min(f, limit), min(g, limit)
    while n*a >= 4*f and n*b >= 4*g:
        new_a = full - shadow(g-b, n-5, 3)
        new_b = full - shadow(f-a, n-5, 3)
        if a <= new_a and b <= new_b:
            return True
        a, b = min(a, new_a), min(b, new_b)
    return False


@cache
def one_pair(m):
    """One retained pair, d at least six."""
    cap = max(split(m, d, 7) for d in range(6, 36))
    best = cap
    for f in range(cap, 0, -1):
        if 2*f <= best:
            break
        for g in range(f, best-f, -1):
            if cross_test(m-2, f, g):
                best = f+g
                break
    return comb(m-2, 3) + best


@cache
def capacity(m, d):
    """At most three original pairs and original deletion cost d."""
    best = other(m, d)
    if d == 0 or d > 35:
        return best
    if d <= 5:
        three = (star(m) - comb(m-4, 4) + 1 + comb(m-5, 3)
                 - comb(m-7, 3) + 3*(m-4) - 5)
        return min(best, max(caps(m)[2], three))
    two = star(m) - comb(m-3, 4) + bound(m, 2, d) if d <= 15 else 0
    none = min(rounded(m, d), caps(m)[0])
    return min(best, max(none, one_pair(m), two))


@cache
def total(m, j, needed):
    if not j:
        return 0 if not needed else -10**8
    return max(capacity(m, d) + total(m, j-1, needed-d)
               for d in range(min(70, needed)+1))


def room(n, j, c, missing, extended):
    m = max(12, j+4)
    z = 0 if extended else min(c, n-m)
    loss = 4*z + (n-m-z)*(m-4)
    return (total(m, j, 126-missing-c) + (m-4-j)*caps(m)[5]
            + loss - comb(m, 5) - 5*star(m))


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for m in range(12, 24):
        values = [capacity(m, d) for d in range(71)]
        assert values == sorted(values, reverse=True)
        print(m, one_pair(m))
    for extended, missing in ((False, 5), (True, 1)):
        print("Extended", extended, "at most", missing, "missing")
        for n in range(17, 24):
            worst = max(room(n, j, c, missing, extended)
                        for j in range(n-3) for c in range(n-3-j))
            print(n, worst)
            assert worst < 0


if __name__ == '__main__':
    verify()

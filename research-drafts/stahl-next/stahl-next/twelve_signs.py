"""Rational checks in Twelve-Signs.md."""
from fractions import Fraction as F
from math import comb
from sphere_spectrum import spectral

m, n = 12, 13


def law(r, a):
    s = n-r
    result = []
    for x in range(max(0, a-s), min(a, r)):
        y = a-x
        p, q = (r-x)*y, x*(s-y)
        assert p > 0
        z = 1 - F(min(p, q), max(p, q))
        value = z*z if p >= q else -z
        mass = F(comb(a-1, x)*comb(n-a-1, r-x-1), comb(n-2, r-1))
        result.append((value, mass))
    assert sum(p for _, p in result) == 1
    return result


def cut(a):
    return F(2*a*(n-a), n*(n-1))


def cost(a, b):
    factor = 2/(1/cut(a) + 1/cut(b))
    return factor*sum(
        p*q*abs(x+y)/2
        for r in (5, 6)
        for i, j in ((a, b), (n-a, n-b))
        for x, p in law(r, i) for y, q in law(r, j))


def four(j):
    p = [spectral(m, j, i) for i in range(5)]
    return 2*(F(1, 5) + p[1] + p[2]/4 + p[3]/4 + 5*p[4]/16)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    edges = max(cost(a, b) for a in range(1, n) for b in range(1, n))
    ends = max(four(j) for j in range(1, m+1, 2))
    assert edges < F(71, 100) and ends < F(228, 100)
    print(edges, ends)

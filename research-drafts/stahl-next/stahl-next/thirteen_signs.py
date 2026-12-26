"""Three central increments in Thirteen-Signs.md, by exact probabilities."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb

n = 14


@lru_cache(None)
def law(r, a):
    s = n-r
    out = []
    for x in range(max(0, a-s), min(a, r)):
        y = a-x
        p, q = (r-x)*y, x*(s-y)
        assert p > 0
        z = 1 - F(min(p, q), max(p, q))
        value = z*z if p >= q else -z
        mass = F(comb(a-1, x)*comb(n-a-1, r-x-1), comb(n-2, r-1))
        out.append((value, mass))
    assert sum(p for _, p in out) == 1
    return out


def inverse_cut(a):
    return F(n*(n-1), 2*a*(n-a))


def cost(a, b):
    factor = 2/(inverse_cut(a) + inverse_cut(b))
    return factor*sum(
        p*q*abs(x+y)/4
        for r in (6, 7, 8)
        for i, j in ((a, b), (n-a, n-b))
        for x, p in law(r, i) for y, q in law(r, j))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    upper = max(cost(a, b) for a in range(1, n) for b in range(1, n))
    assert upper == F(28505, 56628)
    assert 2*F(153, 125)+upper < F(369, 125)
    print(upper)

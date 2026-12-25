"""Price the number of colors on the unhit ordinary graph. See colored-edges.md."""
from functools import cache
from math import comb as C

from triangle_prices import plain8


def sites(s, edges):
    """Most four-sets hit by a star or triangle of this many edges."""
    assert s >= 4 and 1 <= edges <= min(5, s-1)
    value = C(s-1, 3)-C(s-1-edges, 3)
    if edges == 3:
        value = max(value, 3*C(s-2, 2)-2*(s-3))
    return value


@cache
def unhit8(s, slope, color):
    """Eight times a lower bound for deficit + slope*edges + color*classes."""
    if s < 4:
        return 0
    need = 16*C(s, 4)
    payments = min(need*(slope*i+color)//sites(s, i)
                   for i in range(1, min(5, s-1)+1))
    return max(2*plain8(s, 4, 2*slope), min(need, payments))


@cache
def one8(s, p, rate):
    return min(plain8(s-k, 3, 4*p)+8*rate*k for k in range(s+1))


@cache
def isolated(s, c, high, color, edge=0):
    """Unhit points s, singly hit points c, three nonnegative rates."""
    assert min(s, c, high, color, edge) >= 0
    budget = 2*high+edge
    best = 0
    for p in range(1+min(s, budget//c) if c else 1):
        zero = unhit8(s, budget-c*p, color)
        one = c*one8(s, p, high+edge)
        best = max(best, (zero+one)//8-4*high*s)
    return best


@cache
def reserve(m, r, high, color, edge=0):
    """Include any allowed number of double hits, or use zero for a long list."""
    if r >= m:
        return 0
    return min(isolated(m-r+q, r-2*q, high, color, edge) for q in range(1+r//2))

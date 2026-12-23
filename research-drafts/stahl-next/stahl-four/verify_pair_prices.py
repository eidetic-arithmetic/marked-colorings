"""Check integer separating prices for each stated support size."""
from functools import cache
from math import comb
from pathlib import Path


@cache
def profiles(n):
    """One row per partition. Count edges inside parts and transversals."""
    def visit(left, cap, edges, poly):
        if not left:
            yield edges, poly[4]
        for x in range(1, min(left, cap) + 1):
            updated = [1] + [poly[i] + x * poly[i-1] for i in range(1, 5)]
            yield from visit(left-x, x, edges+comb(x, 2), updated)
    return tuple(visit(n, n, 0, [1, 0, 0, 0, 0]))


def leaves(n, t):
    return comb(n-1, 3) - comb(n-1-t, 3)


def margin(n, E, z, weight, price):
    assert 13 <= n <= 31 and 1 <= z <= E <= 4
    assert 0 <= weight <= 100 and price >= 0
    m, b = n-z, n+E-7
    assert b <= 26
    c = 5 if b <= 14 else 3
    extras = [13*n-69, 9*n-52, 4*(n-3)-9, n-4, 1]
    cap = leaves(n, 4)+1-comb(n-6, 2)+1
    extras[2] = min(extras[2], cap-leaves(n, 2))
    assert cap == leaves(n, 3)+extras[3] == 3*comb(n-3, 2)+n-3
    bills = [max(100*extras[t]+weight*(leaves(n,t)-leaves(m,a))+price*a
                 for a in range(t+1)) for t in range(5)]
    budget = c*max(bills[:4]) + (b-c)*max(bills)
    demand = comb(n, 4)+E*comb(n-1, 3)-comb(m, 4)
    floor = min(100*free + price*edges for edges, free in profiles(m))
    return weight*demand + floor - budget


def certificates():
    result = {}
    for line in Path(__file__).with_name('pair-prices.txt').read_text().splitlines():
        n, E, z, weight, price, gap = map(int, line.split())
        assert (n,E,z) not in result
        assert margin(n,E,z,weight,price) == gap > 0
        result[n,E,z] = gap
    return result


if __name__ == '__main__':
    rows = certificates()
    print(f'{len(rows)} support exclusions, minimum positive margin {min(rows.values())}.')

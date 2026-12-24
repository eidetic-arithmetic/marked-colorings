"""Bounds for any strict improvement on the 27-loss construction."""
from fractions import Fraction
from math import comb
from four import costs, leaves


def separated(n, weight, support, saving=1, loss=26):
    m = n-support
    b = n-6-saving+weight
    demand = comb(n,4)+weight*comb(n-1,3)-comb(m,4)
    rows = []
    for j in range(1,m+1):
        a,r = divmod(m,j)
        edges = j*comb(a,2)+r*a
        independent = sum(comb(r,i)*comb(j-r,4-i)*(a+1)**i*a**(4-i)
                          for i in range(5))
        rows.append((edges,independent))

    for x in range(0,101,5):
        bills = [max(100*costs(n)[s]+x*(leaves(n,s)-leaves(m,t))
                     for s in range(t,5)) for t in range(5)]
        low, high = 0, None
        for k,i in rows:
            for t,v in enumerate(bills):
                # Need p*(k-b*t) > rhs for all rows and types.
                rhs = 100*loss+b*v-100*i-x*demand
                if k > b*t:
                    low = max(low,Fraction(rhs,k-b*t))
                elif k < b*t:
                    bound = Fraction(rhs,k-b*t)
                    high = bound if high is None else min(high,bound)
                elif rhs >= 0:
                    high = -1
        if high is None or high > low:
            return True
    return False


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    possible = {}
    for n in range(9,37):
        A = comb(n-1,3)
        M = A-comb(n-5,3)+1
        w = 0
        while comb(n,4)+w*A-(n-7+w)*M <= 26:
            if n < 13 or (not separated(n,w,0) and (not w or any(not separated(n,w,z)
                             for z in range(1,w+1)))):
                possible[n] = w
            w += 1
    print(possible)
    assert max(possible) == 19 and max(possible.values()) == 5
    assert max(n-7+w for n,w in possible.items()) <= 12


if __name__ == '__main__':
    verify()

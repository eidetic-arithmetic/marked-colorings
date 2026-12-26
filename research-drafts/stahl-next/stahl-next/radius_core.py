"""Bounds for any strict improvement on the 27-loss construction."""
from fractions import Fraction
from math import comb
from four import costs, leaves


def separated(n, weight, support, saving=1, loss=26):
    # L_m credits only forced sites outside the chosen ordinary ground.
    # No point whose extra demand is charged can be left inside it.
    if not 0 <= support <= min(n, weight) or (support == 0 < weight):
        raise ValueError("use the actual number of positive weights")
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
            supports = range(1, min(n, w)+1) if w else (0,)
            if n < 13 or any(not separated(n, w, z) for z in supports):
                possible[n] = w
            w += 1
    print(possible)
    assert possible == {9: 2, 10: 4, 11: 5, 12: 5, 13: 5, 14: 5, 15: 5,
                        16: 5, 17: 4, 18: 3, 19: 2, 20: 1}
    assert max(n-7+w for n,w in possible.items()) <= 14
    assert all(separated(n, 0, 0) for n in range(20, 37))
    print("Retained allowances after deleting ordinary HM centers")
    for w, end in ((3, 18), (4, 17), (5, 16)):
        left = {}
        for m in range(9, end+1):
            K = 3*comb(m-3, 2)+m-3
            H = comb(m-1, 3)-comb(m-5, 3)+1
            for j in range(min(m-7+w, w if w == 3 else 2*w)+1):
                room = (29 + j*H + (m-7+w-j)*K
                        - comb(m, 4) - w*comb(m-1, 3))
                r = max(0, j-w)
                pairs = max(0, comb(r, 2) - (r if w == 5 else 0))
                if room >= pairs*comb(m-w, 2):
                    left[m, j] = room
        print(w, left)
        if w == 5:
            assert not left
        elif w == 4:
            assert left == {(11, 5): 0}
        else:
            assert left == {(10, 3): 2, (11, 2): 1, (11, 3): 10, (12, 2): 3,
                            (12, 3): 17, (13, 3): 19, (14, 3): 11}


if __name__ == '__main__':
    verify()

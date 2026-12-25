"""Repair budgets at order sixteen. See Triangle-Orders.md."""
from math import comb as C
from five import caps
from link import combine, triangle, types
from paid_centers import allowances
from triangle_orders import price


def choose(n, k):
    return C(n, k) if 0 <= k <= n else 0


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    for a in range(1, 11):
        for b in range(1, a+1):
            for k in range(b+1):
                for e in range(2):
                    v, g = a+b-k, a+b+e
                    if v > 10 or g > 12:
                        continue
                    p = (45+choose(10-a, 3-a)+choose(10-b, 3-b)
                         +(1-e)*choose(10-v, 4-v))
                    assert p+g <= 66 or k+e <= 2
    rows = types(16, caps(16))
    for W in range(5, 10):
        answer = 999
        for j in range(8+W):
            for m in range(10, max(10,min(16,9+j))+1):
                D, F = allowances(rows, m)
                best = -1
                split = 0
                for u in range(8+W-j):
                    for d in range(8+W-j-u):
                        a = 7+W-j-u-d
                        for g, v in combine(D, F, d, a):
                            if v+u*1156+j*triangle(16) >= 4368+1365*W:
                                best = max(best, g+u)
                                split = max(split, min(g+u, (6*d+3*a+u if m==13 else 9*d+6*a+u)))
                if best < 0:
                    continue
                floor = {10:126,11:85}.get(m,81)
                mass = 9+j-m
                if m >= 11 and mass <= 5 and best+40 >= floor:
                    floor = max(floor, min(
                        (105 if mass-z == 1 and (m,z,j-b,b) in ((13,0,2,3),(12,1,1,4),(13,1,2,4),(14,1,3,4)) else price(m, mass-z, z, j-b-c-d, b, c, d))
                        for z in range(1+int(mass >= 2))
                        for b in range(j+1 if mass-z else 1)
                        for c in range(j-b+1 if mass-z >= 2 else 1)
                        for d in range(j-b-c+1 if mass-z >= 3 else 1)))
                floor = max(floor, {(2,11):121, (3,11):134, (5,13):105, (6,14):192, (4,12):128}.get((j,m),0))
                if (j,m)==(3,12):
                    answer=min(answer,108-split)
                    floor=156
                if (j,m)==(4,13):
                    answer=min(answer,81-split)
                    floor=141
                if floor-best < answer:
                    answer=floor-best
        assert answer == (27,22,16,21,29)[W-5]
        print(W, answer)


if __name__ == "__main__":
    verify()

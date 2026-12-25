"""Loss certificates for triangle systems. See Triangle-Orders.md."""
from functools import cache
from math import comb as C


@cache
def independent(n, t, b, k):
    """Avoid t triangles and b pairs."""
    if n < k:
        return 0
    if k == 1 or t+b == 0:
        return C(n, k)
    edges = 3*t+b
    if k == 2:
        return max(0, C(n, 2)-edges)
    union = C(n, k)-edges*C(n-2, k-2)+2*t*C(n-3, k-3)
    previous = independent(n, t, b, k-1)
    best = C(n, k)
    for i in range(t+1):
        for j in range(b+1):
            degree = 2*i+j
            if degree*n < 2*edges or (degree*n == 2*edges and b and not j):
                continue
            extend = (previous*(n-(k-1)*(degree+1))+k-1)//k
            omit = independent(n-1, t-i, b-j+i, k)
            take = independent(n-1-degree, t-i, b-j, k-1)
            best = min(best, max(extend, omit+take))
    return max(best, union)


@cache
def deficit(n, k, t, b, h, singles):
    if n < k or h <= 0:
        return 0
    if not k:
        return h
    if h == 1:
        return independent(n-singles, t, b, k)
    if k == 1:
        return max(0, n*h-singles)
    triangle = 3*C(n-2, k-2)-(2*C(n-3, k-3) if k >= 3 else 0)
    count = h*C(n, k)-singles*C(n-1, k-1)-t*triangle-b*C(n-2, k-2)
    if not singles:
        return max(count, h*independent(n, t, b, k))
    return max(count, min(
        deficit(n-1, k, t-x, b-y+x, h, singles-i)
        + deficit(n-1, k-1, t-x, b-y, h-i, singles-i+2*x+y)
        for i in range(1, min(h, singles)+1)
        for x in range(t+1) for y in range(b+1)))


@cache
def one(r, a, b, w, i, j, z=0):
    if w == 1:
        return deficit(r, 4, a, b-i, 2+z, 2*i+j)
    return min(deficit(r, 4, a, b-x, 2+z, 2*x+y)
               + one(r, a, b, w-1, i-x, j-y)
               for x in range(i+1) for y in range(j+1))


def price(n, w, z, a, b, c, d):
    r = n-w
    base = independent(r, a, b, 5)
    if w == 0 or base >= 200:
        return base
    joint = 0
    if w == 2:
        joint = base+deficit(r, 3, a, 0, 3+z-c, 2*b)+min(
            deficit(r, 4, a, b-i, 2+z, 2*i+c)
            + deficit(r, 4, a, i, 2, 2*(b-i)+c) for i in range(b+1))
    for i in range(2, min(5, w)+1):
        need = ((i+1)*C(w, i)+z*C(w-1, i-1))*C(r, 5-i)
        for j, copies in enumerate((a, b, c, d)):
            if copies:
                need -= copies*sum(
                    C(j, x)*C(3-j, y)*C(w-j, i-x)*C(r-3+j, 5-i-y)
                    for x in range(min(j, i)+1) for y in range(min(3-j, 5-i)+1)
                    if x+y >= 2)
        base += max(0, need)
    if base >= 200:
        return base
    return max(joint, base+one(r, a, b, w, b, 2*c, z))


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    for n in range(12, 28):
        for mass in range(11):
            t = n-9+mass
            if C(n, 5)+mass*C(n-1, 4)-t*(3*C(n-3, 3)+C(n-3, 2)) >= 81:
                continue
            for z in range(1+int(mass >= 2)):
                w = mass-z
                for b in range(t+1 if w else 1):
                    for c in range(t-b+1 if w >= 2 else 1):
                        for d in range(t-b-c+1 if w >= 3 else 1):
                            a = t-b-c-d
                            if price(n, w, z, a, b, c, d) < 81:
                                print(n, w, z, a, b, c, d, flush=True)
                                assert w == 1 and (n, z, a, b) in (
                                    (13, 0, 2, 3), (12, 1, 1, 4),
                                    (13, 1, 2, 4), (14, 1, 3, 4))
        print("checked", n, flush=True)


if __name__ == "__main__":
    verify()

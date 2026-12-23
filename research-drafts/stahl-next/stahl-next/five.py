"""Finite sufficient tests for the two unsettled five-subset residues."""
from pathlib import Path
from neighborhoods import check as local_check
from math import comb as C
from functools import cache

def caps(n):
    A = C(n - 1, 4)
    T = [A - C(n - 5, 4) - C(n - 6, 4) + C(max(0, n - 10), 4) + C(n - 7, 2) + 3]
    for t in range(1, 5):
        N = n - 1 - t
        u = 5 - t
        c = A - 2 * C(N - u, 4) + C(N - 2 * u, 4) + 2
        T.append(c)
    T.append(A - C(n - 6, 4) + 1)
    return T

def weak(n):
    N = n - 4
    a = C(N, 4) - 2 * C(N - 2, 4) + C(N - 4, 4)
    return C(n - 1, 4) - C(N, 4) + max(3 * C(N - 3, 2) + N, N + C(N - 1, 3) - C(N - 3, 3), a + 3 - min(C(N - 4, 2), 2 * C(N - 5, 2) + N - 5, 4 * C(N - 6, 2) + 4 * (N - 6) + 1), a + 13 - min(2 * C(N - 4, 2), 2 * C(N - 5, 2) + N - 5, 4 * C(N - 6, 2) + 4 * (N - 6) + 1))

def forest(h, q, t, p):
    slots = 0
    for i, k in enumerate(sorted([2] * p + [3] * t + [4] * q + [5] * h)):
        need = max(0, i - 2 * k + 3)
        if need > slots:
            return False
        slots -= need
        if i < 2 * k - 4:
            slots += 1
    return True

@cache
def sg(n, h, q, t, p=0):
    if forest(h, q, t, p):
        return True
    if t and sg(n, h + 2, q, t - 1, p):
        return True
    if p >= 2 or h * 10 + q * 6 + t * 3 <= C(n, 2):
        return False
    for a in range(3):
        for b in range(3 - a):
            c = 2 - a - b
            if a <= h and b <= q and (c <= t) and (not sg(n, h - a, q - b, t - c, p + 1)):
                return False
    return True

@cache
def check(n, w, h=0, q=0, t=0):
    b = n + w - 7
    A = C(n - 1, 4)
    H = h + q * (n - 4) + t * 2
    D = 2 * C(n, 5) + w * A - H
    if D > b * A:
        return None
    if w == 0 and ((sg(n,h,q,t) or (h and sg(n,h-1,q,t)) or (n>=12 and t and sg(n,h,q,t-1))) or H * n * C(n - 5, 5) < (n - 5) * C(n, 5)):
        return None
    if not w and n == 12 and (H < 69):
        return None
    if n < 12:
        return (n, w, h, q, t)
    if w:
        for x in (0, 1):
            fail = check(n - 1 + x, w - x, h, q, t)
            if fail:
                return fail
    T = caps(n)
    if w and b * T[5] < D:
        return None
    if not w:
        return (n, w, h, q, t)
    for level, dh, dq, dt in [(5, 1, 0, 0), (4, 0, 1, 0), (3, 0, 0, 1)]:
        if b * max(T[:level + 1]) < D:
            break
        for x in (0, 1):
            fail = check(n - 1 + x, w - x, h + dh, q + dq, t + dt)
            if fail:
                return fail
    if b * max(*T[:3],3*C(n-3,3)+C(n-3,2), min(T[3], weak(n))) >= D:
        return (n, w, h, q, t)

@cache
def profile(m):
    rows = []
    for j in range(1, m + 1):
        a, r = divmod(m, j)
        k = j * C(a, 2) + r * a
        i = sum((C(r, t) * C(j - r, 5 - t) * (a + 1) ** t * a ** (5 - t) for t in range(6)))
        rows.append((k, i))
    return rows

def outside(b,d):
    if d == 2:
        return 7 if b <= 20 else 6
    return 4 if b <= 24 else 3 if b <= 43 else 2


def margin(n,w,z,x,y,p):
    scale = 10**6
    assert 12 <= n <= 79 and 0 <= z <= min(n-9,w)
    assert min(x,y,p) >= 0 and x+y <= scale
    m = n-z
    b = n+w-9
    f = outside(b,1)
    total = C(n,5)+w*C(n-1,4)
    marked = total-C(m,5) if z else 0
    floor = min((scale-x)*i+p*k for k,i in profile(m))

    def L(v,t):
        return C(v-1,4)-C(v-1-t,4)

    def bill(c,l,u,a):
        return scale*(c-l)+x*l+y*(l-u)+p*a

    bills = [max(bill(c,L(n,t),L(m,a),a)
                 for a in range(0 if z else t,t+1)) for t,c in enumerate(caps(n))]
    tri = 3*C(n-3,3)+C(n-3,2)
    for j in range(min(z,3)+1):
        a = C(3-j,2)
        u = L(m,a) if j else 3*C(m-3,3)+C(m-3,2)
        bills.append(bill(tri,tri,u,a))
    return (x*total+y*marked+floor-(b-f)*max(bills)
            -f*max(bills[:5]+bills[6:]))


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    local_check(5,False)
    local_check(5,True)
    prices = set()
    for line in Path(__file__).with_name('prices.txt').read_text().splitlines():
        n,w,z,x,y,p = map(int,line.split())
        assert margin(n,w,z,x,y,p) > 0, line
        prices.add((n,w,z))
    print(len(prices),'positive margins')
    for d,stop in [(2,32),(1,80)]:
        def gap(n):
            return d*C(n,5)+C(n-1,4)-(n+2*d-10)*caps(n)[5]
        dif = [gap(n) for n in range(stop,stop+6)]
        while dif:
            assert dif[0] > 0
            dif = [y-x for x,y in zip(dif,dif[1:])]
        tests = {}
        for n in range(12,stop):
            T = caps(n)
            assert T == sorted(T)
            assert 3*C(n-3,3)+C(n-3,2) <= T[3]
            for t in (2,3):
                N,u = n-1-t,5-t
                star = C(N-1,u-1)+C(N-1,3)-C(N-1-u,3)+1
                assert C(n-1,4)-C(N,4)+max(star,C(N,u) if t==3 else 0) <= T[t]
            A = C(n-1,4)
            assert A > T[5]
            w = 1
            largest = 0
            while (b := n+2*d-11+w)*T[5] >= d*C(n,5)+w*A:
                f = outside(b,d)
                assert f <= b <= (25 if d == 2 else 71)
                if (b-f)*T[5]+f*T[4] >= d*C(n,5)+w*A:
                    if d == 2:
                        if check(n,w) is not None:
                            largest = w
                    elif (n,w,0) not in prices:
                        for z in range(1,min(n,w)+1):
                            if n == 12 and z <= 2:
                                continue
                            if (n,w,z) not in prices:
                                largest = max(largest,w-z+1)
                w += 1
            if largest:
                tests[n] = largest+1
        print('residue',5-d,'sufficient Q by order',tests)
        if d == 2:
            assert min(tests) == 20 and max(tests) == 29
        else:
            assert max(tests) == 42


if __name__ == '__main__':
    verify()

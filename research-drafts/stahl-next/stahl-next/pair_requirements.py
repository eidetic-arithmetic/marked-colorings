"""A vertex cover test on joint block and pair requirements."""
import itertools
V = list(map(set, itertools.combinations(range(7), 3)))
E = list(map(set, itertools.combinations(range(7), 2)))
ad = [sum((1 << i for i, t in enumerate(V) if t.isdisjoint(u))) for u in V]
s = [sum((1 << i for i, t in enumerate(V) if e <= t)) for e in E]
dis = [sum((1 << i for i, t in enumerate(V) if e.isdisjoint(t))) for e in E]

def bits(x):
    while x:
        yield ((x & -x).bit_length() - 1)
        x &= x - 1

def N(x):
    n = 0
    for i in bits(x):
        n |= ad[i]
    return n

def calc(A, B, H, C, D, loss, k):
    a, b = (N(A), N(B))
    R, S = (B | a & ~b, A | b & ~a)
    edges = []
    for i in range(21):
        if H >> i & 1:
            continue
        r = s[i] & R | dis[i] & A & ~C
        u = s[i] & S | dis[i] & B & ~C
        edges.extend((1 << j | 1 << l | 1 << 35 + i for j in bits(r) for l in bits(u)))

    def search(X, d):
        if not X:
            return True
        if d == 0:
            return False
        g = 0
        t = 0
        for m in X:
            if not g & m:
                g |= m
                t += 1
                if t > d:
                    return False
        return any((search([m for m in X if not m >> i & 1], d - 1) for i in bits(X[0])))
    return search(edges, 26 - loss)
if __name__ == '__main__':
    import sys
    if not __debug__:
        raise RuntimeError('Assertions required')
    n = 0
    for l in sys.stdin:
        assert not calc(*map(int, l.split())), l
        n += 1
    assert n == 4922
    print(n, 'profiles excluded by joint requirements')

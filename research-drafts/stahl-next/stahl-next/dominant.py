"""One majority and two arbitrary classes on ten points."""
from itertools import combinations

def graph(n, k):
    v = list(map(set, combinations(range(n), k)))
    return [sum((1 << i for i, y in enumerate(v) if x.isdisjoint(y))) for x in v]

def enumerate_max(g):
    allv = (1 << len(g)) - 1
    adj = [allv ^ x ^ 1 << i for i, x in enumerate(g)]

    def rec(A, P, X):
        if not P:
            if not X:
                yield A
            return
        u = P | X
        B = P & ~adj[(u & -u).bit_length() - 1]
        while B:
            b = B & -B
            B -= b
            m = adj[b.bit_length() - 1]
            yield from rec(A | b, P & m, X & m)
            X |= b
            P -= b
    yield from rec(0, allv, 0)

def verify():
    from collections import Counter
    G = graph(7, 3)
    L = list(enumerate_max(G))
    print(len(L), Counter((x.bit_count() for x in L)))
    V = list(combinations(range(7), 3))
    from itertools import permutations
    perm = [[V.index(tuple(sorted((p[i] for i in t)))) for t in V] for p in permutations(range(7))]
    rest = set(L)
    reps = []
    while rest:
        x = rest.pop()
        reps.append(x)
        ids = [i for i in range(35) if x >> i & 1]
        rest.difference_update((sum((1 << p[i] for i in ids)) for p in perm))
    print(len(reps), Counter(((x | y).bit_count() for x in reps for y in L if (x | y).bit_count() >= 22)))
    from functools import cache

    @cache
    def hood(a):
        return 0 if not a else hood(a & a - 1) | G[(a & -a).bit_length() - 1]

    def bits(x):
        return [1 << i for i in range(35) if x >> i & 1]

    def test(x, y):
        both = x & y
        while True:
            X = x & ~both
            Y = y & ~X
            for k in range((x | y).bit_count() - 21):
                for lost in combinations(bits(x | y), k):
                    a = X & ~sum(lost)
                    b = Y & ~sum(lost)
                    z = (1 << 35) - 1 ^ (a | b)
                    loss = 2 * z.bit_count() + (z & hood(a) & hood(b)).bit_count()
                    assert loss >= 27
                    if loss == 27:
                        assert a.bit_count() == b.bit_count() == 13 and z.bit_count() == 9
                        yield (a, b)
            if not both:
                break
            both = both - 1 & (x & y)
    pairs = {(a, b) for x in reps for y in L if (x | y).bit_count() >= 22 for a, b in test(x, y)}
    assert len(L) == 6127 and len(reps) == 15 and (len(pairs) == 9)

    def classify(a):
        F = [set(t) for i, t in enumerate(V) if a >> i & 1]
        for t in V:
            T = set(t)
            if all((len(x & T) >= 2 for x in F)):
                return ('majority', T)
            for p in set(range(7)) - T:
                if all((x == T or (p in x and x & T) for x in F)):
                    return ('center', T | {p})
        raise AssertionError(a)
    for a, b in pairs:
        kind, X = classify(a)
        other, Y = classify(b)
        assert X.isdisjoint(Y) and 'majority' in (kind, other)
    print('All equality pairs classified')
if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify()

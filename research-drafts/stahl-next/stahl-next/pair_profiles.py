"""Generate nonstar double-green profiles, quotienting by point permutations."""
from itertools import combinations, permutations
T = list(combinations(range(8), 3))
N = [sum((1 << j for j, u in enumerate(T) if not set(t) & set(u))) for t in T]

def bits(x):
    while x:
        yield ((x & -x).bit_length() - 1)
        x &= x - 1

def I(x):
    y = (1 << 56) - 1
    for k in bits(x):
        y &= ~N[k]
    return y

def canon(x):
    ts = [T[i] for i in bits(x)]
    d = [sum((i in t for t in ts)) for i in range(8)]
    import itertools
    groups = [[i for i in range(8) if d[i] == v] for v in sorted(set(d), reverse=True)]

    def rep(o):
        a = [o.index(i) for i in range(8)]
        return sum((1 << idx[sum((1 << a[v] for v in t))] for t in ts))
    return min((rep(sum(p, ())) for p in itertools.product(*(permutations(g) for g in groups))))
idx = {sum((1 << i for i in t)): j for j, t in enumerate(T)}
through = [sum((1 << i for i, t in enumerate(T) if x in t)) for x in range(8)]

def emit(x, F):
    d = x.bit_count()
    cost, total, z = min((((x & ~y).bit_count() + (F & ~y).bit_count(), (F & ~y).bit_count() + d, i) for i, y in enumerate(through)))
    if cost < 8:
        return
    assert cost <= 15 and total <= 21

    def sub(mask, yes):
        return sum((1 << j for j, i in enumerate(bits(through[z] if yes else ~through[z] & (1 << 56) - 1)) if mask >> i & 1))
    print(sub(x, True), sub(F, False), sub(x, False))
L = {1}
while L:
    U = set()
    for x in L:
        F = I(x)
        if x.bit_count() >= 4 and all((x & ~y for y in through)):
            emit(x, F)
        if x.bit_count() < 16:
            for i in bits(F & ~x):
                z = x | 1 << i
                if any((all((v in T[j] for j in bits(z))) for v in range(8))) and z.bit_count() >= 5:
                    continue
                U.add(canon(z))
    L = U

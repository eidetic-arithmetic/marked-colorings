"""The 8 + 4 bound in Eight-Four.md. Python 3.10+."""
from functools import cache
from itertools import combinations_with_replacement
from math import comb

from weighted_outer import ideals


@cache
def kk(n, k=3, j=4):
    """Map a binomial expansion at rank k to rank j."""
    if not n or j < 0:
        return 0
    a = k
    while comb(a+1, k) <= n:
        a += 1
    return comb(a, j) + kk(n-comb(a, k), k-1, j-1)


def bounds():
    triples, families = ideals()
    assert len(families) == 2431
    adj = [sum(1 << j for j, b in enumerate(triples) if not set(a) & set(b))
           for a in triples]
    rev = [triples.index(tuple(7-j for j in reversed(a))) for a in triples]

    def reverse(f):
        return sum(1 << j for i, j in enumerate(rev) if f >> i & 1)

    edges = [1000] * 57
    left = []
    for f in families:
        n = e = 0
        for i, a in enumerate(adj):
            if f >> i & 1:
                n |= a
                e += (a & f).bit_count()
        size = f.bit_count()
        edges[size] = min(edges[size], e // 2)
        if not f & n:
            left.append((f, n))
    assert max(edges) == 280 and len(left) == 134
    right = [(reverse(f), reverse(n)) for f, n in left]
    losses = {}
    for red, nr in left:
        for blue, nb in right:
            if red & blue:
                continue
            sizes = tuple(sorted((red.bit_count(), blue.bit_count())))
            value = (nr & ~blue).bit_count() + (nb & ~red).bit_count()
            losses[sizes] = min(losses.get(sizes, 112), value)
    return edges, losses


def rows(edges, losses):
    # Rows are (L, b, e, v, m).
    yield 54, 35, 35, 35, 35
    for loss in range(54):
        possible = set()
        for (small, large), cost in losses.items():
            if cost > loss:
                continue
            h = small + large
            if loss <= 24:
                assert h <= 6
            for z in range((loss+1)//2, min(loss, 56-h)+1):
                u = loss-z
                d = 56-z-h
                pairs = edges[d+large]
                if z <= 34 and d >= 7 and d+small >= 17:
                    pairs = max(pairs, 1)
                    if z <= 33 and d >= 8 and d+small >= 18:
                        pairs = max(pairs, 2)
                good = next(i for i in range(36) if comb(i, 2) >= pairs)
                b = min(35-good, kk(z+h), (5*(z+h)+4*kk(z))//8)
                if loss == 34 and b == 35:
                    assert u == 0 and small > 0
                    possible.add((35, kk(z), 0, kk(31)+kk(10)))
                    b = 34
                possible.add((b, min(b, kk(z)), min(b, kk(u)), b))
        for row in sorted(possible):
            if not any(x != row and all(a >= b for a, b in zip(x, row))
                       for x in possible):
                yield (loss,) + row


def combine(data):
    count = exceptions = 0
    for a, b, c in combinations_with_replacement(data, 3):
        total = a[0] + b[0] + c[0]
        if total >= 105:
            continue
        count += 1
        failures = a[1] + b[1] + c[1]
        vacant = a[3] + b[3] + c[3]
        if 2*failures + vacant <= 2*total + 1:
            continue
        t = (a, b, c)
        bonus = min(vacant//2, vacant-max(x[3] for x in t))
        limit = min(x[1] for x in t)
        first = (failures + sum(min(x[1], limit+x[2]) for x in t))//2
        if first + bonus <= total:
            continue
        discount = sum(max(0, x[1]+max(t[(i+1)%3][1], t[(i+2)%3][1])-35-x[4])
                       for i, x in enumerate(t))
        second = (3*failures-discount)//3
        if second + bonus <= total:
            continue
        exceptions += 1
        assert 20 <= a[0] <= 24 and a[3] == 0
        assert 40 <= b[0] <= c[0] <= 42
        assert b[3] == c[3] == 15
        assert failures + 11 <= total
    print(count, 'triples below 105,', exceptions, 'using the last argument')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    for i in range(1, 7):
        assert kk(12-i, 4, 3) + kk(i, 3, 2) >= 22
    assert kk(12, 4, 3) == 19
    assert kk(17, 3, 2) + 17 > 30
    table = sorted(rows(*bounds()))
    print(len(table), 'rows')
    combine(table)

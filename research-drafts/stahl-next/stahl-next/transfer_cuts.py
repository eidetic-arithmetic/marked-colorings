"""Two finite counts for Transfer-Cuts.md. No external dependencies."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb


@cache
def layer(n, k):
    return tuple(sum(1 << i for i in x) for x in combinations(range(n), k))


def cuts(b, c):
    n = b+c
    for sign in (0, 1):
        a, d = (c, b) if sign else (b, c)
        for u in range(2, a+1):
            for v in range(1, d):
                p, q = a-u, d-v-1
                h = p+q+1
                first = comb(u+v, u)*comb(h, p)*(6-a)
                other = comb(u+v, v+1)*comb(h, q)*(6-d)
                if first+other < 90:
                    yield sign, h, p, q, first+other


def levels(b, c, cut, A):
    sign, h, p, q, cost = cut
    assert A.bit_count() == h
    parts = [set(), set(), set()]
    for E in layer(b+c, b):
        val = (A & (~E if sign else E)).bit_count()-p
        if val <= 1:
            parts[max(-1, val)+1].add(E)
    lower, boundary, outside = parts
    return lower | boundary, boundary, outside


def pairs():
    count = 0
    for b in range(1, 6):
        for c in range(b, 6):
            for x, y in product(cuts(b, c), repeat=2):
                f, h, p, q, cost = x
                g, k, t, w, cost2 = y
                for j in range(max(0, h+k-b-c), min(h, k)+1):
                    A = (1 << h)-1
                    B = (1 << j)-1 | ((1 << (k-j))-1) << h
                    if A == B and x == y:
                        continue
                    I, L, O = levels(b, c, x, A)
                    J, M, P = levels(b, c, y, B)
                    if not (L <= J and M <= I) or O & P:
                        continue
                    if f != g and L & M:
                        continue
                    total = cost + cost2 - len(L & M)*(6-(c if f else b))
                    if total < 90:
                        count += 1
                        assert f == g
                        assert {(q, p+1), (w, t+1)} <= {(0, 3), (0, 4), (1, 3)}
    print('ordered compatible pairs', count)


@cache
def shadow_data(n, t):
    """For each shifted family at level t of size 1 through half the layer,
    count mixed lower and upper faces and full lower faces."""
    level = sorted(layer(n, t))
    low, high = layer(n, t-1), layer(n, t+1)
    req = [sum(1 << j for j, A in enumerate(level[:i])
               if (A | B).bit_count() == t+1) for i, B in enumerate(level)]
    lo = [sum(1 << j for j, A in enumerate(low) if A & B == A) for B in level]
    hi = [sum(1 << j for j, A in enumerate(high) if A & B == B) for B in level]
    counts = Counter()

    def search(i, chosen, a, b, c, d):
        if i == len(level):
            if chosen:
                counts[(a & b).bit_count(), (c & d).bit_count(),
                       len(low)-b.bit_count()] += 1
            return
        search(i+1, chosen, a, b | lo[i], c, d | hi[i])
        if not (req[i] & ~chosen) and chosen.bit_count() < len(level)//2:
            search(i+1, chosen | (1 << i), a | lo[i], b, c | hi[i], d)

    search(0, 0, 0, 0, 0, 0)
    return counts


def shadows():
    tests = shifted = 0
    for a, d in product(range(1, 6), repeat=2):
        for sign, h, p, q, cost in cuts(a, d):
            if sign or p != q:
                continue
            u, v = a-p, d-1-p
            r, s = 5-a, 5-d
            factor = comb(h, p)
            first = comb(u+v, u)*factor
            second = comb(u+v, v+1)*factor
            counts = shadow_data(r+s+2, r+1)
            tests += 1
            shifted += sum(counts.values())
            for l, m, e in counts:
                if first*l + second*m < 90 and e:
                    assert p == 0 and e == 1 and first == 3 and first*l >= 45
    print('balanced cuts', tests, 'shifted families with repetition', shifted)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    pairs()
    shadows()

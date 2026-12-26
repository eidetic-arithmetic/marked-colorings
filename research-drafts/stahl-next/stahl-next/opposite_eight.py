"""Opposite sides of the eight-list comparison. See Opposite-Eight.md."""
from collections import Counter
from itertools import product
from math import comb as C


def pairings(left):
    if not left:
        yield ()
        return
    first = left & -left
    rest = left ^ first
    while rest:
        edge = first | (rest & -rest)
        for p in pairings(left ^ edge):
            yield (edge,) + p
        rest &= rest-1


def obstruction():
    rows = (15, 51, 197, 337, 616, 898, 1185, 1556)
    extras = (283, 2226, 2260, 1305, 728, 722, 1417, 692)
    lists = []
    for q, f in zip(rows, extras):
        assert q.bit_count() == 4 and f.bit_count() == 5
        assert (q & f).bit_count() == 3
        sites = [q | (1 << i) for i in range(12) if not (q >> i) & 1]
        assert len(set(sites + [f])) == 9
        lists.extend(sites + [f])
    hits = Counter(sum(all(x & d != d for d in p) for x in lists)
                   for p in pairings(4095))
    print('Retained counts', sorted(hits.items()))
    assert min(hits) == 10 and sum(hits.values()) == 10395


def check():
    if not __debug__:
        raise RuntimeError('Assertions required')
    obstruction()
    for n in range(22, 27):
        s = n-12
        A = C(n-1, 4)
        K = 3*C(n-3, 3)+C(n-3, 2)
        H = A-C(n-6, 4)+1
        M = A-2*C(n-6, 4)+C(n-7, 4)+n-4
        L = A-C(n-5, 4)-C(n-6, 4)+C(n-7, 4)+n-3
        assert K < L < M < H < A
        gaps = []
        for h, w in product(range(11), range(1, 11)):
            t = s+h-8
            if h+w > 10 or t < 12:
                continue
            bound = max(a*H+b*M+(t-a-b)*L
                        for a in range(t+1) for b in range(t-a+1)
                        if a+4*b+5*(t-a-b) >= 56)
            total = 3*K+(w+1)*H+7*M+bound
            gaps.append((C(n, 5)+(h+w)*A-total, h, w))
        print(n, 'profiles', len(gaps), 'minimum (gap,h,w)', min(gaps, default=None))
        assert all(gap > 0 for gap, h, w in gaps)


if __name__ == '__main__':
    check()

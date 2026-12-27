"""Small negative components in Active-Row-Closure.md."""
from itertools import product
from math import comb, prod

from positive_packing import SHAPES, placements
from terminal_accounting import options, sub
from triple_shapes import families, matching


def triples():
    # Repeat the nonpositive screen with the larger rate.
    remaining = set()
    for n in range(4, 8):
        for H in families(n):
            for L in ((1, 2) if n < 7 else (2,)):
                z = (1 << (9-L))-1
                D = {t for e in H for t in sub(e, 2)}
                g = sum(t not in H and any(v & t == v for v in D)
                        for t in sub(z, 3))
                mass = L*len(H) + 3*g
                if mass >= 90:
                    continue
                discount = ((0, 792, 1488, 2100, 2640, 3120)
                            if L == 1 else (0, 720, 1340, 1860, 2280))
                charge = (6514 if L == 1 else 1978)*len(H) - sum(
                    discount[sum(t & v == v for t in H)-1]
                    for e in H for v in sub(e, 2))
                if charge <= -1496*len(H) or charge > 0:
                    continue
                Q = [t for t in sub(z, 5-L) if any(not t & e for e in H)]
                extra = (3*sum((z ^ t) in Q for t in Q)//2 if L == 1
                         else 3*matching(Q))
                if mass+extra <= 89:
                    remaining.add((L, H))
    assert remaining == {(2, (7, 11, 13, 14)), (2, (14, 22, 25, 26, 28)),
                         (2, (97, 98, 100, 104, 112))}
    print('triples', sorted(remaining), flush=True)


def pairs():
    for n in range(4, 7):
        for b in range(1, 8-n):
            r = 7-n-b
            for f, d, g in options(4, b):
                count = {(4, 1, 0): n*g, (3, 2, 0): d*(comb(n, 2)-n),
                         (3, 1, 1): r*d*n}
                key = (b, n-2, r)
                count[key] = max(count.get(key, 0), n*f)
                assert sum(count.values()) >= 90


def rates():
    for sizes in ((4, 2, 1), (3, 2, 2)):
        for row in product(*(range(1, k+1) for k in sizes)):
            t = prod(row)
            need = 405*(2*(sum(row)-3)+t-1)
            assert need <= 912*t
            if sizes == (4, 2, 1) and row[1] == 2:
                assert need <= 760*t


def main():
    rates()
    pairs()
    triples()
    for root in 'EFGH':
        M = {z for z, k in SHAPES[root][1].items() if not k}
        counts = []
        for name in 'IJK':
            ways = 0
            for extra, members in placements(root, name):
                ways += 1
                assert not M & members
            counts.append(ways)
        print(root, *counts, flush=True)


if __name__ == '__main__':
    main()

"""Pair purchases on bounded-rank traces. See thirtyeight.md."""
from itertools import combinations, product
from math import comb as C
from pair_approximation import covers, hit, three_cover


def one_pair(n, price, tail, limit=16):
    m = n-2
    best = 0
    for i in range(limit+1):
        for j in range(i+1):
            left = min(covers(m, 4, i, 4), hit(m, 4, j))
            right = min(covers(m, 4, j, 4), hit(m, 4, i))
            if min(left, right) <= tail:
                continue
            if i:
                left = min(left, 2*price)
            if j:
                right = min(right, 2*price)
            best = max(best, price+left+right)
    return best


def four_cover(n):
    m = n-4
    deg = C(m-1, 2)-C(m-5, 2)
    both = max(a*deg + (3-a)**2*(m-2) for a in range(3))
    single = hit(m, 3, 16)
    best = 0
    pairs = list(combinations(range(4), 2))
    for mask in product((0, 1), repeat=6):
        # A supported pair avoiding i shortens the first branch of hit.
        def first(i):
            return 3 if any(on and i not in p for on, p in zip(mask, pairs)) else 4
        total = sum(hit(m, 4, 0, first=first(i)) for i in range(4))
        for a, b in zip(mask[:3], mask[::-1]):
            total += 2*both if a and b else (a+b)*single
        best = max(best, total+4*m+1)
    assert 2*both >= 1+single
    return best


def common_point(n, price, tail, limit=15):
    m = n-3
    single = [hit(m, 4, 0), hit(m-1, 3, 16), C(m-2, 2)-C(m-6, 2), m-3, 1]
    double = [C(m, 3)-C(m-c, 3)+(4-c)**2*(m-5) for c in range(5)]
    best = 0
    for d in range(1, 6):
        for e in range(1, d+1):
            for p in range(limit+2-d-e):
                D = min(4, d)

                def size(c, present):
                    return min(single[c], covers(m, 4, p, D),
                               covers(m-c, 4-c, p-c*(d-1), D),
                               hit(m, 4, 0, first=3 if present else 4))

                for x, i, j in product((0, 1), repeat=3):
                    # Presence indicators of B_x, B_i and B_j.
                    ax = hit(m, 4, p, first=3 if x else 4)
                    bx = x*min(double[0], covers(m, 3, p, D))
                    ai, aj = size(e-1, i), size(d-1, j)
                    bi, bj = i*double[e-1], j*double[d-1]
                    if not ai or not aj or (x and not bx) or ai+aj+bx <= tail:
                        continue
                    rest = min(C(m, 2)+bi+bj, price+min(bi, bj), 2*price)
                    best = max(best, ax+bx+ai+aj+rest)
    return best


def bounds(n, price, tail):
    assert covers(n-1, 5, 16, 5) <= tail
    return (one_pair(n, price, tail), four_cover(n),
            three_cover(n, ('123', '124', '134', '234'), price),
            three_cover(n, ('123', '145', '235'), price),
            three_cover(n, ('123', '145', '246'), price),
            common_point(n, price, tail))


def verify():
    result = bounds(38, 1490, 66)
    print('pair purchase bounds at 38', result)
    assert max(*result, 5**5) <= 5*1490+66


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify()

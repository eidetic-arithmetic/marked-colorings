"""Pair approximations at 37 points, using repeated traces. See thirtyseven.md."""
from itertools import combinations, product
from math import comb as C

from pair_approximation import covers, hit, one_pair
from purchase import one_pair as buy_links, common_point


def four(n):
    m = n-4
    few = 4**4+32*(m-7)
    singletons = max(4*few, hit(m, 4, 0)+3*hit(m, 4, 0, rank=3))
    degree = C(m-1, 2)-C(m-5, 2)
    both = max(a*degree+(3-a)**2*(m-2) for a in range(3))
    opposite = max(1+hit(m, 3, 16), 2*both)
    return singletons + 3*opposite + 4*m + 1


def triples(n, pattern, price):
    """Classify each supported pair by the size of its outside link."""
    ground = frozenset(''.join(pattern))
    size = len(ground)
    h = n-size
    pairs = [frozenset(p) for p in combinations(sorted(ground), 2)
             if all(set(p).intersection(t) for t in pattern)]
    M, L = (C(h, 3)-C(h-a, 3) for a in (3, 2))
    T, R = C(h, 2), C(h, 2)-C(h-3, 2)
    own = [0, 1, 3*(h-2), M]
    other = [L, M, L+h-2, max(C(h-1, 2)+4*(h-2), 9*(h-2))]
    best = 0
    for mask in range(1 << len(pairs)):
        support = [p for i, p in enumerate(pairs) if mask >> i & 1]
        disjoint = [[i for i, q in enumerate(support) if not p & q] for p in support]

        def fixed(chosen):
            def bought(a):
                return any(support[i] <= a for i in chosen)

            def triple(a):
                if bought(a) or any(a.isdisjoint(t) for t in pattern):
                    return 0
                return R if any(a.isdisjoint(p) for p in support) else T

            bill = len(chosen)*price
            for k in range(3, 6):
                for u in combinations(sorted(ground), k):
                    a = frozenset(u)
                    if k > 3:
                        if not bought(a):
                            bill += C(h, 5-k)
                    elif size < 6:
                        bill += triple(a)
                    elif '1' in a:
                        bill += min(T, triple(a)+triple(ground-a))
            return bill

        choices = [(q, fixed(q)) for s in range(4)
                   for q in combinations(range(len(support)), s)]
        for types in product(*(range(1, 4) if adj else (3,) for adj in disjoint)):
            # With no opposite the largest single bound L suffices for all sizes.
            counts = [min(own[t], min((other[types[j]] for j in adj), default=L))
                      for t, adj in zip(types, disjoint)]
            total = sum(counts)+min(v-sum(counts[i] for i in q) for q, v in choices)
            best = max(best, total)
    return best


def verify():
    n, price, tail = 37, 1300, 23
    cap = 5*price+tail
    assert one_pair(n) == 6546
    assert covers(35, 4, 9, 4) == 64
    assert covers(36, 5, 11, 5) == 1025
    assert 4*price+64+29 <= cap
    assert 3*price+1025+8*30 <= cap
    assert 4*price+64+C(30, 2) <= cap
    assert 4*price+1025+29 <= cap
    values = (buy_links(n, price, tail, 8), four(n),
              triples(n, ('123', '124', '134', '234'), price),
              triples(n, ('123', '145', '235'), price),
              triples(n, ('123', '145', '246'), price),
              common_point(n, price, tail, 10))
    print('pair purchase bounds at 37', values)
    assert max(*values, 5**5) <= cap


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify()

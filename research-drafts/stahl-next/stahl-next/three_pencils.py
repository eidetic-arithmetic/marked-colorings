"""Deletion bounds for an ordinary rank-five coloring with pencil omissions."""
from itertools import combinations_with_replacement
from math import comb

from five import forest


def cover_possible(n, cores, h):
    """Necessary size bound after dropping any number of singleton cores."""
    for drop in range(min(cores.count(1), n - 5) + 1):
        s = n - drop
        empty = min(comb(n-1, 4) - comb(n-6, 4) + 1,
                    comb(s-1, 4) if s >= 10 else comb(s, 5))
        cap = (cores.count(0) * empty +
               (cores.count(1) - drop) * comb(s-1, 4) +
               sum(comb(s-k, 5-k) for k in cores if k >= 2))
        if cap + h * (s-4) < comb(s, 5):
            return False
    return True


def suppress(sizes):
    return min(sizes) >= 2 and forest(*(sizes.count(k) for k in (5, 4, 3, 2)))


def verify():
    for sizes in [(3,)*4+(4,)*3, (3,)*5+(4,), (3,)*3+(4,)*5]:
        assert suppress(sizes)
    for four in combinations_with_replacement((3, 4, 5), 4):
        if sum(four) >= 16:
            assert suppress((2,)+four+(4,)*3)
    for n in range(12, 19):
        counts = []
        for t, budget, h in [(2, 0, 3), (3, 3, 3), (4, 3, 3), (4, n+1, 1)]:
            r = n - 6 + t
            survivors = 0
            for cores in combinations_with_replacement(range(6), r):
                if sum(cores) < t*n - budget or not cover_possible(n, cores, h):
                    continue
                survivors += 1
                assert suppress(cores[-(t+3):]+(4,)*h), (n, t, budget, h, cores)
            counts.append(survivors)
        print(n, *counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify()

"""Check the order Pfaffian formula on every subset through seven visits.

Nick Etz and Jason Gray, with OpenAI assistance. See Tree-Orders.md.
"""

from functools import lru_cache
from itertools import permutations


def test(order):
    n = len(order)
    rank = [order.index(i) for i in range(n)]

    def entry(i, j):
        # Half the difference of the order and traversal matrices.
        return int(rank[i] < rank[j]) - int(i < j)

    # Time zero represents the closing step.
    q = [[entry((i-1) % n, (j-1) % n) + entry(i, j)
          - entry((i-1) % n, j) - entry(i, (j-1) % n)
          for j in range(n)] for i in range(n)]

    @lru_cache(None)
    def pf(indices):
        if not indices:
            return 1
        i, *rest = indices
        return sum((-1)**k * q[i][j] * pf(tuple(rest[:k] + rest[k+1:]))
                   for k, j in enumerate(rest))

    @lru_cache(None)
    def matrix_rank(indices):
        # The rank of an alternating form is the largest
        # nonsingular principal submatrix size.
        if len(indices) % 2 == 0 and pf(indices):
            return len(indices)
        return max(matrix_rank(indices[:i] + indices[i+1:])
                   for i in range(len(indices)))

    successes = 0
    for mask in range((1 << n) - 1):
        part = tuple(i for i in range(n) if mask >> i & 1)
        rho = []
        for i in range(n):
            j = (i+1) % n
            if j not in part:
                j = i
                while j in part:
                    j = (j-1) % n
            rho.append(j)
        product = [rho[order[rank[i]-1]] for i in range(n)]
        assert sorted(product) == list(range(n))
        unseen = set(range(n))
        cycles = 0
        while unseen:
            cycles += 1
            v = min(unseen)
            while v in unseen:
                unseen.remove(v)
                v = product[v]
        assert len(part) - matrix_rank(part) == cycles - 1
        if len(part) % 2 == 0:
            assert abs(pf(part)) == int(cycles == 1)
        successes += cycles == 1
    return successes


if __name__ == "__main__":
    for length in (3, 5, 7):
        counts = [test((0,) + p) for p in permutations(range(1, length))]
        print(length, len(counts), len(counts) * (2**length - 1), sum(counts))

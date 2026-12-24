"""Sharp cross-intersection sum with both sides of size at least three."""
from itertools import combinations
from math import comb as C


def hits(n, r):
    """Four-sets meeting two disjoint r-sets and a one-swap third."""
    return (C(n, 4)-2*C(n-r, 4)+C(n-2*r, 4)
            - C(n-r-1, 3)+C(n-2*r, 3))


def positive(values):
    """Nonnegative forward differences certify a polynomial on a ray."""
    while values:
        assert values[0] >= 0, values
        values = [b-a for a, b in zip(values, values[1:])]


def witnesses(r, size):
    """Three distinct sets, or a minimal empty-intersection witness."""
    # A cell records which rows contain one point. The full cell is empty.
    # In a minimal witness every cell missing just one row is nonempty.
    first = size-1 if size > 3 else 0
    cells = [0]*(1 << size)
    if first:
        for j in range(size):
            cells[-1-(1 << j)] = 1

    def extend(mask, left):
        if mask == (1 << size)-1:
            if any(left):
                return
            if all(any(count and (mask >> i ^ mask >> j) & 1
                       for mask, count in enumerate(cells))
                   for i, j in combinations(range(size), 2)):
                yield tuple(cells)
            return
        limit = min(left[i] for i in range(size) if mask >> i & 1)
        for a in range(limit+1):
            cells[mask] += a
            yield from extend(mask+1, tuple(v-a*(mask >> i & 1)
                                            for i, v in enumerate(left)))
            cells[mask] -= a

    yield from extend(1, (r-first,)*size)


def witness_bound(r):
    count = 0
    for size in range(3, r+2):
        for cells in witnesses(r, size):
            count += 1
            unions = [sum(v for m, v in enumerate(cells) if m & q)
                      for q in range(1 << size)]
            start = {3: 10, 4: 12}[r]
            assert max(unions) <= start

            def covers(n):
                return sum((-1)**q.bit_count()*C(n-u, 4)
                           for q, u in enumerate(unions))

            positive([hits(n, r)-covers(n) for n in range(start, start+5)])
    return count


def margins(n):
    m = n-2
    B = C(m, 3)-C(m-3, 3)+1
    d = C(m-4, 2)-1
    R = hits(m, 3)-d
    bound = hits(n, 4)+3
    H = C(m, 4)-2*C(m-3, 4)+C(m-6, 4)+2
    assert bound == C(m, 2)+2*B+R
    assert B-d == 2*C(m-1, 2)
    assert B+d == C(m, 3)-C(m-4, 3)
    yield bound - (10*C(n-5, 2)+10*(n-5)+10)
    yield R - C(m, 2)
    yield R - (C(m-1, 3)-C(m-4, 3)+C(m, 2)-C(m-4, 2)+d)
    yield R - (C(m-1, 3)-C(m-4, 3)+C(m-3, 2)+16)
    yield hits(m, 3) - (2*(C(m-2, 3)-C(m-5, 3))+C(m-2, 2)+1)
    yield B-2*d
    yield B-d - (C(m-1, 2)+1)
    yield B+R - (H+1+16)


def verify():
    counts = [witness_bound(r) for r in (3, 4)]
    for row in zip(*(margins(n) for n in range(12, 17))):
        positive(row)
    print('cross four, ordered witnesses', counts)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify()
